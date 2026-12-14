#!/usr/bin/env python3
"""Waring rank 3 versus Waring rank 4 point models for the tridisc von Neumann ratio (floating point).

For points xi_1..xi_r in C^3 and weights lam_1..lam_r, let tau(f) = sum_m lam_m f(xi_m) on forms of degree d and let
A_tau = C[z1,z2,z3]/Ann(tau) be the graded Artinian Gorenstein algebra with dual generator tau.  In the basis given by
the values at the points, the graded pieces 1 <= k <= d-1 are identified with the column space of the evaluation
matrix of degree-k monomials (dimension min(r, dim P_k) for generic points), and the model value is

    F(xi, lam) = sqrt(gt) * ||tau||_*,
    gt = max { G_d / G_0 : graded Gram matrices with every multiplication block contractive }   (an SDP),
    ||tau||_* = max { |tau(p)| : p homogeneous of degree d, sup_{T^3} |p| <= 1 }                  (an SOCP),

so that F <= C(3, d) for every choice of (xi, lam).  This script maximises F over rank-3 and rank-4 functionals by
alternating (a) a Nelder-Mead step in (xi, lam) for the current dual polynomial p and (b) an update of p by a
cutting-plane SOCP for the dual norm, from several starting points: random points, and lifts of the best rank-3
model by a fourth point of small weight.  All solves use Clarabel with tolerance TOL.

The run is deterministic: every start is stopped by a fixed iteration count (no timers), and the starts of the
pair (d, r) draw from their own generator np.random.default_rng([seed, d, r]).  Before optimizing, every stored
model of the requested degrees is re-evaluated with its stored dual polynomial; the value obtained this way is a
valid model value F for that functional, and it must reproduce the recorded value up to VERIFY_TOL (exit code 1
otherwise).  Stored models are given either by their packed parameters "x" or, for rank-four models whose fourth
weight is tiny, in the "tangent" form (a rank-three base, the fourth point, and its relative weight eps).

Nothing here is a proof: the values are local maxima found numerically and are lower bounds for the model suprema.
Usage:
    python3 tridisc_width_test.py                      # quick run (d = 3..6, one start per rank)
    python3 tridisc_width_test.py --degrees 2,3,4,5,6,7,8 --verify-only   # re-evaluate all stored models
    python3 tridisc_width_test.py --degrees 3 --restarts 8 --nm 30 --iters 40 --seed 7 --out d3.json
"""
import os
for _v in ('OMP', 'OPENBLAS', 'MKL', 'NUMEXPR'):
    os.environ.setdefault(_v + '_NUM_THREADS', '1')
import argparse, itertools, json, sys, time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize
import clarabel

TOL = 1e-11
NM_FEV = 30          # Nelder-Mead evaluations per parameter in each x-step
VERIFY_TOL = 1e-6    # stored models: |F(stored x, stored dual polynomial) - F_recorded| must be below this


def levels(d):
    return [a for a in sorted(itertools.product(range(d + 1), repeat=3), key=lambda a: (sum(a), a)) if sum(a) == d]


def herm_basis(n):
    out = []
    for i in range(n):
        E = np.zeros((n, n), complex); E[i, i] = 1; out.append(E)
    for i in range(n):
        for j in range(i + 1, n):
            E = np.zeros((n, n), complex); E[i, j] = 1; E[j, i] = 1; out.append(E)
            E = np.zeros((n, n), complex); E[i, j] = 1j; E[j, i] = -1j; out.append(E)
    return np.array(out)


def emb(X):
    return np.concatenate([np.concatenate([X.real, -X.imag], -1), np.concatenate([X.imag, X.real], -1)], -2)


_SV = {}


def svec(X):
    """(..., n, n) complex Hermitian -> (..., n(2n+1)) svec of the real embedding (Clarabel PSDTriangle order)."""
    n = X.shape[-1]; m = 2 * n
    if m not in _SV:
        tl = np.tril_indices(m); iu = (tl[1], tl[0]); _SV[m] = (iu, np.where(iu[0] == iu[1], 1.0, np.sqrt(2.0)))
    iu, sc = _SV[m]
    return emb(X)[..., iu[0], iu[1]] * sc


def _colspace(M, tol):
    u, s, vh = np.linalg.svd(M)
    if s.size == 0 or s[0] == 0: return u[:, :0]
    return u[:, :int((s > tol * s[0]).sum())]


def gorenstein_model(P, lam, d, tol=1e-9):
    """coordinates on the graded pieces 1..d-1 of the apolar algebra A_tau = C[z]/Ann(tau).
    With V_k = span of the evaluation vectors (f(xi_1), ..., f(xi_r)), f in P_k, one has
    Ann_k(tau) = {f : (f(xi_m))_m is orthogonal to diag(lam) V_{d-k} in the bilinear pairing}, so
    A_k = V_k / (V_k cap (diag(lam) V_{d-k})^perp).  We use orthonormal coordinates a = U_k^* v on V_k and
    represent the quotient by (ker M_k)^perp, M_k = U_{d-k}^T diag(lam) U_k; multiplication by z_i acts on C^r
    by diag(xi_{.,i}) and maps kernels into kernels, so its compression is the matrix of z_i on A_tau."""
    r = len(lam); U = [None]
    for k in range(1, d):
        E = np.array([[np.prod(p ** np.array(a)) for p in P] for a in levels(k)]).T     # r x dim P_k
        U.append(_colspace(E, tol))
    Q = [None]
    for k in range(1, d):
        M = U[d - k].T @ np.diag(lam) @ U[k]
        Q.append(U[k] @ _colspace(M.conj().T, tol))                                     # r x dim A_k, orthonormal
    f = [Q[1].conj().T @ P[:, i] for i in range(3)]
    A = {k: [Q[k + 1].conj().T @ np.diag(P[:, i]) @ Q[k] for i in range(3)] for k in range(1, d - 1)}
    b = [(lam * P[:, i]) @ Q[d - 1] for i in range(3)]
    return f, A, b, [Q[k].shape[1] for k in range(1, d)]


def gram_sdp(f, A, b, sizes, d, tol=TOL):
    """max gt  s.t.  1 - f_i^* G_1 f_i >= 0,  G_k - A_{k,i}^* G_{k+1} A_{k,i} >= 0,  G_{d-1} - gt b_i^* b_i >= 0."""
    HB = [herm_basis(s) for s in sizes]
    offs = np.cumsum([0] + [s * s for s in sizes]); nv = int(offs[-1]) + 1
    rows, cols, vals, bb, cones = [], [], [], [], []
    r0 = 0

    def add_block(const, terms):
        nonlocal r0
        m = const.shape[-1]
        e0 = svec(const)
        for v0, coeffs in terms:                         # coeffs: (nvars_block, m, m)
            E = svec(coeffs)                             # (nvars_block, L)
            vi, li = np.nonzero(np.abs(E) > 1e-15)
            rows.extend((r0 + li).tolist()); cols.extend((v0 + vi).tolist()); vals.extend((-E[vi, li]).tolist())
        bb.extend(e0.tolist()); r0 += len(e0); cones.append(clarabel.PSDTriangleConeT(2 * m))

    for i in range(3):
        fi = f[i]
        add_block(np.array([[1.0 + 0j]]), [(offs[0], -np.einsum('j,tjk,k->t', fi.conj(), HB[0], fi)[:, None, None])])
        for k in range(1, d - 1):
            Ak = A[k][i]; n0 = sizes[k - 1]
            add_block(np.zeros((n0, n0), complex),
                      [(offs[k - 1], HB[k - 1]), (offs[k], -np.einsum('ji,tjk,kl->til', Ak.conj(), HB[k], Ak))])
        n0 = sizes[d - 2]
        add_block(np.zeros((n0, n0), complex), [(offs[d - 2], HB[d - 2]), (nv - 1, -np.outer(b[i].conj(), b[i])[None])])
    Am = sp.csc_matrix((vals, (rows, cols)), shape=(r0, nv)); q = np.zeros(nv); q[-1] = -1.0
    s = clarabel.DefaultSettings(); s.verbose = False; s.max_iter = 400
    s.tol_gap_abs = tol; s.tol_gap_rel = tol; s.tol_feas = tol; s.tol_ktratio = 1e-8
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), q, Am, np.array(bb), cones, s).solve()
    return float(sol.x[-1])


def tau_of(P, lam, d):
    return np.array([sum(l * np.prod(p ** np.array(a)) for p, l in zip(P, lam)) for a in levels(d)])


def newton_refine(c, a1, a2, th, iters=12):
    for _ in range(iters):
        E = np.exp(1j * (np.outer(th[:, 0], a1) + np.outer(th[:, 1], a2))) * c
        p = E.sum(1); p1 = (E * (1j * a1)).sum(1); p2 = (E * (1j * a2)).sum(1)
        p11 = (E * (-a1 * a1)).sum(1); p12 = (E * (-a1 * a2)).sum(1); p22 = (E * (-a2 * a2)).sum(1)
        g1 = 2 * np.real(np.conj(p) * p1); g2 = 2 * np.real(np.conj(p) * p2)
        h11 = 2 * np.real(np.conj(p1) * p1 + np.conj(p) * p11); h12 = 2 * np.real(np.conj(p1) * p2 + np.conj(p) * p12)
        h22 = 2 * np.real(np.conj(p2) * p2 + np.conj(p) * p22)
        det = h11 * h22 - h12 * h12; neg = (h11 < 0) & (det > 0); dd = np.where(neg, det, 1)
        s1 = np.where(neg, -(h22 * g1 - h12 * g2) / dd, g1 / (np.abs(h11) + np.abs(h22) + 1e-12))
        s2 = np.where(neg, -(-h12 * g1 + h11 * g2) / dd, g2 / (np.abs(h11) + np.abs(h22) + 1e-12))
        st = np.sqrt(s1 * s1 + s2 * s2); fac = np.minimum(1, 0.05 / np.maximum(st, 1e-300))
        th = th + np.stack([s1 * fac, s2 * fac], 1)
    v = np.abs((np.exp(1j * (np.outer(th[:, 0], a1) + np.outer(th[:, 1], a2))) * c).sum(1))
    return th % (2 * np.pi), v


class DualNorm:
    """||tau||_* by an SOCP over a persistent set of torus points, enlarged by Newton-refined local maxima of the
    current maximiser until its refined supremum is <= 1 + stol.  |p(z)| on T^3 equals |p(1, e^{it1}, e^{it2})|."""

    def __init__(self, d, K0=12, Kf=128, stol=1e-10, maxround=60):
        L = levels(d); self.a1 = np.array([a[1] for a in L]); self.a2 = np.array([a[2] for a in L]); self.n = len(L)
        th = 2 * np.pi * np.arange(K0) / K0; u, v = np.meshgrid(th, th, indexing='ij')
        self.base = np.stack([u.ravel(), v.ravel()], 1); self.pts = np.zeros((0, 2)); self.Kf = Kf; self.stol = stol; self.maxround = maxround

    def socp(self, tau, pts):
        E = np.exp(1j * (np.outer(pts[:, 0], self.a1) + np.outer(pts[:, 1], self.a2))); n = self.n; npt = len(E)
        R = np.zeros((3 * npt, 2 * n)); R[1::3, :n] = -E.real; R[1::3, n:] = E.imag; R[2::3, :n] = -E.imag; R[2::3, n:] = -E.real
        bb = np.zeros(3 * npt); bb[0::3] = 1; q = np.r_[tau.real, -tau.imag]
        s = clarabel.DefaultSettings(); s.verbose = False; s.tol_gap_abs = 1e-12; s.tol_gap_rel = 1e-12; s.tol_feas = 1e-12
        sol = clarabel.DefaultSolver(sp.csc_matrix((2 * n, 2 * n)), -q, sp.csc_matrix(R), bb,
                                     [clarabel.SecondOrderConeT(3)] * npt, s).solve()
        x = np.array(sol.x); return x[:n] + 1j * x[n:]

    def grid(self, c, K):
        A = np.zeros((K, K), complex); np.add.at(A, (self.a1 % K, self.a2 % K), c)
        return np.abs(np.fft.ifft2(A)) * K * K

    def local_max(self, c, thr=0.7):
        K = self.Kf; v = self.grid(c, K); m = v >= thr * v.max()
        for s0 in (-1, 1):
            m &= v >= np.roll(v, s0, 0); m &= v >= np.roll(v, s0, 1)
        idx = np.nonzero(m.ravel())[0]
        th = np.stack([2 * np.pi * (idx // K) / K, 2 * np.pi * (idx % K) / K], 1)
        th, vv = newton_refine(c, self.a1, self.a2, th, iters=30)
        return th, vv

    def sup(self, c):
        th, vv = self.local_max(c); return max(vv.max(), self.grid(c, self.Kf).max())

    def __call__(self, tau):
        pts = np.vstack([self.base, self.pts])
        for _ in range(self.maxround):
            c = self.socp(tau, pts); th, v = self.local_max(c); vm = max(v.max(), 1e-300)
            if vm <= 1 + self.stol: break
            add = th[v > 1 + 0.5 * self.stol]
            pts = np.vstack([pts, add[np.argsort(-v[v > 1 + 0.5 * self.stol])][:60]])
        vm = self.sup(c)
        # keep only the near-active points (warm start for the next call)
        E = np.abs(np.exp(1j * (np.outer(pts[:, 0], self.a1) + np.outer(pts[:, 1], self.a2))) @ c)
        self.pts = np.vstack([th[v >= 0.95 * vm], pts[E >= 0.9 * vm]])
        return abs(np.sum(tau * c)) / vm, c / vm


def pack(P, lam): return np.r_[np.c_[P.real, P.imag].ravel(), lam.real, lam.imag]


def unpack(x, r):
    z = x[:6 * r].reshape(r, 6); return z[:, :3] + 1j * z[:, 3:], x[6 * r:7 * r] + 1j * x[7 * r:8 * r]


def normalize(x, r, d):
    P, lam = unpack(x, r); nr = np.linalg.norm(P, axis=1); P = P / nr[:, None]; lam = lam * nr ** d
    ph = P[np.arange(r), np.argmax(np.abs(P), 1)]; ph = ph / np.abs(ph); P = P / ph[:, None]; lam = lam * ph ** d
    return pack(P, lam / np.linalg.norm(lam))


def gt_of(x, r, d, tol=TOL):
    P, lam = unpack(x, r); nr = np.linalg.norm(P, axis=1)
    if nr.min() < 1e-6 or np.abs(lam).min() < 1e-12: return None
    P = P / nr[:, None]; lam = lam * nr ** d
    f, A, b, sizes = gorenstein_model(P, lam, d)
    return gram_sdp(f, A, b, sizes, d, tol), P, lam, sizes


def G_val(x, c, r, d):
    try:
        o = gt_of(x, r, d)
        if o is None: return 0.0
        gt, P, lam, _ = o; v = np.sqrt(max(gt, 0.0)) * abs(np.sum(tau_of(P, lam, d) * c))
        return float(v) if np.isfinite(v) else 0.0
    except Exception:
        return 0.0


def optimize(d, r, x0, iters, rng, pert=0.0):
    """at most 'iters' alternating steps; stops earlier when three consecutive steps gain less than 1e-10."""
    t0 = time.process_time()
    x = normalize(np.asarray(x0, float) + pert * rng.standard_normal(8 * r), r, d)
    DN = DualNorm(d, stol=1e-9, maxround=40); c = None; hist = []
    for it in range(iters):
        gt, P, lam, sizes = gt_of(x, r, d); tau = tau_of(P, lam, d)
        dn, cn = DN(tau)
        if c is None or abs(np.sum(tau * cn)) > abs(np.sum(tau * c)): c = cn
        Fc = float(np.sqrt(max(gt, 0)) * abs(np.sum(tau * c))); hist.append(Fc)
        if len(hist) > 3 and hist[-1] < hist[-4] + 1e-10: break
        res = minimize(lambda y: -G_val(y, c, r, d), x, method='Nelder-Mead',
                       options=dict(maxfev=NM_FEV * len(x), xatol=1e-11, fatol=1e-13, adaptive=True))
        if -res.fun > Fc: x = normalize(res.x, r, d)
    # final evaluation: fresh dual norm with a tight stopping tolerance
    gt, P, lam, sizes = gt_of(x, r, d); tau = tau_of(P, lam, d)
    DNf = DualNorm(d, K0=24, stol=1e-11, maxround=80); DNf.pts = DN.pts; dn, cf = DNf(tau)
    if c is not None:
        alt = abs(np.sum(tau * c)) / DNf.sup(c)
        if alt > dn: dn, cf = alt, c / DNf.sup(c)
    return dict(d=d, r=r, F=float(np.sqrt(gt) * dn), gt=gt, sizes=sizes, x=x.tolist(),
                c_re=cf.real.tolist(), c_im=cf.imag.tolist(), iters=len(hist), cpu=time.process_time() - t0)


def random_start(r, rng):
    P = np.exp(2j * np.pi * rng.random((r, 3)))
    for m in range(r): P[m, (m + rng.integers(3)) % 3] *= 0.3 * rng.random()
    return pack(P, np.exp(2j * np.pi * rng.random(r)))


def lift(o, rng, w=0.05):
    P, lam = unpack(np.array(o['x']), 3)
    q = rng.standard_normal(3) + 1j * rng.standard_normal(3)
    return pack(np.vstack([P, q / np.linalg.norm(q)]), np.r_[lam, w * np.linalg.norm(lam) * np.exp(2j * np.pi * rng.random())])


def unpack_stored(o):
    """packed parameters of a stored model; the "tangent" form stores a rank-four functional
    tau = tau_base + eps * |lam_base| * e^{i phase} ev_{xi4} through its rank-three base, the unit vector xi4 and eps."""
    if o.get('param', 'x') == 'tangent':
        P, lam = unpack(np.array(o['base_x'], float), 3)
        xi4 = np.array(o['xi4_re']) + 1j * np.array(o['xi4_im'])
        lam4 = o['eps'] * np.linalg.norm(lam) * np.exp(1j * o['phase'])
        return pack(np.vstack([P, xi4]), np.r_[lam, lam4])
    return np.array(o['x'], float)


def tangent_form(o):
    """the "tangent" form of a rank-four model (see unpack_stored)."""
    P, lam = unpack(np.array(o['x'], float), 4)
    m = int(np.argmin(np.abs(lam))); keep = [k for k in range(4) if k != m]
    nb = np.linalg.norm(lam[keep]); s4 = np.linalg.norm(P[m])
    xi4 = P[m] / s4; lam4 = lam[m] * s4 ** o['d']
    return dict(d=o['d'], r=4, param='tangent', F_recorded=o['F'], base_x=pack(P[keep], lam[keep]).tolist(),
                xi4_re=xi4.real.tolist(), xi4_im=xi4.imag.tolist(), eps=float(abs(lam4) / nb),
                phase=float(np.angle(lam4)), sizes=o['sizes'], c_re=o['c_re'], c_im=o['c_im'])


def stored_entry(o):
    if o['r'] == 4 and min(np.abs(unpack(np.array(o['x']), 4)[1])) < 1e-2 * np.linalg.norm(unpack(np.array(o['x']), 4)[1]):
        return tangent_form(o)
    return dict(d=o['d'], r=o['r'], F_recorded=o['F'], x=o['x'], sizes=o['sizes'], c_re=o['c_re'], c_im=o['c_im'])


def load_stored(path):
    if path and os.path.exists(path):
        return {(o['d'], o['r']): o for o in json.load(open(path))}
    return {}


def verify_stored(o):
    """value of the stored functional with its stored dual polynomial c: sqrt(gt) |tau(c)| / sup_{T^3} |c|."""
    d, r = o['d'], o['r']; x = unpack_stored(o)
    gt, P, lam, sizes = gt_of(x, r, d); tau = tau_of(P, lam, d)
    c = np.array(o['c_re']) + 1j * np.array(o['c_im'])
    return float(np.sqrt(max(gt, 0.0)) * abs(np.sum(tau * c)) / DualNorm(d, K0=24).sup(c)), sizes


def run(d, restarts, iters, seed, log, stored):
    """rank 3: polish of the stored rank-3 model (if any) plus random starts; rank 4: polish of the stored rank-4
    model (if any), lifts of the best rank-3 model by a fourth point of relative weight 1e-1, 1e-2, 1e-3, and random
    starts.  'restarts' counts the starts per rank; the starts of rank r use np.random.default_rng([seed, d, r])."""
    res = {3: [], 4: []}
    rng3 = np.random.default_rng([seed, d, 3])
    starts3 = ([('stored', unpack_stored(stored[(d, 3)]))] if (d, 3) in stored else [])
    starts3 += [('random', None)] * max(0, restarts - len(starts3))
    for s, (kind, x0) in enumerate(starts3[:max(restarts, 1)]):
        o = optimize(d, 3, x0 if x0 is not None else random_start(3, rng3), iters, rng3); o['start'] = kind
        res[3].append(o); print(f'd={d} r=3 start {s} ({kind}): F={o["F"]:.10f}', file=log, flush=True)
    b3 = max(res[3], key=lambda o: o['F'])
    rng4 = np.random.default_rng([seed, d, 4])
    starts4 = ([('stored', unpack_stored(stored[(d, 4)]))] if (d, 4) in stored else [])
    s = 0
    while len(starts4) < max(restarts, 1):
        starts4.append(('lift', -1 - (s // 2) % 3) if s % 2 == 0 else ('random', None)); s += 1
    for s, (kind, x0) in enumerate(starts4):
        if kind == 'lift': x0 = lift(b3, rng4, w=10.0 ** x0)
        elif kind == 'random': x0 = random_start(4, rng4)
        o = optimize(d, 4, x0, iters, rng4); o['start'] = kind
        res[4].append(o)
        print(f'd={d} r=4 start {s} ({kind}): F={o["F"]:.10f} sizes={o["sizes"]}', file=log, flush=True)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--degrees', default='3,4,5,6')
    ap.add_argument('--restarts', type=int, default=1, help='starts per rank and degree')
    ap.add_argument('--nm', type=int, default=10, help='Nelder-Mead evaluations per parameter in each x-step')
    ap.add_argument('--iters', type=int, default=3, help='maximal number of alternating steps per start')
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--stored', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'stored_models.json'),
                    help='JSON file with previously found models used as starting points ("" for none)')
    ap.add_argument('--out', default=None)
    ap.add_argument('--verify-only', action='store_true', help='only re-evaluate the stored models of the given degrees')
    ap.add_argument('--save-best', default=None, help='write the best rank-3 and rank-4 model of each degree here '
                    '(format of stored_models.json)')
    a = ap.parse_args()
    global NM_FEV
    NM_FEV = a.nm
    stored = load_stored(a.stored)
    degrees = list(map(int, a.degrees.split(',')))
    t0 = time.time(); ok = True
    for key in sorted(stored):
        if key[0] not in degrees: continue
        o = stored[key]; Fv, sizes = verify_stored(o); good = abs(Fv - o['F_recorded']) < VERIFY_TOL; ok &= good
        print(f'stored model d={key[0]} r={key[1]} ({o.get("param", "x")}): F={Fv:.10f}, recorded {o["F_recorded"]:.10f}, '
              f'layer dims {sizes}: {"ok" if good else "MISMATCH"}')
    if a.verify_only:
        sys.exit(0 if ok else 1)
    summary = []; full = {}; best = []
    for d in degrees:
        res = run(d, a.restarts, a.iters, a.seed, sys.stderr, stored)
        F3 = max(o['F'] for o in res[3]); F4 = max(o['F'] for o in res[4])
        b4 = max(res[4], key=lambda o: o['F'])
        summary.append(dict(d=d, F_rank3=F3, F_rank4=F4, gap=F4 - F3, sizes_rank4=b4['sizes'],
                            starts_rank3=len(res[3]), starts_rank4=len(res[4]), iters=a.iters, seed=a.seed))
        full[d] = res
        best += [stored_entry(max(res[3], key=lambda o: o['F'])), stored_entry(b4)]
    print(f'{"d":>2} {"rank 3":>13} {"rank 4":>13} {"rank4 - rank3":>14}  starts  layer dims (rank 4)')
    for s_ in summary:
        print(f'{s_["d"]:>2} {s_["F_rank3"]:13.8f} {s_["F_rank4"]:13.8f} {s_["gap"]:14.2e}  {s_["starts_rank3"]:>2}/{s_["starts_rank4"]:<2}  {s_["sizes_rank4"]}')
    print(f'wall time {time.time() - t0:.1f} s')
    if a.out:
        json.dump(dict(summary=summary, runs={str(k): v for k, v in full.items()}), open(a.out, 'w'))
    if a.save_best:
        json.dump(best, open(a.save_best, 'w'))
    if not ok:
        sys.exit(1)


if __name__ == '__main__':
    main()
