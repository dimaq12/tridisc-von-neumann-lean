# Waring rank three versus rank four: a numerical width test

This directory contains one script, `tridisc_width_test.py`, which compares graded Gorenstein models
of Waring rank three and rank four for the tridisc von Neumann ratio in low degrees. It illustrates
the discussion of the rank-three sufficiency question (Problem "Waring-rank stratification", part (b))
in the paper *Lower bounds for the tridisc von Neumann constant via graded Gorenstein models*.
None of the paper's theorems depends on it, and none of its outputs is a certified bound.

## What is computed

For points `xi_1, ..., xi_r` in `C^3` and weights `lam_1, ..., lam_r`, let
`tau(f) = sum_m lam_m f(xi_m)` on ternary forms of degree `d`, and let
`A_tau = C[z1,z2,z3]/Ann(tau)` be the apolar (Gorenstein) algebra. The script builds the graded
pieces of `A_tau` from the evaluation vectors at the points (using the catalecticant pairing, so the
layer dimensions are those of `A_tau`, e.g. `(1,3,4,4,3,1)` for rank four in degree five) and evaluates

    F(xi, lam) = sqrt(gt) * ||tau||_*,

where `gt` is the optimal value of the Gram semidefinite program (all multiplication blocks
contractive) and `||tau||_*` is the dual norm of `tau` with respect to the supremum norm on the
torus `T^3` (a second-order cone program with cutting planes). For every `(xi, lam)` one has
`F <= C(3, d)`. The script maximises `F` by alternating Nelder-Mead steps in `(xi, lam)` with updates
of the dual polynomial, for rank three and rank four, and reports the best values and their
difference. All conic problems are solved with Clarabel at tolerance `1e-11`.

Starting points: the models stored in `stored_models.json`, random starts, and lifts of the best
rank-three model by a fourth point of small relative weight.

The run is deterministic. Each start is stopped after a fixed number of alternating steps
(`--iters`, or earlier if three consecutive steps gain less than `1e-10`); no timers are used. The
random starts of rank `r` in degree `d` are drawn from their own generator
`numpy.random.default_rng([seed, d, r])`, so adding or removing degrees does not change the other
runs.

## Stored models

`stored_models.json` contains, for `2 <= d <= 8`, the best rank-three models found, and for
`3 <= d <= 8` the best rank-four models, each with its dual polynomial `c` and its value
`F_recorded`. Before optimizing, the script re-evaluates every stored model of the requested
degrees with its stored dual polynomial, `sqrt(gt) |tau(c)| / sup_{T^3} |c|`, which is a model value
for that functional, and stops with exit code 1 if it differs from `F_recorded` by more than `1e-6`.
`--verify-only` performs only this check. Rank-four models whose fourth weight is small (relative
size below `1e-2`, here `d = 4, ..., 8`) are stored in a "tangent" form: the rank-three base, the
unit vector of the fourth point, its relative weight `eps` and its phase. For `d = 7, 8` the layer
dimensions are `(3,4,...,4,3)`; an earlier version of this file listed `(3,4,...,4)` for these
two models, an artefact of the rank detection in a previous version of the script.

## Running

```
pip install -r requirements.txt
python3 tridisc_width_test.py                                     # d = 3..6, one start per rank
python3 tridisc_width_test.py --degrees 2,3,4,5,6,7,8 --verify-only
```

## Results

The stored models for `3 <= d <= 6` are the best ones found in long searches (seed 7, six to eight
starts per rank and degree, about one CPU minute per start); their values, as re-evaluated by
`--verify-only`, are

| d | rank 3 | rank 4 | rank 4 - rank 3 | layer dimensions, rank 4 |
|---|---|---|---|---|
| 3 | 1.25418609 | 1.25457687 | 3.91e-04 | (1,3,3,1) |
| 4 | 1.27957321 | 1.27961739 | 4.42e-05 | (1,3,4,3,1) |
| 5 | 1.29938389 | 1.29943693 | 5.30e-05 | (1,3,4,4,3,1) |
| 6 | 1.31700732 | 1.31699418 | -1.31e-05 | (1,3,4,4,4,3,1) |

The default run (one start per rank, i.e. three alternating steps from each stored model) gives

| d | rank 3 | rank 4 | rank 4 - rank 3 | layer dimensions, rank 4 |
|---|---|---|---|---|
| 3 | 1.25418609 | 1.25457692 | 3.91e-04 | (1,3,3,1) |
| 4 | 1.27957336 | 1.27961740 | 4.40e-05 | (1,3,4,3,1) |
| 5 | 1.29938389 | 1.29943695 | 5.31e-05 | (1,3,4,4,3,1) |
| 6 | 1.31700734 | 1.31699565 | -1.17e-05 | (1,3,4,4,4,3,1) |

(about two minutes; two runs give identical output).

In degrees 4 to 6 the differences are of the size of the changes produced by further polishing
of a single run and cannot be told apart from incomplete convergence. In degree 3 every functional
has Hilbert function (1,3,3,1); the best stored rank-four functional has a fourth weight of
relative size about 0.02 and lies at relative distance about 2e-3 from the rank-three
functionals, and an independent search over linearly independent rank-three nodes reaches 1.25788
(showing that the stored `d = 3` runs above stopped at a non-global local maximum).

The values are local maxima found numerically; they are lower bounds for the suprema over each
model class and carry no claim of global optimality.
