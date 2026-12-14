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

Starting points: the rank-three models stored in `stored_models.json` (found in earlier runs),
random starts, and lifts of the best rank-three model by a fourth point of small relative weight.

## Running

```
pip install -r requirements.txt
python3 tridisc_width_test.py                 # default: d = 3..6, one start per rank, about 1 minute
python3 tridisc_width_test.py --degrees 5 --restarts 40 --nm 30 --budget 60 --wall 880 --seed 7 --out w_d5.json
```

The second line is the setting used for the values below (one process per degree, about 15 minutes
of one core each). Output: a table `d, rank 3, rank 4, rank4 - rank3, number of starts, layer dimensions`.

## Results (setting of the second line, seed 7)

| d | rank 3 | rank 4 | rank 4 - rank 3 | starts (rank 3 / rank 4) | layer dimensions, rank 4 |
|---|---|---|---|---|---|
| 3 | 1.25418609 | 1.25457687 | 3.91e-04 | 7 / 8 | (1,3,3,1) |
| 4 | 1.27957321 | 1.27961739 | 4.42e-05 | 6 / 7 | (1,3,4,3,1) |
| 5 | 1.29938389 | 1.29943693 | 5.30e-05 | 6 / 6 | (1,3,4,4,3,1) |
| 6 | 1.31700733 | 1.31699422 | -1.31e-05 | 7 / 5 | (1,3,4,4,4,3,1) |

In degrees 4 to 6 the differences are of the size of the changes produced by further polishing
of a single run and cannot be told apart from incomplete convergence. In degree 3 every functional
has Hilbert function (1,3,3,1); the best rank-four functional found has a fourth weight of relative
size about 0.02 and lies at relative distance about 2e-3 from the rank-three functionals, and it
improves on the best rank-three value by 3.9e-4.

The values are local maxima found numerically; they are lower bounds for the suprema over each
model class and carry no claim of global optimality.
