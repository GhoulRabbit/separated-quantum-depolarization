# Formal verification of the hypercontractivity estimates

The [current paper](../paper.pdf) contains the full proofs. The Lean project verifies nine real-variable statements in the doubling argument and retains 25 earlier results on the logarithmic endpoint. All modules are rebuilt together.

## Version 3.0, Section 6

| Source | Exact scope |
|---|---|
| [Lift](Sharp/Lift.lean) | Positivity of two polynomials on the nonnegative quadrant. Both rational endpoint inequalities of Lemma 6.2 for 1 < w ≤ v. The transfer to interior ratios is conditional on the secant comparison proved in the paper. |
| [Energy](Sharp/Energy.lean) | The binary square identity under m(ad+2)=1 and d>0. Absorption of the quadratic loss and the two cases in equation (28), with the scalar bounds supplied as hypotheses. |
| [Average](Sharp/Average.lean) | Stationary weight, cost and slack identities. The averaged quadratic-energy inequality from the stated constraints on means and squared norms. |

The operator estimates on the two Gram matrices and the secant and support arguments are analytic steps in the paper. The separate [polynomial certificate](../checks/curvature.py) uses exact rational operations in Python. The tensorization theorem as a whole is proved in the text.

## Version 2.0, Lemma 4.2

The following five modules verify equation (14) of the [previous paper](https://github.com/GhoulRabbit/separated-quantum-depolarization/blob/v2.0/paper.pdf). The current proof of the endpoint instead differentiates the finite-exponent comparison.

The final statement is [Sharp.mixed_corner](Sharp/Corner.lean). For every real w > 1, s ≥ 1 and 0 ≤ t ≤ 1, let a(t) = 1 − t + tw. The left side in the code is

    log (((a(t)² + s − 1)(a(1−t)² + s − 1))/(s²w²)) / 2.

With L = w² the right side is

    L log L / (L−1) − log ((1+L)s² / (s²+L)) − 2L / (s²+L).

The variable t in this code is u in the lemma. The proof includes the boundary values s = 1 and t = 0 or 1. The case w = 1 belongs to the equal-weight argument in the paper. The lemma has no extremization, regularity or numerical hypotheses.

| Module | What is verified |
|---|---|
| [Basics](Sharp/Basics.lean) | The logarithmic lower estimate and the reduction for v ≤ 1 |
| [Boundary](Sharp/Boundary.lean) | Derivative and sign on the curve zv = 1 |
| [Envelope](Sharp/Envelope.lean) | The two endpoint bounds using the sign of the derivative at fixed v |
| [Mixed](Sharp/Mixed.lean) | The product as a quadratic in 4t(1−t) and its logarithmic bound for zv ≤ 1 |
| [Corner](Sharp/Corner.lean) | Substitution z = 1/w, v = w/s and the exact comparison of the lemma |

The calculus for the integrated binary deficit, the passage from four corners to the square, the trace inequality, the entropy argument and all operator statements are proved on paper. These five modules formalize the real-variable pointwise inequality only.

## Rebuild

Use Lean 4.19.0 and the mathlib revision in [lakefile.toml](lakefile.toml). In this folder, with Python 3.10 or newer and elan installed, run

    lake update
    lake exe cache get
    lake env python verify.py --report rerun.txt

The script builds the eight source modules and the aggregate import in a fresh directory with warnings treated as errors. It records the source hashes and reports every named lemma's axiom dependencies. Compare [verification.txt](verification.txt) to the new report. A local environment with the pinned mathlib already built can also supply the dependency directories on LEAN_PATH and pass the executable through --lean. Source hashes use LF line endings.
