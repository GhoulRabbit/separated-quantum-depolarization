# Verification of the mixed-weight estimate

[Paper](../paper.pdf), Lemma 4.2, equation (14). The final statement is [Sharp.mixed_corner](Sharp/Corner.lean). For every real w > 1, s ≥ 1 and 0 ≤ t ≤ 1, let a(t) = 1 − t + tw. The left side in the code is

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

The calculus for the integrated binary deficit, the passage from four corners to the square, the trace inequality, the entropy argument and all operator statements are proved on paper. These files formalize the real-variable pointwise inequality only.

## Rebuild

Use Lean 4.19.0 and the mathlib revision in [lakefile.toml](lakefile.toml). In this folder, with Python 3.10 or newer and elan installed, run

    lake update
    lake exe cache get
    lake env python verify.py --report rerun.txt

The script builds the five source modules and the aggregate import in a fresh directory with warnings treated as errors. It records the source hashes and reports every named lemma's axiom dependencies. Compare [verification.txt](verification.txt) to the new report. A local environment with the pinned mathlib already built can also supply the dependency directories on LEAN_PATH and pass the executable through --lean. Source hashes use LF line endings.
