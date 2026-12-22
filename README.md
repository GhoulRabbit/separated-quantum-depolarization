# Exact hypercontractivity for generalized quantum depolarization

Zirun Nie · Qiuzhen College, Tsinghua University · 17 December 2026 · Version 3.0

[Paper](paper.pdf) · [Web edition](https://ghoulrabbit.github.io/separated-quantum-depolarization/) · [TeX](paper.tex) · [Lean scope](lean/README.md) · [Cite](CITATION.cff)

## Multiplicativity of the weighted 2-to-q norm

Does the weighted 2-to-q norm of a generalized depolarizing channel multiply under tensor products?

Yes for every faithful stationary state, finite dimension, real q ≥ 2 and attenuation 0 ≤ ρ ≤ 1. The auxiliary factor can be any complex linear map between matrix spaces. This gives exact tensorization of quantum hypercontractivity, including noninteger exponents and nonuniform qudit resets.

For Δ(A) = ρA + (1−ρ) Tr(σA)I, use the Schatten p-norm of σ^(1/(2p)) A σ^(1/(2p)). Write m for the least eigenvalue of σ. At 0 < ρ ≤ 1 and finite q > 2, the squared 2 → q norm is

    sup over r ≥ 1 of (1−m+m r^q)^(2/q) / ((1−m+mr)^2 + m(1−m)(r−1)^2/ρ²).

For m < 1/2 set L = (1−m)/m and A = ((L−1)/(L^(2/q)−1)−m)/(1−m). For m = 1/2 take A = q−1. The norm equals one exactly when ρ² A ≤ 1. Theorem 7.1 recovers exact tensorization of the order-two log-Sobolev constant.

## The original hypercontractivity problem

The generalized quantum depolarization case of the optimal parameters question in [Dong, Gao, Ou, Yao and Zhou, Section 1.4](https://arxiv.org/abs/2606.17729v3). The wider class with positive off-diagonal scaling is discussed separately. The order-two endpoint also answers [QIQCOP op_3966c7ac3eee354b](https://qiqc-op.com/problem/op_3966c7ac3eee354b/). See [Fang, Section 3 and Appendix B](https://arxiv.org/abs/2610.00187v2) for the tracial comparison and norm formula.

## Verification of the result

- [curvature.py](checks/curvature.py) uses Python 3.10+ with only the standard library. It recomputes all fifteen exact sign tests in Appendix A. Run `python checks/curvature.py` and compare the [output](checks/curvature-results.txt).
- [bernstein.py](checks/bernstein.py) gives an independent calculation in SymPy 1.13.3. It interpolates the quadratic from three values and transforms both variables to the Bernstein basis. Compare [counts](checks/bernstein-results.txt).
- [exponents.py](checks/exponents.py) runs numerical diagnostics including rectangular matrices, both Gram matrices, two-point contacts and partial transposition. Compare the [test log](checks/exponents-results.txt). Earlier version diagnostics remain in [verify.py](verify.py) and [weighted.py](checks/weighted.py). Numerical tests use NumPy.
- [Lean 4.19.0](lean/README.md) verifies nine scalar results from Section 6 and 25 earlier results on the endpoint. The [audit](lean/verification.txt) lists the declarations, hashes and axiom dependencies.
- Compile the source three times with XeLaTeX and installed Times New Roman and TeX Gyre Termes Math. The acknowledgment describes the work of Astra, an AI assistant from OpenAI.

## 量子退极化的超压缩性与对数索博列夫常数

量子退极化的超压缩性与对数索博列夫常数是否精确张量化？

最小特征值决定加权 2 → q 范数。不同维数、平稳态与衰减系数的独立量子重置可以混合，所有实数 q ≥ 2 都适用。附录给出 15 个多项式的精确核验。Lean 覆盖降幂的标量估计和第二版的端点引理。

## Versions

- [3.0](https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/v3.0) removes spectral restrictions for the full weighted 2 → q norm, with arbitrary linear partners.
- [2.0](https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/v2.0) proves the sharp order-two logarithmic Sobolev inequality for all faithful states and keeps the separated-spectrum finite-exponent results.
- [1.0](https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/v1.0) gives the original separated-spectrum theorem and the general criterion for pairs of blocks.

## Citation

Zirun Nie. “Exact hypercontractivity for generalized quantum depolarization.” Version 3.0, 17 December 2026. https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/v3.0
