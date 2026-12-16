# Sharp logarithmic Sobolev constants for generalized quantum depolarization

Zirun Nie · Qiuzhen College, Tsinghua University · 17 December 2026 · version 2.0

[Paper](paper.pdf) · [Web edition](https://ghoulrabbit.github.io/separated-quantum-depolarization/) · [Source](paper.tex) · [Lean scope](lean/README.md) · [Version 1.0](https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/v1.0)

## Does the qudit 2-log-Sobolev constant tensorize exactly for a nonuniform stationary state?

Yes, for all faithful stationary states of generalized depolarizing semigroups. The paper proves the reset case of the optimal constants problem posed by Yangjing Dong, Li Gao, Fengning Ou, Penghui Yao and Haigang Zhou in [Section 1.4](https://arxiv.org/abs/2606.17729v3), formulated explicitly in [QIQCOP problem op_3966c7ac3eee354b](https://qiqc-op.com/problem/op_3966c7ac3eee354b/).

At site i the positive generator sends A to γᵢ(A − Tr(σᵢ A) I). Use natural logarithms, the entropy of the square in symmetric weighted coordinates, and the Dirichlet form without an extra factor of two. If site i has rate γᵢ and least stationary eigenvalue mᵢ, Theorem 1.1 gives

    α₂ = minᵢ γᵢ (1 − 2mᵢ) / log((1 − mᵢ) / mᵢ).

The rate multiplier at mᵢ = 1/2 is 1/2. The statement holds at every tensor length and permits different dimensions. Corollary 2.1 also allows one arbitrary KMS-symmetric quantum Markov partner with a positive order-two constant.

Theorem 1.2 is a weighted entropy inequality for rectangular blocks. The proof keeps both spectral weights in a trace expansion and compares the resulting mixed-weight error with the deficit of the two-point inequality. It draws on [Fang's tracial comparison](https://arxiv.org/abs/2610.00187v2). The spectrum may have any multiplicities.

### What changed

The first version proved a logarithmic Sobolev theorem under spectral conditions. Version 2.0 removes these conditions for the entropy theorem. The finite-exponent results in Sections 6–9 still have spectral hypotheses. The extension to every semigroup with positive off-diagonal scaling is a separate problem. Complete modified logarithmic Sobolev inequalities and entropic Ricci curvature use different functionals.

### 任意平稳态下的量子退极化半群，二阶对数索博列夫常数能精确张量化吗？

能。对任意有限维满秩平稳态，每个位置独立按自己的速率重置。整个系统的最优常数等于各位置最优常数的最小值。各位置的维数、速率、平稳态均可不同。第 2 版去掉了熵定理对最小几个特征值间隔的要求。推广到一般有限指数的范数乘法性仍保留文中列出的条件。

## Verification and provenance

* [Lean 4 files](lean/README.md) and [recorded rebuild](lean/verification.txt) cover Lemma 4.2, the pointwise inequality for the mixed corner. The matrix argument and tensorization appear in the paper.
* [Weighted checks](checks/weighted.py) and [output](checks/weighted-results.txt) test the path, Taylor expansion, scalar comparisons, product inequalities and equality examples. [Earlier checks](verify.py) and [rerun](verification.txt) cover the finite norm estimates and the weaker entropy bounds of version 1.0. Numerical tests are illustrations.
* From the repository root, run `python checks/weighted.py` and `python verify.py` with Python 3 and NumPy. The included outputs use the NumPy version listed in the second report. To typeset the paper, run XeLaTeX three times with Times New Roman and TeX Gyre Termes Math installed.
* Astra, an OpenAI Codex assistant, developed the arguments, wrote and revised the text, checked references, and wrote and ran the Lean and numerical checks. The author's role and the scope of verification are given in the Acknowledgment.

## Citation

Zirun Nie. *Sharp logarithmic Sobolev constants for generalized quantum depolarization*. Version 2.0, 17 December 2026. https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/v2.0

[Version 1.0](https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/481d2f2bc5a1c6a53742d1e7fd7bfdae673ced52) was released under the title *Sharp tensorization for quantum depolarization with a separated lower spectrum* on 15 December 2026.
