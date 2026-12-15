# Sharp tensorization for quantum depolarization with a separated lower spectrum

Zirun Nie · Qiuzhen College, Tsinghua University · 15 December 2026 · Version 1.0

[Preprint](paper.pdf) · [TeX source](paper.tex) · [Numerical checks](verify.py) · [Recorded run](verification.txt)

## When does the sharp hypercontractive time tensorize for generalized qudit depolarizing channels?

Dong, Gao, Ou, Yao and Zhou ask for the optimal constants in local dimension at least three in [Section 1.4 of arXiv:2606.17729v3](https://arxiv.org/pdf/2606.17729v3#page=6). This paper gives an exact answer under spectral separation. It treats the weighted Schatten norms obtained by sandwiching an observable between two powers of the faithful reference state.

Let m and b be the first and third smallest eigenvalues, counting multiplicity, and put c(m) = log((1−m)/m)/(1−2m), with c(1/2) = 2. In dimension two take b = ∞.

* **All times at a fixed exponent.** For real q > 2, if b/m ≥ (q−1)^(2q/(q−2))/4, the weighted 2→q norm at every time is the classical two-point norm on masses m and 1−m. It multiplies with the induced 2→q norm of every completely positive auxiliary map.
* **All higher exponents at the threshold.** If b/m ≥ [(1−m)c(m)]², the optimal 2→q hypercontractive threshold agrees with the classical two-point threshold for every real q > 2 and every tensor power. Corollary 4.3 applies, for example, to the spectrum (1,2,10)/13.
* **Sharp 2-log-Sobolev inequality.** If b/m ≥ e⁴/4 at each site, the product constant at rates tᵢ is minᵢ tᵢ/c(mᵢ). Theorem 5.1 gives a wider sufficient condition and allows the smallest eigenvalue to have arbitrary multiplicity.

When the lowest eigenvalue has multiplicity at least three, replace b throughout by the next distinct eigenvalue, or ∞ for a tracial state. Corollary 4.4 proves the norm statements using [Fang’s block comparison, Theorem 3.1 and Appendix B](https://arxiv.org/pdf/2610.00187v2). Theorem 5.1 gives the sharper entropy condition c(m) + log(mb)/2 ≥ 2 − log 2. For general spectra, Theorem 5.1 combines a spectral estimate with interpolation from exponent three, using [Dong et al., Theorems 3.7 and 3.9](https://arxiv.org/pdf/2606.17729v3). The smaller coefficient may be used at each site. Theorems 1.1 and 1.2 use a two-by-two compression and a sharp quadratic estimate on the remaining blocks. Exact tensorization for a general nontracial spectrum is still open. See also [QIQCOP Zoo, op_3966c7ac3eee354b](https://qiqc-op.com/problem/op_3966c7ac3eee354b/).

## 非迹态的高维量子退极化半群何时有精确的超收缩时间？

设最小、第三小特征值为 m、b，按重数排列。论文给出一类谱条件，使任意多个量子系统共同作用时的超收缩阈值恰好等于经典二点空间的阈值。例如，平衡态的三个特征值为 (1,2,10)/13 时，这个结论对每个实数 q > 2 同时成立。最小特征值的重数至少为三时，可将 b 换为下一个不同的特征值。论文还给出最优对数索博列夫常数及更宽的适用条件。对任意谱还给出逐站点取优的定量界。一般谱的精确张量化仍然待解。

## Verification and attribution

Run `python verify.py` with NumPy. The recorded environment and tolerances are in [verification.txt](verification.txt) and the script. The recorded 7,936 checks cover finite examples, equality cases, repeated eigenvalues and derivatives. The proofs are analytic, with no Lean verification. The acknowledgment describes the author's role and the contributions of Astra, an OpenAI Codex assistant.

## Citation

Zirun Nie. *Sharp tensorization for quantum depolarization with a separated lower spectrum*. Version 1.0, 15 December 2026. [Preprint page](https://ghoulrabbit.github.io/separated-quantum-depolarization/).
