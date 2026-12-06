# Hausdorff dimension of Takagi graphs for real bases

**Timofei Iuzhakov** · Preprint v1.0.0 · 6 December 2026 · <yuzhakovtimofei@gmail.com>

[Read the paper (PDF)](iuzhakov-takagi-real-bases.pdf) · [LaTeX source](iuzhakov-takagi-real-bases.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

**Lean 4 verification.** The supplement proves the graph and natural-measure dimension formulas for every phase when $0<\lambda\le 1/b$. Above the threshold it proves upper bounds for both the graph dimension and the almost-everywhere upper local dimension of its measure and the uniform lower bound on the explicit first-harmonic series. It also checks the dimension-one consequence of cancellation for general profiles. The supercritical dimension equality and the full phase-spectrum theorem still require Lean proofs. [Proofs, coverage and reproduction instructions](formalization/README.md) · [Axiom audit](formalization/Audit.lean)

## The graph dimension theorem

Let $\phi(u)=\operatorname{dist}(u,\mathbb Z)$ be the periodic tent function. Fix any real base $b>1$, any $0<\lambda<1$, and any sequence of phases $\theta_0,\theta_1,\ldots$ in $\mathbb R/\mathbb Z$. The paper considers the graph of

$$
T_\theta(x)=\sum_{j=0}^\infty \lambda^j\phi(\theta_j+b^jx).
$$

On every interval $J$ of positive length, its Hausdorff dimension is

$$
\dim_H\operatorname{graph}(T_\theta|_J)=
\begin{cases}
1, & 0<\lambda\le b^{-1},\\
2+\dfrac{\log\lambda}{\log b}, & b^{-1}<\lambda<1.
\end{cases}
$$

The result includes the all-zero sequence and every prescribed sequence that varies with the scale. On each bounded interval $J$ of positive length, sampling $x$ uniformly from $J$ and mapping it to $(x,T_\theta(x))$ gives an exact-dimensional probability with the same dimension. Thus the local dimension exists and equals the displayed value for almost every sampled point. The exceptional set of inputs may depend on the phases.

The unshifted real-power question is stated explicitly by Yu, Selmi, Liang and Li. Earlier work of Mauldin and Williams gives a lower bound approaching the predicted exponent at large bases. The new assertion covers every real base and prescribed phase, including zero, with the same exponent for the natural graph measure. [Yu et al.](https://doi.org/10.1016/j.cam.2026.117799) · [Mauldin and Williams](https://doi.org/10.1090/S0002-9947-1986-0860394-7)

## A worked test at the golden ratio

Take $b=\varphi=(1+\sqrt5)/2$ and $\lambda=\varphi^{-3/4}$. Then $b^{-1}<\lambda<1$ and the formula gives $2+\log_b(\lambda)=5/4$. One can also see directly why the first Fourier harmonic used in the proof survives. If $\varphi^n$ were an integer for some $n\ge1$, its conjugate $(-\varphi^{-1})^n$ would be that same integer. Their absolute values lie on opposite sides of one.

At frequency $1$, another scale can contribute only if $b^n$ is an integer for some $n\ge1$. At this base the sole contribution therefore has modulus $|\widehat\phi(1)|=1/\pi^2$ for every phase sequence. The paper's projection and transfer theorems turn this nonzero coefficient into the lower bound for the graph. The same calculation applies with arbitrary $\lambda\in(\varphi^{-1},1)$.

For an arbitrary base, the tent satisfies $\widehat\phi(k)=-1/(\pi^2k^2)$ at odd $k$ and $\widehat\phi(k)=0$ at nonzero even $k$. If $m=b^h$ is the first positive integral power taking an integer value, the other possible frequencies at this harmonic are $m^\ell$ for $\ell\ge1$. An even $m$ makes them all vanish. For odd $m\ge3$, the sum of their possible moduli, divided by $|\widehat\phi(1)|$, is at most

$$
\sum_{\ell\ge1}(m^{-2}\lambda^{-h})^\ell < \frac{1}{m-1}\le\frac12
\qquad(b^{-1}<\lambda<1).
$$

This gives the uniform lower bound $1/(2\pi^2)$ for the modulus of the frequency-one coefficient of the two-sided increment test, regardless of the phases.

## Other periodic profiles

For a fixed nonconstant continuous periodic polygonal profile, the paper also determines the set of graph dimensions attainable by changing the phases. In the range $b^{-1}<\lambda<1$, write $D=2+\log_b\lambda$. On every interval of positive length the spectrum is either $\{D\}$ or the full interval $[1,D]$. The latter case occurs exactly when a two-sided phase makes the increment series vanish identically. When this is possible, a periodic phase witnesses cancellation, and each $d\in[1,D]$ is attained simultaneously on all intervals by one sequence extending any prescribed finite prefix.

For each such profile, the exceptional parameter pairs admitting cancellation are all common integer roots $(R^{1/n},L^{1/n})$, $n\ge1$, of a finite list of pairs $(R,L)$ with rational $R>1$. The knots and slope jumps determine the test. For algebraic input data it is effective. For arbitrary real input it uses exact comparisons. The tent's first-harmonic estimate rules out this exceptional case at every base.

## Citation

Timofei Iuzhakov. *Hausdorff dimension of Takagi graphs for real bases*. Preprint, version 1.0.0, 6 December 2026. [BibTeX](CITATION.bib) · [Citation File Format](CITATION.cff)
