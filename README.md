# Hausdorff dimension of Takagi graphs for real bases

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.1.0 · Manuscript dated 7 December 2026 · Archived 9 December 2026

[Zenodo preprint (DOI 10.5281/zenodo.24990650)](https://doi.org/10.5281/zenodo.24990650) · [Read the paper (PDF)](iuzhakov-takagi-real-bases.pdf) · [Abstract](https://ppadfoot.github.io/takagi-real-bases/) · [LaTeX](iuzhakov-takagi-real-bases.tex) · [Lean formalization](formalization/README.md) · [BibTeX](CITATION.bib) · [Author website](https://ppadfoot.github.io/) · [All four papers on fractal geometry](https://ppadfoot.github.io/weierstrass-real-bases/papers/)

The [web edition](https://ppadfoot.github.io/takagi-real-bases/iuzhakov-takagi-real-bases-web.pdf) makes the version and DOI visible on the title page. [Web edition source](iuzhakov-takagi-real-bases-web.tex). The original PDF and LaTeX source of the Zenodo release are unchanged.

## What is the Hausdorff dimension of the Takagi–Landsberg graph?

At base 2 and zero phases, varying the amplitude gives the Takagi–Landsberg family. At amplitude 1/2 we recover the classical Takagi function, also called the blancmange curve. Theorem A allows every real base greater than one, including non-integer bases, and a different phase at each scale. Theorem B treats cancellation for general piecewise linear profiles.

## The Takagi series and the dimension problem

Let $b>1$ be a real base, $0<\lambda<1$ an amplitude factor, and $\psi$ a continuous, 1-periodic real-valued function. Fix a sequence of phases $\theta=(\theta_n)_{n\geq 0}$, each defined modulo 1. For $x\in\mathbb{R}$, the generalized Takagi series is the uniformly convergent sum

$$
T_{\psi,\theta}(x)=\sum_{n=0}^{\infty}\lambda^n\psi(b^n x+\theta_n).
$$

The frequencies are the ordinary real powers $b^n$. The **tent profile** is $\phi(x)=\min_{k\in\mathbb{Z}}|x-k|$, the distance to the nearest integer. The classical Takagi function corresponds to $\psi=\phi$, $b=2$, $\lambda=1/2$ and all phases zero.

For an interval $I$ of positive length, write $G_I(f)$ for the graph of $f$ over $I$ and $\dim_H$ for Hausdorff dimension. The paper determines $\dim_H G_I(T_{\phi,\theta})$ for every prescribed phase sequence. It also asks which dimensions can occur when a piecewise linear profile, the base and the amplitude are fixed and only the phases vary.

On a bounded interval $I$ of positive length, the **natural graph measure** is the image of normalized length on $I$ under $x\mapsto(x,f(x))$. It has **exact dimension** $d$ if the mass of a ball of radius $r$ about almost every point of this measure is $r^{d+o(1)}$ as $r$ tends to zero.

## Theorem A. The tent with prescribed phases

For every real $b>1$, every $0<\lambda<1$, every prescribed $\theta$ and every interval $I$ of positive length,

$$
\dim_H G_I(T_{\phi,\theta})=\max\lbrace 1, 2+\log_b\lambda\rbrace.
$$

On every bounded such interval the natural graph measure has the same exact dimension. In particular, the graph and its measure have dimension $3/2$ at $(b,\lambda)=(e^4,e^{-2})$ and $5/4$ at the golden ratio $b=(1+\sqrt{5})/2$ with $\lambda=b^{-3/4}$. [Theorem A, p. 1](iuzhakov-takagi-real-bases.pdf#page=1)

## Theorem B. The phase spectrum for piecewise linear profiles

Fix a nonconstant continuous 1-periodic profile $\psi$ with finitely many linear pieces per period. Suppose $1/b<\lambda<1$ and put $D=2+\log_b\lambda$. For a two-sided sequence of phases $V=(V_j)_{j\in\mathbb{Z}}$, define the height increment at displacement $u\in\mathbb{R}$ by

$$
F_V(u)=\sum_{j\in\mathbb{Z}}\lambda^j\bigl[\psi(V_j+b^j u)-\psi(V_j)\bigr].
$$

For $j<0$ the Lipschitz constants of the summands are bounded by a constant times $(b\lambda)^j$. Since $b\lambda>1$, the negative-index sum converges locally uniformly. Call $V$ **cancelling** if $F_V(u)=0$ for every $u$. This condition determines the entire set of attainable graph dimensions.

- **If no cancelling sequence exists**, every prescribed $\theta$ gives graph dimension $D$ on every interval of positive length. The natural graph measure on each bounded such interval has exact dimension $D$.
- **If a cancelling sequence exists**, the attainable graph dimensions form the whole interval $[1,D]$. For every $d\in[1,D]$ and every prescribed finite prefix, there is a single sequence $\theta$ extending that prefix for which the graph has dimension $d$ on every interval of positive length. Some periodic two-sided sequence witnesses cancellation.

For each fixed profile there is a finite list of pairs $(R,L)$, with $R>1$ rational and $1/R<L<1$. Cancellation occurs exactly when $(b^n,\lambda^n)=(R,L)$ for a listed pair and a positive integer $n$. The list is computable when all breakpoint locations and slope jumps are algebraic. [Theorem B, p. 2](iuzhakov-takagi-real-bases.pdf#page=2)

**Example.** Take $b=2$ and $\lambda=1/\sqrt{2}$. The graph of the tent series has dimension $3/2$ for every phase sequence. For the profile $\psi(x)=\phi(x)-\lambda\phi(2x)$, the zero-phase series telescopes to $\phi(x)$ and its graph has dimension 1. Varying the phases of this same profile gives every graph dimension in $[1,3/2]$. [Construction of the spectrum, §8](iuzhakov-takagi-real-bases.pdf#page=33)

## The real-base question

The dyadic zero-phase case was known. Yu, Selmi, Liang and Li explicitly ask for the Hausdorff dimension of the unshifted tent series with ordinary real powers. In their notation $T_{a,b}$, choose $b>a>1$, $\lambda=1/a$ and zero phases. The graph dimension is $2-\log_b a$. For noninteger $b$, iterating the map $x\mapsto bx\bmod 1$ gives a different model. Theorem A addresses the ordinary-power question and allows a different prescribed phase at every scale. [Yu et al., Introduction](https://doi.org/10.1016/j.cam.2026.117799) · [Bárány, Hochman and Rapaport, Corollary 7.6](https://doi.org/10.1007/s00222-018-00849-y) · [Earlier work and comparison of the two models, pp. 2–3](iuzhakov-takagi-real-bases.pdf#page=2)

**How the proof works.** For the graph of the two-sided increment, the proof expresses the mass of a small square in terms of its horizontal scale and the length of the set of displacements for which the height returns to a narrow strip. At stationary magnifications the vertical slices retain the height dimension. In the absence of cancellation, the slopes satisfy a Fourier estimate. If the height dimension were below one and the horizontal marginal had positive dimension, this estimate would force a strict gain in projected entropy. The physical heights supply the opposing upper bound. A transfer argument carries the estimate to each fixed phase. The first Fourier harmonic of the tent survives at every base and every phase. This rules out the cancellation that opens up a whole interval of dimensions for other profiles. [Mass identity and transfer, §2](iuzhakov-takagi-real-bases.pdf#page=3) · [First harmonic and conclusion, §5](iuzhakov-takagi-real-bases.pdf#page=23)

**Where to read.** Sections 2–5 prove Theorem A and the full-dimension criterion. Sections 6–7 classify the exceptional parameters and construct a periodic witness. Section 8 realizes the phase spectrum in Theorem B. Appendix D proves the strict entropy gain and the estimates for sums of slopes. [Full-dimension criterion, p. 24](iuzhakov-takagi-real-bases.pdf#page=24) · [Exceptional parameters, p. 24](iuzhakov-takagi-real-bases.pdf#page=24) · [Phase spectrum, p. 33](iuzhakov-takagi-real-bases.pdf#page=33) · [Proof of the entropy gain, p. 44](iuzhakov-takagi-real-bases.pdf#page=44)

## Lean 4 formalization

**Lean verifies Theorem A and the dimension and classification statements of Theorem B.** For every real $b>1$, every $0<\lambda<1$, every prescribed $\theta$ and every interval of positive length, Lean proves that the graph has dimension $\max\lbrace 1, 2+\log_b\lambda\rbrace$. It also proves that on every bounded such interval the natural graph measure has the same exact dimension. The final statement [`theoremA`](formalization/Takagi/UnitSlowCase.lean) requires no additional unproved input beyond the stated assumptions on the parameters and interval. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. The Lean proof follows v1.1.0. The strict entropy gain of Appendix D (Lemmas D.1 and D.2) replaces the projection theorems of Wu and of Cohen, Shmerkin, Wang and Zakharov. For every nonconstant continuous 1-periodic profile with finitely many affine pieces per period, Lean also proves the bounds $1\le\dim\le D$, the sharp dimension and exact dimensional natural measure without cancelling phases, the periodic cancelling phase, the full spectrum $[1,D]$ with prescribed prefixes, and the finite list describing exceptions by simultaneous roots. The proof of computability for algebraic inputs is in the manuscript. Lean bounds the candidate set. The final statement [`theoremB`](formalization/Takagi/TheoremB.lean#L398) has the same three axioms.

| Scope | Machine-checked result |
| --- | --- |
| Theorem A | Complete, for all parameters. The proof splits into cases:<br>• $\lambda\le 1/b$;<br>• $b$ transcendental;<br>• $b$ algebraic with non-unit constant coefficient of its minimal relation;<br>• a conjugate root $c$ with $b\lambda\lvert c\rvert<1$;<br>• the remaining unit slow case.<br>The last case uses a four-dimensional lift of the graph along a contracting conjugate. The examples $3/2$ at $(e^4,e^{-2})$ and golden $5/4$ also have their own statements. [Final theorem](formalization/Takagi/UnitSlowCase.lean) · [Case analysis](formalization/Takagi/AlgebraicTheoremA.lean) · [Results by case](formalization/README.md) · [Unit slow case](formalization/README.md#the-unit-slow-case) |
| Theorem B | Spectrum and classification for every nonconstant polygonal profile, every $b>1$ and every $1/b<\lambda<1$. The final statement [`theoremB`](formalization/Takagi/TheoremB.lean#L398) combines:<br>• the bounds 1 ≤ dim ≤ *D* for every phase ([`one_le_polyGraph_dim`](formalization/Takagi/PolygonalProfile.lean#L134), [`polyGraph_dim_le`](formalization/Takagi/PolygonalProfile.lean#L143));<br>• without a cancelling phase, dimension *D* for every prescribed phase and exact dimension *D* of the natural graph measure on bounded inputs ([`polygonal_sharp`](formalization/Takagi/TheoremB.lean#L310));<br>• a periodic cancelling phase whenever a cancelling phase exists ([`periodic_cancelling`](formalization/Takagi/JumpPaths.lean#L684));<br>• the whole spectrum [1, *D*] with prescribed finite prefixes when a cancelling phase exists ([`phase_spectrum_of_exceptional`](formalization/Takagi/PhaseSpectrum.lean#L450));<br>• the finite list of pairs (*R*, *L*) with rational *R* > 1 and 1/*R* < *L* < 1 whose simultaneous positive integer roots describe all exceptions ([`exceptional_pairs`](formalization/Takagi/ExceptionalPairs.lean#L305), with the effective bounds in [`exceptional_pairs_effective`](formalization/Takagi/ExceptionalPairs.lean#L253)).<br>The full-dimension half normalizes the profile to $a\psi+c$ and splits on the base as in Theorem A: transcendental $b$, non-unit constant coefficient $\lvert P(0)\rvert\ge 2$, and a unit constant coefficient with a fast or a slow conjugate. [Final theorem](formalization/Takagi/TheoremB.lean) · [Results by part](formalization/README.md#theorem-b) |

Every push that changes the formalization rebuilds the project on GitHub. It also checks the axioms of every public theorem of the main build (Theorems A and B and the results they import) and replays its declarations in a fresh Lean kernel. [Reproduce the verification](formalization/README.md#reproduce-the-verification) · [Verification runs](https://github.com/ppadfoot/takagi-real-bases/actions/workflows/lean.yml) · [Companion preprint on Weierstrass cosine graphs](https://github.com/ppadfoot/weierstrass-real-bases)

## Companion papers

- [Hausdorff dimension of Weierstrass cosine graphs for real bases](https://ppadfoot.github.io/weierstrass-real-bases/) · [GitHub](https://github.com/ppadfoot/weierstrass-real-bases) · [DOI 10.5281/zenodo.24395193](https://doi.org/10.5281/zenodo.24395193)
- [Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases](https://ppadfoot.github.io/complex-weierstrass-real-bases/) · [GitHub](https://github.com/ppadfoot/complex-weierstrass-real-bases) · [DOI 10.5281/zenodo.25134079](https://doi.org/10.5281/zenodo.25134079)
- [Hausdorff dimensions of the complex Riemann curve and its graphs](https://ppadfoot.github.io/riemann-curve-dimension/) · [GitHub](https://github.com/ppadfoot/riemann-curve-dimension) · [DOI 10.5281/zenodo.25130248](https://doi.org/10.5281/zenodo.25130248)

## Acknowledgement of assistance

The author used GPT (OpenAI) and Claude (Anthropic) to test conjectures, derive and check formulas, draft arguments and develop the Lean formalization.

## How to cite this preprint

Cite the archived version of the paper using its Zenodo DOI.

Iuzhakov, Timofei (2026). *Hausdorff dimension of Takagi graphs for real bases* (preprint, version 1.1.0). Zenodo. [DOI 10.5281/zenodo.24990650](https://doi.org/10.5281/zenodo.24990650)

[Download BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [GitHub release v1.1.0](https://github.com/ppadfoot/takagi-real-bases/releases/tag/v1.1.0)

For LaTeX, paste this entry into your `.bib` file and use `\cite{iuzhakov2026takagi}` in the text.

```bibtex
@unpublished{iuzhakov2026takagi,
  author   = {Iuzhakov, Timofei},
  title    = {Hausdorff dimension of {Takagi} graphs for real bases},
  year     = {2026},
  month    = dec,
  date     = {2026-12-09},
  note     = {Zenodo preprint, version 1.1.0},
  doi      = {10.5281/zenodo.24990650},
  url      = {https://doi.org/10.5281/zenodo.24990650},
  keywords = {Takagi function, Hausdorff dimension, non-integer bases,
              prescribed phases, exact-dimensional measures, polygonal profiles}
}
```
