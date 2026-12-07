# Hausdorff dimension of Takagi graphs for real bases

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.0.0 · 6 December 2026

[Read the paper (PDF)](iuzhakov-takagi-real-bases.pdf) · [Abstract](https://ppadfoot.github.io/takagi-real-bases/) · [LaTeX](iuzhakov-takagi-real-bases.tex) · [Lean proofs](formalization/README.md) · [BibTeX](CITATION.bib)

How much can shifting the terms of a Takagi series change the Hausdorff dimension of its graph?

**Theorem A · The tent graph keeps its dimension under every choice of phases.** For every real base $b>1$ and amplitude $0<\lambda<1$, that dimension is $\max\lbrace 1,2+\log_b\lambda\rbrace$ on every interval of positive length. The natural graph measure on each bounded such interval is exact dimensional with that value.

**Theorem B · One cancellation gives a whole spectrum.** Fix $b>1$, $1/b<\lambda<1$ and a nonconstant continuous periodic piecewise linear profile with finitely many pieces. Write $D=2+\log_b\lambda$. Either every phase gives graph dimension $D$, or changing only the phases realizes **every graph dimension** in $[1,D]$. The second case occurs exactly when some two-sided phase makes the rescaled height increment vanish at every displacement.

## The graph dimension theorem

For a periodic profile $\psi$, the series with prescribed phases $\theta_n$ is

$$
T_{\psi,\theta}(x)=\sum_{n=0}^{\infty}\lambda^n\psi(b^n x+\theta_n).
$$

Theorem A takes $\psi$ to be the tent function $\phi$, the distance to the nearest integer. The frequencies are ordinary real powers $b^n$. The natural measure is obtained by sampling $x$ uniformly on the interval and mapping it to the point above it on the graph. For example, at the golden ratio $b=(1+\sqrt{5})/2$ with $\lambda=b^{-3/4}$, the graph and its natural measure both have dimension $5/4$.

## What changes for other periodic profiles?

Take $b=2$ and $\lambda=1/\sqrt{2}$. For the tent, Theorem A gives dimension $3/2$ for every phase sequence. Now take the profile $\psi(x)=\phi(x)-\lambda\phi(2x)$ at those same parameters. At zero phase the series telescopes to $\phi(x)$, whose graph has dimension $1$. Keeping this profile and both parameters fixed, one can prescribe phases to obtain any graph dimension in $[1,3/2]$, including $5/4$. Each chosen dimension holds on all intervals of positive length, even if a finite prefix of the phase sequence is prescribed in advance. [Construction of the spectrum, §8](iuzhakov-takagi-real-bases.pdf#page=31)

Whenever cancellation occurs, some periodic phase witnesses it. For each fixed profile there is a finite list of pairs $(R,L)$. A parameter pair $(b,\lambda)$ is exceptional exactly when $(b^n,\lambda^n)=(R,L)$ for one listed pair and a positive integer $n$. For algebraic breakpoint locations and slope jumps the list is computable. [Theorem B, pp. 1–2](iuzhakov-takagi-real-bases.pdf#page=1)

## The real-base question

The dyadic zero-phase case was known. Yu, Selmi, Liang and Li explicitly ask for the Hausdorff dimension of the unshifted series with ordinary real powers. For noninteger $b$, iterating the map $x\mapsto bx\bmod 1$ gives a different model. Theorem A addresses the ordinary-power question and allows a different prescribed phase at every scale. [Yu et al., Introduction](https://doi.org/10.1016/j.cam.2026.117799) · [Bárány, Hochman and Rapaport, Corollary 7.6](https://doi.org/10.1007/s00222-018-00849-y) · [Earlier work and comparison of the two models, pp. 2–3](iuzhakov-takagi-real-bases.pdf#page=2)

**How the proof works.** The mass of a small square around a graph point equals its horizontal scale times the length of the set of displacements for which the rescaled height returns to a narrow strip. Projections give the height estimate for stationary phase laws. A transfer argument carries the estimate to each fixed phase. The first Fourier harmonic of the tent survives at every base and every phase. This rules out the cancellation that opens up a whole interval of dimensions for other profiles. [Mass identity and transfer, §2](iuzhakov-takagi-real-bases.pdf#page=3) · [First harmonic and conclusion, §5](iuzhakov-takagi-real-bases.pdf#page=22)

**Where to read.** For Theorem A, follow §§2–5 to Corollary 5.13 on p. 22. For the spectrum in Theorem B, read the full-dimension criterion there and §8 on pp. 31–32. For deciding when cancellation occurs and finding a periodic witness, read §§6–7 on pp. 23–31. The three appendices start on p. 32. [Full-dimension criterion](iuzhakov-takagi-real-bases.pdf#page=22) · [Exceptional parameters](iuzhakov-takagi-real-bases.pdf#page=23) · [Attaining the spectrum](iuzhakov-takagi-real-bases.pdf#page=31)

## Lean 4 formalization

| Scope | Machine-checked result |
| --- | --- |
| Theorem A, every $b$ with $0<\lambda\le 1/b$ | Graph dimension and exact dimension of the natural measure both equal 1. [Threshold theorem](formalization/Takagi/PeriodicCritical.lean) |
| Theorem A, above the threshold, $b$ transcendental or the golden ratio | Both conclusions for every prescribed phase, **given Meng Wu’s planar projection theorem and ordinary ergodic decomposition for a planar dyadic CP distribution**. This includes $3/2$ at $(e^4,e^{-2})$ and the golden $5/4$ example. [Transcendental bases](formalization/Takagi/PlanarStationaryHeight.lean) · [Golden ratio](formalization/Takagi/GoldenHeightOne.lean) |
| Theorem A, above the threshold, remaining algebraic bases | Every phase has a strict graph lower bound above 1 and the predicted upper bound. The matching general lower bound remains open in Lean. [Bounds and current proof status](formalization/README.md#what-remains) |
| Theorem B | Lean proves dimension 1 for the graph of a cancelling phase and verifies explicit telescoping examples. The full phase spectrum, periodic-witness theorem and parameter classification remain open in Lean. [Formalization guide](formalization/README.md#what-remains) |

[Reproduce the verification](formalization/README.md#reproduce-the-verification) · [Companion preprint on Weierstrass cosine graphs](https://github.com/ppadfoot/weierstrass-real-bases)

## How to cite this preprint

Iuzhakov, Timofei (2026). *Hausdorff dimension of Takagi graphs for real bases* (preprint, version 1.0.0). GitHub.

[Download BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [GitHub release v1.0.0](https://github.com/ppadfoot/takagi-real-bases/releases/tag/v1.0.0)

For LaTeX, paste this entry into your `.bib` file and use `\cite{iuzhakov2026takagi}` in the text.

```bibtex
@unpublished{iuzhakov2026takagi,
  author   = {Iuzhakov, Timofei},
  title    = {Hausdorff dimension of {Takagi} graphs for real bases},
  year     = {2026},
  month    = dec,
  date     = {2026-12-06},
  note     = {Preprint, version 1.0.0},
  url      = {https://github.com/ppadfoot/takagi-real-bases/releases/tag/v1.0.0},
  keywords = {Takagi function, Hausdorff dimension, non-integer bases,
              prescribed phases, exact-dimensional measures, polygonal profiles}
}
```
