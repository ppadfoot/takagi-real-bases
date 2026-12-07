# Hausdorff dimension of Takagi graphs for real bases

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.0.0 · 6 December 2026

[Read the paper (PDF)](iuzhakov-takagi-real-bases.pdf) · [Abstract](https://ppadfoot.github.io/takagi-real-bases/) · [LaTeX](iuzhakov-takagi-real-bases.tex) · [Lean proofs](formalization/README.md) · [BibTeX](CITATION.bib)

## The graph dimension theorem

What is the Hausdorff dimension of a Takagi graph when the frequency ratio can be any real number? Write φ for the distance to the nearest integer. Choose a real base *b* > 1, an amplitude 0 < λ < 1 and a phase θₙ for each scale. The frequencies are the ordinary powers *bⁿ*.

![Takagi series, the sum of λⁿ times φ(bⁿx + θₙ) for n ≥ 0.](assets/takagi-series.svg)

**Theorem A of the preprint** gives the following formula on every interval *I* of positive length, for **every prescribed phase sequence**, including zero.

![The Hausdorff dimension of the graph is max{1, 2 + log(λ)/log(b)}.](assets/takagi-dimension.svg)

On a bounded interval, sample *x* uniformly and map it to the point above it on the graph. The local dimension of this measure exists and equals the displayed number at almost every sampled point. For example, at the golden ratio *b* = (1 + √5)/2 and λ = *b*<sup>−3/4</sup>, both dimensions are **5/4**.

### The real-base question

The dyadic zero-phase case was known. Yu, Selmi, Liang and Li explicitly ask for the Hausdorff dimension of the unshifted series with ordinary real powers. For noninteger *b*, iterating the map *x* ↦ *bx* mod 1 gives a different model. Theorem A addresses the ordinary-power question and allows a different prescribed phase at every scale. [Yu et al., Introduction](https://doi.org/10.1016/j.cam.2026.117799) · [Bárány, Hochman and Rapaport, Corollary 7.6](https://doi.org/10.1007/s00222-018-00849-y) · [Earlier work and comparison of the two models, pp. 2–3](iuzhakov-takagi-real-bases.pdf#page=2)

**How the proof works.** The mass of a small square around a graph point equals its horizontal scale times the length of the set of displacements for which the rescaled height returns to a narrow strip. Projections give the height estimate for stationary phase laws. A transfer argument carries the estimate to each fixed phase. For the tent, the first Fourier harmonic survives at every base and every phase, ruling out cancellation. [Mass identity and transfer, §2](iuzhakov-takagi-real-bases.pdf#page=3) · [First harmonic and conclusion, §5](iuzhakov-takagi-real-bases.pdf#page=22)

## What changes for other periodic profiles?

**Theorem B** fixes a nonconstant continuous periodic piecewise linear profile with finitely many pieces and 1/*b* < λ < 1. Put *D* = 2 + log(λ)/log(*b*). If no two-sided phase makes the entire rescaled height vanish, every prescribed phase gives dimension *D*. If such a cancellation exists, the attainable **graph** dimensions fill **[1, D]**. For each value, one phase sequence realizes it on all intervals of positive length and can start with any prescribed finite prefix.

Whenever cancellation occurs, some periodic phase witnesses it. For each fixed profile there is a finite list of pairs (*R*, *L*). A parameter pair (*b*, λ) is exceptional exactly when (*bⁿ*, λⁿ) = (*R*, *L*) for one listed pair and a positive integer *n*. For algebraic breakpoint locations and slope jumps the list is computable. [Statement of Theorem B, pp. 1–2](iuzhakov-takagi-real-bases.pdf#page=1)

**Where to read.** For Theorem A, follow §§2–5 to Corollary 5.13 on p. 22. For the spectrum in Theorem B, read the full-dimension criterion there and §8 on pp. 31–32. For deciding when cancellation occurs and finding a periodic witness, read §§6–7 on pp. 23–31. The three appendices start on p. 32. [Full-dimension criterion](iuzhakov-takagi-real-bases.pdf#page=22) · [Exceptional parameters](iuzhakov-takagi-real-bases.pdf#page=23) · [Attaining the spectrum](iuzhakov-takagi-real-bases.pdf#page=31)

## Lean 4 formalization

| Scope | Machine-checked result |
| --- | --- |
| Theorem A, every *b* with 0 < λ ≤ 1/*b* | Graph dimension and exact dimension of the natural measure both equal 1. [Threshold theorem](formalization/Takagi/PeriodicCritical.lean) |
| Theorem A, above the threshold, *b* transcendental or the golden ratio | Both conclusions for every prescribed phase, **given Meng Wu’s planar projection theorem and ordinary ergodic decomposition for a planar dyadic CP distribution**. This includes 3/2 at (*e*⁴, *e*⁻²) and the golden 5/4 example. [Transcendental bases](formalization/Takagi/PlanarStationaryHeight.lean) · [Golden ratio](formalization/Takagi/GoldenHeightOne.lean) |
| Theorem A, above the threshold, remaining algebraic bases | Every phase has a strict graph lower bound above 1 and the predicted upper bound. The matching general lower bound remains open in Lean. [Bounds and current proof status](formalization/README.md#what-remains) |
| Theorem B | Lean proves dimension 1 for the graph of a cancelling phase and verifies explicit telescoping examples. The full phase spectrum, periodic-witness theorem and parameter classification remain open in Lean. [Formalization guide](formalization/README.md#what-remains) |

[Reproduce the verification](formalization/README.md#reproduce-the-verification) · [Companion preprint on Weierstrass cosine graphs](https://github.com/ppadfoot/weierstrass-real-bases)

## How to cite this preprint

Timofei Iuzhakov (2026). *Hausdorff dimension of Takagi graphs for real bases*. Preprint v1.0.0. Use the BibTeX key `iuzhakov2026takagi`. [Versioned preprint](https://github.com/ppadfoot/takagi-real-bases/releases/tag/v1.0.0) · [BibTeX](CITATION.bib) · [Citation File Format](CITATION.cff)
