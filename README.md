# Hausdorff dimension of Takagi graphs for real bases

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint version **1.0.0** · 6 December 2026

[Article and abstract](https://ppadfoot.github.io/takagi-real-bases/) · [Read the paper (PDF)](iuzhakov-takagi-real-bases.pdf) · [LaTeX source](iuzhakov-takagi-real-bases.tex) · [Lean 4 proofs](formalization/README.md) · [How to cite](#how-to-cite-this-preprint)

What is the Hausdorff dimension of a Takagi graph when the frequency ratio can be any real number? **Theorem A gives the exact dimension on every interval of positive length, for every real base and every prescribed sequence of phases.** The classical Takagi function corresponds to base 2, amplitude ½ and zero phases. The same formula covers noninteger bases such as the golden ratio.

## The graph dimension theorem

Let φ be the tent function: φ(*t*) is the distance from *t* to the nearest integer. Choose a real base *b* > 1, an amplitude 0 < λ < 1 and a phase θ<sub>n</sub> for each term. The Takagi series is

![Tθ(x) equals the sum from n = 0 to infinity of λⁿ φ(bⁿx + θₙ).](assets/takagi-series.svg)

Write *G*<sub>I</sub> for the graph on an interval *I* of positive length. Theorem A gives

![The Hausdorff dimension of the graph is max{1, 2 + log(λ)/log(b)}.](assets/takagi-dimension.svg)

At and below the threshold λ = 1/*b*, the dimension is **1**. Above it, the dimension is **2 + log(λ)/log(*b*)**. On a bounded interval, sample *x* uniformly and plot the point (*x*, *T*<sub>θ</sub>(*x*)). The resulting measure is exact dimensional: its local dimension exists and equals the graph dimension at almost every sampled point. [Theorem A and its examples, PDF](iuzhakov-takagi-real-bases.pdf#page=1)

| Base | Amplitude | Graph dimension |
| --- | --- | --- |
| 2 | ½ | 1 |
| Golden ratio (1 + √5)/2 | *b*<sup>−3/4</sup> | 5/4 |
| *e*<sup>4</sup> | *e*<sup>−2</sup> | 3/2 |

## The real-base question

The dyadic Takagi–Landsberg graph was already understood above the threshold. For general real bases, Mauldin and Williams obtained a lower bound approaching the predicted dimension as the base grows. Yu, Selmi, Liang and Li explicitly ask for the Hausdorff dimension of the unshifted series built from ordinary powers of a real base. Theorem A of this preprint gives the matching lower bound even for a phase chosen separately at each scale. [Bárány, Hochman and Rapaport, Corollary 7.6](https://doi.org/10.1007/s00222-018-00849-y) · [Mauldin and Williams, Theorem 8](https://doi.org/10.1090/S0002-9947-1986-0860394-7) · [Yu et al., Introduction](https://doi.org/10.1016/j.cam.2026.117799)

The lower bound rests on a geometric observation. To find the mass of a small square around a graph point, rescale it and measure how long the height stays near its starting value. For the tent, the contributions from other scales cannot cancel the first Fourier harmonic. At the golden ratio the reason is particularly simple: no positive integer power of the golden ratio is an integer, so just one scale contributes. The paper uses projection estimates for these rescaled heights and transfers them to each prescribed phase, including zero.

## What changes for other periodic profiles?

Replace the tent by a fixed nonconstant continuous periodic function made of finitely many line segments. Fix *b* and λ above the threshold, and write *D* = 2 + log(λ)/log(*b*). **Theorem B gives two possibilities.** Either every phase sequence gives graph dimension *D*, or varying the phases gives **every dimension from 1 to *D***.

The second case occurs precisely when some phase sequence makes the rescaled two-sided height identically zero. One can then choose a periodic sequence witnessing this cancellation. For example, at *b* = 3/2 take the profile ψ(*t*) = φ(2*t*) − λφ(3*t*). At zero phase successive terms telescope to φ(2*x*), whose graph has dimension 1. Theorem B says that for this same profile, base and amplitude, other phases attain every intermediate dimension. For a fixed profile the paper describes all exceptional parameter pairs by a finite list and its simultaneous roots. [Theorem B, PDF](iuzhakov-takagi-real-bases.pdf#page=2)

## Lean 4 formalization

Lean verifies **both conclusions of Theorem A for 0 < λ ≤ 1/*b***, including equality at the threshold. Above the threshold, Lean now proves **a strict Hausdorff dimension lower bound for every phase**. For each fixed pair (*b*, λ) there is a number *d* > 1 such that every prescribed phase gives graph dimension at least *d* on every interval of positive length. In the two worked cases the machine-checked bounds are **1 < dim<sub>H</sub> ≤ 5/4** at the golden ratio and **1 < dim<sub>H</sub> ≤ 3/2** at *e*<sup>4</sup>.

The proof uses the actual first harmonic to find oscillation of order *r*<sup>α</sup> in every window, with α = −log(λ)/log(*b*). This forces a fixed fraction of subintervals to miss a narrow vertical strip at successive scales. Counting the surviving intervals gives the graph measure a ball-mass bound of *r*<sup>*d*</sup>. The finite square estimate now counts the surviving intervals even when different branches gain at different scales. Lean also verifies the arithmetic split for every real base and the action of the contracting conjugate on the physical phase group. For a real contracting conjugate, every horizontal window contains three intervals with separated slope heights. For any affine line, the direction graph over one whole interval escapes a strip of fixed positive width. Iterating these choices gives a compact Cantor set of continuity points and a probability with quantitative escape at every sufficiently small scale. When the scales agree, that same probability on the joint graph escapes every thin Euclidean line strip. For complex conjugates, Lean verifies four child discs that escape planes in three real dimensions, and the exact rotation and scaling of the joint graph. The exact supercritical formula still requires the stationary projection estimate and its application at arbitrarily small scales. For every prescribed phase, Lean proves that the weak limits of its empirical laws on the scale windows are stationary. At zero phase the laws themselves converge to Haar probability on the physical orbit closure at every real base. This gives visit frequencies for open tests, including the return-length tests used in transfer. For arbitrary phases in a closed invariant family, Lean proves compactness and existence of stationary laws. Physical Haar is ergodic, and every decomposition into shift-invariant probabilities preserves physical translation invariance almost surely. If each such law satisfies the local height estimate, one finite set of positive block lengths works across the family. Lean then counts the actual surviving intervals and bounds the mass of each square on increasing Borel sets that exhaust almost every input. For Theorem B it verifies the dimension-one implication of cancellation and the telescoping formula for bounded Lipschitz primitives of any lag. Lean also proves the finite realization theorem. At a base with a rational power, every prescribed finite set of supercritical amplitudes is exactly the zero-phase cancellation set of an explicit nonconstant periodic polygonal profile. The classification of all phases remains open in Lean.

[Lean theorem map and reproduction instructions](formalization/README.md) · [Verification runs](https://github.com/ppadfoot/takagi-real-bases/actions/workflows/lean.yml) · [Companion preprint on Weierstrass cosine graphs](https://github.com/ppadfoot/weierstrass-real-bases)

## How to cite this preprint

Iuzhakov, Timofei (2026). *Hausdorff dimension of Takagi graphs for real bases*. Preprint, version 1.0.0, 6 December 2026. [GitHub release v1.0.0](https://github.com/ppadfoot/takagi-real-bases/releases/tag/v1.0.0)

[Download BibTeX](https://raw.githubusercontent.com/ppadfoot/takagi-real-bases/main/CITATION.bib) · [Citation File Format](CITATION.cff)

For LaTeX, add the following entry to your bibliography and cite it with `\cite{iuzhakov2026takagi}`.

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
