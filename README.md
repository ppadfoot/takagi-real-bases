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

**The golden-ratio test gives 5/4 for every prescribed phase sequence in Lean.** At *b* = ϕ and λ = ϕ<sup>−3/4</sup>, the graph on every interval of positive length has Hausdorff dimension **5/4**. On bounded intervals its natural measure is exact dimensional with the same dimension. For every 1/ϕ < λ < 1 and every sequence of real phases, the corresponding dimension is **2 + log(λ)/log(ϕ)**. The Lean theorems take Meng Wu’s planar projection theorem and ordinary ergodic decomposition of a dyadic CP distribution as explicit inputs. [Golden dimension theorem](formalization/Takagi/GoldenHeightOne.lean) · [Proof checklist](formalization/README.md#golden-ratio-checklist)

**Sharp dimension for every transcendental real base, conditional on two published ingredients.** For every transcendental *b* > 1 and every 1/*b* < λ < 1, the two-sided scalar height has exact dimension **1** for Haar-almost every phase. The original one-sided graph has Hausdorff dimension **2 + log(λ)/log(*b*)** for every prescribed phase sequence. On bounded intervals of positive length the natural graph measure has that same exact dimension. This gives **3/2** at (*e*⁴, *e*⁻²), including at zero phase. The formal theorem takes Meng Wu’s planar projection theorem and ordinary ergodic decomposition of one dyadic CP distribution as explicit inputs. [Stationary height and transcendental graph theorem](formalization/Takagi/PlanarStationaryHeight.lean) · [Exponential specialization](formalization/Takagi/ErgodicMarkLift.lean) · [Wu, Theorem 1.5 and Proposition 4.4](https://arxiv.org/abs/2503.21923)

Lean verifies **both conclusions of Theorem A for 0 < λ ≤ 1/*b***, including equality at the threshold. The same proof now gives graph dimension 1 for every periodic Lipschitz profile on every nondegenerate interval and local dimension 1 for its natural measure on bounded intervals. [General profile theorem](formalization/Takagi/PeriodicCritical.lean)

Above the threshold, Lean now proves **a strict Hausdorff dimension lower bound for every phase**. For each fixed pair (*b*, λ) there is a number *d* > 1 such that every prescribed phase gives graph dimension at least *d* on every interval of positive length. Without the two external inputs, the machine-checked bounds are **1 < dim<sub>H</sub> ≤ 5/4** at the golden ratio and **4/3 ≤ dim<sub>H</sub> ≤ 3/2** at *e*<sup>4</sup>.

**The transfer to a prescribed phase is verified.** Write α = −log(λ)/log(*b*). If all shift-ergodic, jointly stationary height laws in the chosen closed phase family have lower local dimension at least *t*, the graph measure at each prescribed phase has lower local dimension at least 1 + (1 − α)*t* almost everywhere. At *t* = 1 this gives both sharp conclusions of Theorem A for the original one-sided series. At **zero phase**, Lean proves that a height estimate for the single Haar law on the physical orbit closure suffices. At the golden ratio the event-conditioned projection bound passes to the same marked CP limit as the lower bound. On a mark of entropy at least one bit and vanishing deficit, Wu’s theorem applies to a nonatomic measure on the supported directions and forces the height dimension to equal one for each shift-ergodic stationary phase law. [Marked projection estimate](formalization/Takagi/GoldenMarkedProjection.lean) · [Dimension at one mark](formalization/Takagi/SupportedHeightOne.lean). For transcendental bases the planar theorem above supplies it from the two stated inputs. [Ergodic reduction](formalization/Takagi/ErgodicHeightTransfer.lean) · [Transfer theorem](formalization/Takagi/SharpTransfer.lean) · [Zero-phase theorem and the two examples](formalization/Takagi/SharpZeroPhase.lean)

**The stationary height has a positive dimension bound.** For each supercritical pair there is a number *t* > 0 such that, for every phase and every height *v*, the length of the part of [−1, 2] where the two-sided height lies within *r* of *v* is at most *r*<sup>*t*</sup> at every sufficiently small radius. The cutoff is uniform in the phase and the height. The proof finds a whole subinterval missing the strip at each eligible scale. [Uniform strip bound](formalization/Takagi/HeightPower.lean)

**The stationary height measure is exact dimensional.** Fix any supercritical pair and a shift-ergodic stationary phase law. There is a common *t* in (0,1] such that, for almost every phase, the two-sided Takagi height sends uniform input on [0,1] to a measure of exact dimension *t*. The same exponent gives the lower height bound on [−1,2] used in the graph transfer. Lean derives the prior branch entropy log(*b*) and the posterior branch entropy log(*b*) + *t* log(λ) > 0 directly from the phase law. The planar theorem identifies *t* with 1 whenever the physical perturbations give locally affine height differences with nonatomic slopes. [Exact height dimension](formalization/Takagi/PhaseHeightDimension.lean) · [Entropy theorem](formalization/Takagi/TrajectoryEntropy.lean)

**The stationary graph formula (L) is verified.** For almost every phase of each shift-ergodic stationary law, both the one-sided graph measure and the two-sided height graph measure have exact dimension **1 + (1 − α)*t***, simultaneously on all bounded intervals of positive length. Here *t* is the exact height dimension for that same law. In the proof the phase moves with the observation scale. Ergodic returns to a set of uniform convergence give scales with successive index ratio tending to one. The monotonicity of square masses then gives the limit at every scale. [Stationary graph theorem](formalization/Takagi/StationaryGraphDimension.lean) · [Return times](formalization/Takagi/RecurrentScales.lean)

**Every transcendental base has an explicit graph lower bound.** With α = −log(λ)/log(*b*), Lean proves that every prescribed phase gives Hausdorff dimension at least **2/(1 + α)**. A half-period change in a single past coordinate preserves the physical Haar law. The two heights differ by a nonzero multiple of the input on an interval, so their values together recover the graph point. Differentiation against the independent product of the two scalar height laws gives the inequality 1 + (1 − α)*t* ≤ 2*t*. At (*e*<sup>4</sup>, *e*<sup>−2</sup>) this gives height dimension at least 2/3 and graph dimension at least 4/3. [Transcendental-base bound and numerical example](formalization/Takagi/TranscendentalLower.lean) · [Reconstruction from two heights](formalization/Takagi/PairedHeights.lean)

At **base *e*⁴**, the proof can flip every past coordinate independently. At a general transcendental base it flips every *L*th coordinate, choosing *L* so that (1/(*b*λ))<sup>*L*</sup> < 1/2. For almost every sampled centre one neighbourhood works for every flip. The resulting affine slopes have a nonatomic law. [Slope distributions](formalization/Takagi/PastResampling.lean) · [Identities at the actual marks](formalization/Takagi/MarkedFlip.lean)

Lean verifies the conditional dyadic CP-distribution lemma used in the projection proof. For a single random shift of the grid, one subsequence works for all bounded measurable tests of the original mark. At almost every mark the limit gives the correct conditional law of the observed point and is invariant under dyadic magnification. Its typical measure gives zero mass to every dyadic face. [Conditional dyadic CP-distributions](formalization/Takagi/ConditionalCP.lean)

For any ergodic dyadic CP law with null boundaries, Lean proves that almost every sampled measure is exact dimensional for ordinary metric balls. Its dimension equals its expected one-step entropy in bits. The mean entropy at depth *n* is exactly *n* times the mean one-step entropy for every CP law. [Entropy identity](formalization/Takagi/CPInformation.lean) · [Exact dimension](formalization/Takagi/CPDimension.lean)

**The horizontal input gives a planar window with mean entropy growth at least one bit per refinement.** Fix a shift-ergodic stationary phase law and reveal the same prefix at both depths. For a window from *K* to *K* + *K*², the lower limit of the mean joint entropy gain divided by *K*² log 2 is at least 1, for every translated square grid. The fine grid resolves a normalized interval of ordinary length. On the coarse grid the entire prefix meets a bounded number of horizontal cells. For the article’s windows of fixed aspect in depth, from *K* to ⌊*vK*⌋, Lean also proves that the vertical contribution has limiting rate *t*. One subsequence of these windows, using an independent uniform grid shift, yields a conditional distribution invariant under dyadic magnification. Its mean one-step entropy is at least **one bit**, averaged over the initial state, graph point and grid shift. The same limiting law now satisfies the component lower bound described below. [Mean entropy of the limiting distribution](formalization/Takagi/PlanarCP.lean) [Planar window theorem](formalization/Takagi/LongPlanarWindow.lean) · [Prefix law and finite-window bound](formalization/Takagi/PrefixEntropyWindow.lean) · [Vertical entropy limit](formalization/Takagi/HeightGridEntropy.lean)

**The lower bound holds for individual planar components.** For the same marked limit with mean entropy at least one bit, the expected positive deficit of the realized block information relative to the stationary height dimension *t* tends to zero. Consequently, in any ergodic CP decomposition of its pair marginal, almost every component has dimension at least *t*. The proof retains the sampled point when removing the auxiliary vertical prefix. [Marked Takagi limit](formalization/Takagi/PlanarCPLower.lean) · [Component lower bound](formalization/Takagi/ComponentBounds.lean)

**For a fixed projection, Lean bounds the projected information in the actual finite windows.** One normalized input square meets at most five candidate coarse output cells. This gives an upper bound by the difference of two output entropies plus five nats, independently of the prefix. The differences telescope over the window. Continuous tests between two adjacent radii carry the fixed-direction bound to the marked limit, including projections with atoms. For the **vertical projection of the same Takagi measures**, Lean proves the limiting mean normalized information is at most *t*. [Vertical projection theorem](formalization/Takagi/VerticalProjection.lean)

**Upper bound for a countable affine-piece model.** If the scalar output conditional on the source state and the piece has exact dimension *t*, Lean proves the upper bound for the unrestricted marked limit. The slope can depend on the state and the piece. At relative depth *m* the mean clipped projected information is at most (*m* + 1)*t* log 2 + 5 nats. The proof sums the cost of forgetting the label under the actual distribution of the pieces. [Upper bound on the original limit](formalization/Takagi/PieceWindowLimit.lean) · [Countable pieces](formalization/Takagi/CountablePieces.lean)

**Why the height dimension equals one.** Let *g* be the dimension of an ergodic component. The component lower bound gives *g* ≥ *t* almost everywhere. The projected information estimate on those same measures and Wu’s theorem give a mean of min(1, *g*) at most *t*. Thus min(1, *g*) = *t* almost everywhere. If *t* < 1, this forces *g* = *t* almost everywhere, contradicting mean dimension at least one. Lean also concludes that for almost every component, almost every selected direction and almost every measure in that component, the projection has exact dimension *t*. [Joint component and projection theorem](formalization/Takagi/MarkedWu.lean) · [Componentwise equality](formalization/Takagi/MixedProjections.lean)

Two rational evaluations recover each local affine slope and intercept. Conditioning on the resulting countable piece preserves exact scalar dimension by absolute continuity. The original mark survives ordinary ergodic decomposition by a coupling through the common sampled pair and orbit averaging. These steps construct the scalar laws and ensure that both dimension estimates concern exactly the same measures. [Scalar laws from the perturbation](formalization/Takagi/ExponentialPieceModel.lean) · [Ergodic decomposition with the original mark](formalization/Takagi/ErgodicMarkLift.lean)

For a fixed prefix, the one-step cell informations telescope exactly to the difference of the two original cell informations. Taking expectations gives the sum of the mean one-step entropies. On each measurable event in the marks, the one-step entropy test passes to the conditional CP limit along the same subsequence. With a uniformly sampled depth, the limiting mean equals the subsequential limit of the normalized expected endpoint information gain. [Finite-window identity](formalization/Takagi/WindowInformation.lean) · [Entropy at the marked limit](formalization/Takagi/CPWindowEntropy.lean)

For the stationary height argument, Lean proves that the tent's first Fourier harmonic survives at every base. For real contracting conjugates, it constructs a compact Cantor set of slope directions and a probability with quantitative strip escape. At equal scales the joint horizontal position and slope use the same probability. For complex conjugates Lean constructs the limiting probability in every open parameter disc. When the scales agree, a fixed fraction of the probability in each small Euclidean ball centered on its support escapes every thin affine slab in three dimensions. At the cubic root above 9 of *b*³ − 9*b*² − 1, Lean verifies the equal scales and constructs these directions for the actual conjugate. The matching 3/2 lower bound for the graph remains open in Lean. [Direction measure](formalization/Takagi/ComplexDirectionMeasure.lean) · [Physical coefficients](formalization/Takagi/ComplexPhysicalDirections.lean) · [Cubic test](formalization/Takagi/CubicEqualScale.lean)

Lean constructs the stationary trajectory from a physical phase law and independent uniform inputs. It proves ergodicity for an ergodic phase law and computes the joint law of a finite label word and the terminal input while retaining the whole future cut sequence. Given the entire labelled past, the terminal input has normalized Lebesgue law on the intersection of its past intervals. This intersection contains a neighbourhood of the sampled point almost surely. Lean constructs the parent and labelled kernels and verifies their affine recursion on consecutive intervals. [Stationary trajectory and interval laws](formalization/README.md#stationary-input-and-branch-words)

For Theorem B, Lean verifies the dimension-one implication of cancellation, telescoping for bounded Lipschitz primitives of any lag, and finite realization. At a base with a rational power, every prescribed finite set of supercritical amplitudes is exactly the zero-phase cancellation set of an explicit nonconstant periodic polygonal profile. The classification of all phases and the full interval of attainable dimensions remain open in Lean.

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
