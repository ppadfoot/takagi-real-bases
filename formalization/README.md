# Lean proofs for *Hausdorff dimension of Takagi graphs for real bases*

The [preprint](../iuzhakov-takagi-real-bases.pdf) states two general theorems. This directory verifies Theorem A in full, with no hypothesis and no external theorem, together with selected results used in Theorem B. The table lists the final statement and the earlier cases, which remain separate theorems. In the table, “both conclusions” means the graph dimension on each interval of positive length and exact dimensionality of the natural graph measure on each bounded such interval. Every phase sequence is prescribed in advance.

| Parameters of the tent series | Lean conclusion | Declaration |
| --- | --- | --- |
| Every real *b* > 1, 0 < λ ≤ 1/*b* | Both dimensions equal 1, including at the threshold. | [`periodic_profile_dimension_one`](Takagi/PeriodicCritical.lean#L62) |
| Every transcendental *b* > 1, 1/*b* < λ < 1 | Both conclusions with dimension *D* = 2 + log(λ)/log(*b*). At (*e*⁴, *e*⁻²), *D* = 3/2. No external theorem. | [`transcendental_graph`](Takagi/SlicePieceHeight.lean) · [`exp_four_graph`](Takagi/SlicePieceHeight.lean) |
| Algebraic *b* > 1 whose primitive minimal relation *P* has \|*P*(0)\| ≥ 2, in particular every rational and every integer base | Both conclusions with dimension *D*. No external theorem. | [`nonunit_graph`](Takagi/NonunitHeightOne.lean) · [`rational_graph`](Takagi/NonunitHeightOne.lean) · [`integer_graph`](Takagi/NonunitHeightOne.lean) |
| Algebraic *b* > 1 with a root *c* of *P* such that *b*λ\|*c*\| < 1 (real or nonreal *c*); golden ratio for all 1/ϕ < λ < 1 | Both conclusions with dimension *D*. At λ = ϕ<sup>−3/4</sup>, *D* = 5/4. No external theorem. | [`fastRoot_ergodic_height_one`](Takagi/AlgebraicTheoremA.lean) · [`golden_graph`](Takagi/RealConjugateHeightOne.lean) · [`golden_five_fourths_graph`](Takagi/RealConjugateHeightOne.lean) |
| Every real *b* > 1, every 0 < λ < 1 | **Theorem A**: both conclusions with dimension max{1, *D*}. No hypothesis and no external theorem. | [`theoremA`](Takagi/UnitSlowCase.lean) |
| Every real *b* > 1, 1/*b* < λ < 1 | For each pair (*b*, λ), some *d* > 1 bounds the graph dimension from below for all phases. The upper bound is *D*. | [`tent_graph_dim_strict_lower`](Takagi/StripMass.lean#L257) · [`graph_dim_supercritical_upper`](Takagi/Bounds.lean#L68) |

Version 1.1.0 of the preprint replaces the projection theorems of Wu and of Cohen–Shmerkin–Wang–Zakharov by two elementary lemmas of Appendix D. Both are formalized: the strict gain over vertical slices for directions with Fourier moments ([`slice_projection_gain`](Takagi/SliceProjection.lean), Lemma D.1) and the moment bound for laws of spread digit trees ([`SpreadTree.moment_bound`](Takagi/SlopeMoments.lean), Lemma D.2). The planar conclusion is [`height_one_of_slice_projection`](Takagi/SliceHeightOne.lean); its abstract form for families of differentiable physical perturbations is [`height_one_of_supported_perturbations`](Takagi/SupportedPerturbation.lean).

At an algebraic base with \|*P*(0)\| ≥ 2, the physical phases vanishing at nonnegative times are built backwards from *P*: each relation leaves \|*P*(0)\| equally spaced choices for the newest past coordinate, and both tent slopes occur among them. Fixing the slope +1 off a sparse progression and a fair sign on it gives a separated signed digit series, whose law has Fourier moments and lies in the essential support of the past slopes ([NonunitDirections.lean](Takagi/NonunitDirections.lean)). This replaces the largest-atom, point-mass and resampling arguments of §5 for the tent.

The earlier statements with Wu's theorem [`MengWuPlanarProjection`](Takagi/PlanarProjection.lean#L40) as a hypothesis remain in [WuOnly.lean](Takagi/WuOnly.lean). Ordinary ergodic decomposition for the planar CP distribution is proved as [`planarCPErgodicDecomposition`](Takagi/CPErgodicDecomposition.lean).

## The unit slow case

**Theorem A is complete.** The last pairs have \|*P*(0)\| = 1 and every root *c* of the minimal relation slow at the amplitude, *b*λ\|*c*\| ≥ 1. A unit constant coefficient always gives a root with 0 < \|*c*\| < 1 ([`contracting_root_of_unit`](Takagi/UnitSlowCase.lean)). The proof lifts the observation to (*X*, Re *D*, Im *D*, *Y*) in dimension four, with the conjugate coordinate *D* among the horizontal coordinates:

* the marked CP limit of the lifted windows has mean entropy at least one bit ([`lifted_cp_entropy_ge_one_bit`](Takagi/LiftedMean.lean));
* on a prefix of depth *N*, *D* splits into a part fixed by the past pieces plus (λ*c*)<sup>*N*</sup> times *D* at the terminal time ([`liftedD_split`](Takagi/LiftedColumns.lean)), so the column-conditioned row deficits vanish ([`lifted_cp_column`](Takagi/LiftedColumns.lean); columns in any dimension in [HColumnWindows.lean](Takagi/HColumnWindows.lean));
* piece labels by crossing codes give the event bounds at every parameter *w* of the unit disc ([`lifted_event_bound`](Takagi/LiftedEvent.lean));
* the directions (*A*, Re *w*, −Im *w*) have a law with vector Fourier moments carried by the parameter image, by Lemma D.2 with variable scales ([`full_direction_law`](Takagi/DirectionAtMarks.lean), [ScaleTree.lean](Takagi/ScaleTree.lean));
* the CP endgame in dimension *a* + 1 gives height one ([`h_height_one_at_supported_mark`](Takagi/HProjection.lean), [`height_one_of_contracting_conjugate`](Takagi/UnitSlowCase.lean)).

The cubic root *b* > 9 of *b*³ − 9*b*² − 1 at λ = *b*<sup>−1/2</sup>, where the contraction ratios are equal (*b*λ\|*c*\| = 1), is a special case of `theoremA`. The earlier files on this example remain: [Directions](Takagi/ComplexDirectionMeasure.lean#L53) · [Projection on a piece](Takagi/ComplexHeightPieces.lean#L262) · [Cubic graph bounds](Takagi/CubicEqualScale.lean#L113)

## What remains

**Theorem B.** If a two-sided phase gives identically zero height, Lean proves graph dimension 1 for its one-sided series. There are explicit telescoping examples and constructions with prescribed finite sets of cancelling amplitudes at zero phase. The general spectrum over all phases, existence of a periodic witness and classification of all exceptional parameters remain to be formalized. [Cancellation](Takagi/Cancellation.lean#L97) · [Finite realization](Takagi/ZeroAmplitude.lean#L189)

## Reproduce the verification

From the repository root, with Elan installed, run

```sh
cd formalization
lake exe cache get
./verify.sh
```

[Lean 4.19.0](lean-toolchain) and [mathlib](lake-manifest.json) are pinned. The script builds the project, checks public theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`, and replays mathematical declarations, including private lemmas, in a fresh kernel environment. At this revision the audit covers 1758 public theorems and the replay 3627 declarations from 258 modules. An external theorem passed as a hypothesis remains a hypothesis after replay; `theoremA` takes none. Every push that changes this directory reruns the script on GitHub. [Verification script](verify.sh) · [Axiom audit](Audit.lean) · [Kernel replay](Replay.lean) · [Verification runs](https://github.com/ppadfoot/takagi-real-bases/actions/workflows/lean.yml)

## Proofs by topic

<a id="golden-ratio-checklist"></a>
<a id="stationary-input-and-branch-words"></a>
<a id="how-to-read-the-remaining-steps"></a>
<a id="entropy-of-a-fixed-prefix-at-two-observation-depths"></a>

[Golden-ratio proof, step by step](PROOF-GUIDE.md#golden-ratio-checklist) · [Stationary input and branch words](PROOF-GUIDE.md#stationary-input-and-branch-words) · [Projection and entropy dependencies](PROOF-GUIDE.md#proof-dependencies) · [Fixed-prefix entropy](PROOF-GUIDE.md#entropy-of-a-fixed-prefix-at-two-observation-depths) · [All proof topics](PROOF-GUIDE.md)
