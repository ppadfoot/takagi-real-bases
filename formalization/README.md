# Lean proofs for *Hausdorff dimension of Takagi graphs for real bases*

The [preprint](../iuzhakov-takagi-real-bases.pdf) states two general theorems. This directory verifies the dimension formulas and phase classification without additional assumptions. The final declarations cover Theorem A for the tent ([`theoremA`](Takagi/UnitSlowCase.lean)) and Theorem B for every nonconstant polygonal profile ([`theoremB`](Takagi/TheoremB.lean#L398)). The table lists the final statement and the earlier cases, which remain separate theorems. In the table, “both conclusions” means the graph dimension on each interval of positive length and exact dimensionality of the natural graph measure on each bounded such interval. Every phase sequence is prescribed in advance.

| Parameters of the tent series | Lean conclusion | Declaration |
| --- | --- | --- |
| Every real *b* > 1, 0 < λ ≤ 1/*b* | Both dimensions equal 1, including at the threshold. | [`periodic_profile_dimension_one`](Takagi/PeriodicCritical.lean#L62) |
| Every transcendental *b* > 1, 1/*b* < λ < 1 | Both conclusions with dimension *D* = 2 + log(λ)/log(*b*). At (*e*⁴, *e*⁻²), *D* = 3/2. No external theorem. | [`transcendental_graph`](Takagi/SlicePieceHeight.lean) · [`exp_four_graph`](Takagi/SlicePieceHeight.lean) |
| Algebraic *b* > 1 whose primitive minimal relation *P* has \|*P*(0)\| ≥ 2, in particular every rational and every integer base | Both conclusions with dimension *D*. No external theorem. | [`nonunit_graph`](Takagi/NonunitHeightOne.lean) · [`rational_graph`](Takagi/NonunitHeightOne.lean) · [`integer_graph`](Takagi/NonunitHeightOne.lean) |
| Algebraic *b* > 1 with a root *c* of *P* such that *b*λ\|*c*\| < 1 (real or nonreal *c*); golden ratio for all 1/ϕ < λ < 1 | Both conclusions with dimension *D*. At λ = ϕ<sup>−3/4</sup>, *D* = 5/4. No external theorem. | [`fastRoot_ergodic_height_one`](Takagi/AlgebraicTheoremA.lean) · [`golden_graph`](Takagi/RealConjugateHeightOne.lean) · [`golden_five_fourths_graph`](Takagi/RealConjugateHeightOne.lean) |
| Every real *b* > 1, every 0 < λ < 1 | **Theorem A**: both conclusions with dimension max{1, *D*}. No additional unproved input is needed beyond the stated assumptions. | [`theoremA`](Takagi/UnitSlowCase.lean) |
| Nonconstant continuous 1-periodic profile ψ with finitely many affine pieces per period; every real *b* > 1, 1/*b* < λ < 1 | **Theorem B**: dimensions in [1, *D*] for every phase; without a cancelling phase both conclusions with dimension *D*; with one, a periodic cancelling phase and every dimension in [1, *D*] with prescribed prefixes; a finite list of pairs with rational first coordinate and all their simultaneous positive integer roots. No external theorem. | [`theoremB`](Takagi/TheoremB.lean#L398) |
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

## Theorem B

**Lean proves the spectrum and classification in Theorem B.** The paper proves computability for algebraic inputs. The Lean results below give finite bounds and necessary polynomial conditions for candidates. For every nonconstant continuous 1-periodic profile ψ with finitely many affine pieces per period, every *b* > 1 and every 1/*b* < λ < 1, with *D* = 2 + log(λ)/log(*b*), the final statement [`theoremB`](Takagi/TheoremB.lean#L398) combines five parts:

* (B0) 1 ≤ dim Γ ≤ *D* for every one-sided phase and every interval with nonempty interior: [`one_le_polyGraph_dim`](Takagi/PolygonalProfile.lean#L134), [`polyGraph_dim_le`](Takagi/PolygonalProfile.lean#L143);
* (B1) without a cancelling two-sided phase, dimension *D* for every prescribed phase and exact dimension *D* of the natural graph measure on bounded inputs: [`polygonal_sharp`](Takagi/TheoremB.lean#L310);
* (B2) a periodic cancelling phase whenever a cancelling phase exists: [`periodic_cancelling`](Takagi/JumpPaths.lean#L684);
* (B3) when a cancelling phase exists, every *d* ∈ [1, *D*] and every finite set of prescribed coordinates admit one phase with graph dimension *d* on every interval: [`phase_spectrum_of_exceptional`](Takagi/PhaseSpectrum.lean#L450);
* (B4) a finite list of pairs (*R*, *L*) with rational *R* > 1 and 1/*R* < *L* < 1 such that (*b*, λ) is exceptional exactly when (*b*<sup>*n*</sup>, λ<sup>*n*</sup>) is a listed pair for some positive integer *n*. For the candidates, 1/(*R* *L*) is a root of an explicit nonzero polynomial. See [`exceptional_pairs`](Takagi/ExceptionalPairs.lean#L305), [`exceptional_pairs_effective`](Takagi/ExceptionalPairs.lean#L253); cancellation is equivalent to Fourier conditions of the jump equation: [`cancelling_iff_fourierCond`](Takagi/JumpCancel.lean#L382).

For (B1) the Theorem A machinery is generalized to normalized piecewise affine profiles in [Takagi/Prof](Takagi/Prof) (class `PLProfile`, absence of cancellation as the class `NoCancel`). A nonconstant polygonal profile becomes such a profile after a change ψ ↦ *a*ψ + *c* with *a* > 0 ([`Polygonal.exists_PLProfile`](Takagi/PolygonalPL.lean#L125)); graphs and natural measures correspond under the bi-Lipschitz map (*x*, *y*) ↦ (*x*, *ay* + *c*′). Height one of ergodic stationary laws is proved at every base ([`Prof.ergodic_height_one_all`](Takagi/TheoremB.lean#L44)), with the same case split as in Theorem A:

* transcendental *b*: resampling on a fine grid and separated binary slope codes ([`Prof.transcendental_ergodic_height_one`](Takagi/Prof/Transcendental.lean#L291));
* \|*P*(0)\| ≥ 2: the variance of the past slope under digit phases is either positive or zero almost everywhere (ergodicity of the backward shift). If it is positive, the ergodic theorem makes bad depths rare and Lemma D.2 with rare bad depths gives Fourier moments ([`fourierMoments_restricted`](Takagi/BadDepthTree.lean#L1427)). If it is zero, the height is invariant under all digit phases, which are dense in the translations ([`translation_mem_closure_unitSum`](Takagi/RemoteDensity.lean#L421)), so it vanishes identically, against the absence of cancellation ([`Prof.nonunit_ergodic_height_one`](Takagi/Prof/NonunitCase.lean#L1136));
* \|*P*(0)\| = 1: a fast conjugate ([`Prof.complexConj_ergodic_height_one`](Takagi/Prof/ComplexConjugateHeightOne.lean#L458)) or a slow one ([`Prof.height_one_of_contracting_conjugate`](Takagi/Prof/UnitSlowCase.lean#L115)).

The transfer to prescribed phases is [`Prof.prescribed_phase_graph_dimension`](Takagi/Prof/SharpTransfer.lean#L162) and [`Prof.sharp_graph_of_stationary_height`](Takagi/Prof/SharpTransfer.lean#L148). Plan and history: [NOTES_theoremB.md](NOTES_theoremB.md).

## Reproduce the verification

From the repository root, with Elan installed, run

```sh
cd formalization
lake exe cache get
./verify.sh
```

[Lean 4.19.0](lean-toolchain) and [mathlib](lake-manifest.json) are pinned. The script builds the project, checks public theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`, and replays mathematical declarations, including private lemmas, in a fresh kernel environment. At this revision the audit covers 2878 public theorems and the replay 5773 declarations from 374 modules. An external theorem passed as a hypothesis remains a hypothesis after replay; `theoremA` and `theoremB` take none. Every push that changes this directory reruns the script on GitHub. [Verification script](verify.sh) · [Axiom audit](Audit.lean) · [Kernel replay](Replay.lean) · [Verification runs](https://github.com/ppadfoot/takagi-real-bases/actions/workflows/lean.yml)

## Proofs by topic

<a id="golden-ratio-checklist"></a>
<a id="stationary-input-and-branch-words"></a>
<a id="how-to-read-the-remaining-steps"></a>
<a id="entropy-of-a-fixed-prefix-at-two-observation-depths"></a>

[Golden-ratio proof, step by step](PROOF-GUIDE.md#golden-ratio-checklist) · [Stationary input and branch words](PROOF-GUIDE.md#stationary-input-and-branch-words) · [Projection and entropy dependencies](PROOF-GUIDE.md#proof-dependencies) · [Fixed-prefix entropy](PROOF-GUIDE.md#entropy-of-a-fixed-prefix-at-two-observation-depths) · [All proof topics](PROOF-GUIDE.md)
