# Lean proofs for *Hausdorff dimension of Takagi graphs for real bases*

The [preprint](../iuzhakov-takagi-real-bases.pdf) states two general theorems. This directory verifies the following cases of Theorem A and selected results used in Theorem B. In the table, “both conclusions” means the graph dimension on each interval of positive length and exact dimensionality of the natural graph measure on each bounded such interval. Every phase sequence is prescribed in advance.

| Parameters of the tent series | Lean conclusion | Declaration |
| --- | --- | --- |
| Every real *b* > 1, 0 < λ ≤ 1/*b* | Both dimensions equal 1, including at the threshold. | [`periodic_profile_dimension_one`](Takagi/PeriodicCritical.lean#L62) |
| Every transcendental *b* > 1, 1/*b* < λ < 1 | Both conclusions with dimension *D* = 2 + log(λ)/log(*b*), given Wu and CP decomposition below. At (*e*⁴, *e*⁻²), *D* = 3/2. | [`transcendental_graph_of_wu_and_decomposition`](Takagi/PlanarStationaryHeight.lean#L86) |
| Golden ratio *b* = ϕ, 1/ϕ < λ < 1 | Both conclusions with dimension *D*, given the same two inputs. At λ = ϕ<sup>−3/4</sup>, *D* = 5/4. | [`golden_prescribed_phase_sharp`](Takagi/GoldenHeightOne.lean#L97) · [`golden_five_fourths_every_phase`](Takagi/GoldenHeightOne.lean#L116) |
| Every real *b* > 1, 1/*b* < λ < 1 | For each pair (*b*, λ), some *d* > 1 bounds the graph dimension from below for all phases. The upper bound is *D*. | [`tent_graph_dim_strict_lower`](Takagi/StripMass.lean#L257) · [`graph_dim_supercritical_upper`](Takagi/Bounds.lean#L68) |

The two explicit inputs are [`MengWuPlanarProjection`](Takagi/PlanarProjection.lean#L40), a theorem about projections of ergodic planar dyadic CP distributions outside countably many directions, and [`PlanarCPErgodicDecomposition`](Takagi/ErgodicMarkLift.lean#L108), ordinary ergodic decomposition for the planar distribution. A CP distribution records the measure and a sampled point as one zooms into successive dyadic cells. The Lean declarations take these statements as arguments. The project proves the step that retains the original marks through decomposition. [Wu’s preprint](https://arxiv.org/abs/2503.21923)

## What remains

**Theorem A above the threshold.** The transfer to an individual phase is available for any base once the appropriate stationary height estimates reach dimension 1. The tent’s first harmonic rules out cancellation at every base. The missing general conclusion is that the stationary height has dimension 1 throughout the remaining algebraic cases. [Transfer](Takagi/SharpTransfer.lean#L128) · [Ergodic reduction](Takagi/ErgodicHeightTransfer.lean) · [First harmonic](Takagi/Resonance.lean#L186)

The cubic root *b* > 9 of *b*³ − 9*b*² − 1 at λ = *b*<sup>−1/2</sup> tests the case of equal contraction ratios. Lemma 4.1 supplies the joint distribution of directions, and Lean proves that on a measured crossing-code piece, projection gives exactly the external height measure. To reach 3/2, the lower entropy and upper projection bounds must hold for the same limiting conditional measures of the four coordinates (*x*, Re *D*, Im *D*, height), where *D* here denotes the auxiliary complex coordinate. This requires a higher-dimensional projection argument. There are also algebraic cases with other contraction ratios and a separate argument involving the conditional law of the past slope in §5. [Directions](Takagi/ComplexDirectionMeasure.lean#L53) · [Projection on a piece](Takagi/ComplexHeightPieces.lean#L262) · [Cubic graph bounds](Takagi/CubicEqualScale.lean#L113)

**Theorem B.** If a two-sided phase gives identically zero height, Lean proves graph dimension 1 for its one-sided series. There are explicit telescoping examples and constructions with prescribed finite sets of cancelling amplitudes at zero phase. The general spectrum over all phases, existence of a periodic witness and classification of all exceptional parameters remain to be formalized. [Cancellation](Takagi/Cancellation.lean#L97) · [Finite realization](Takagi/ZeroAmplitude.lean#L189)

## Reproduce the verification

From the repository root, with Elan installed, run

```sh
cd formalization
lake exe cache get
./verify.sh
```

[Lean 4.19.0](lean-toolchain) and [mathlib](lake-manifest.json) are pinned. The script builds the project, checks public theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`, and replays mathematical declarations, including private lemmas, in a fresh kernel environment. An external theorem passed as a hypothesis remains a hypothesis after replay. [Verification script](verify.sh) · [Axiom audit](Audit.lean) · [Kernel replay](Replay.lean) · [Verified proof revision](https://github.com/ppadfoot/takagi-real-bases/actions/runs/47787130222)

## Proofs by topic

<a id="golden-ratio-checklist"></a>
<a id="stationary-input-and-branch-words"></a>
<a id="how-to-read-the-remaining-steps"></a>
<a id="entropy-of-a-fixed-prefix-at-two-observation-depths"></a>

[Golden-ratio proof, step by step](PROOF-GUIDE.md#golden-ratio-checklist) · [Stationary input and branch words](PROOF-GUIDE.md#stationary-input-and-branch-words) · [Projection and entropy dependencies](PROOF-GUIDE.md#proof-dependencies) · [Fixed-prefix entropy](PROOF-GUIDE.md#entropy-of-a-fixed-prefix-at-two-observation-depths) · [All proof topics](PROOF-GUIDE.md)
