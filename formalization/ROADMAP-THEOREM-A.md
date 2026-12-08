# Roadmap: an unconditional Lean proof of Theorem A (preprint v1.1.0)

Version 1.1.0 of the preprint replaces the projection theorems of Wu and of
Cohen–Shmerkin–Wang–Zakharov by two elementary lemmas (Appendix B). The target
is one Lean theorem stating Theorem A for every b > 1, 0 < λ < 1, every phase
and every interval of positive length, with no hypotheses.

The Lean development reduces Theorem A to height dimension one for every
ergodic stationary phase law (`height_lower_of_ergodic_laws`), and
`theoremA_of_unitSlow` assembles Theorem A for every base and amplitude from
the case analysis below. The last case `UnitSlowHeightOne` is now proved
(`unitSlow_height_one`), and `theoremA` (UnitSlowCase.lean) states Theorem A
with no hypotheses. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Work items

| # | Item | Paper | Status |
|---|------|-------|--------|
| 1 | Ergodic decomposition of a dyadic CP distribution | §3, used in Lemma 3.1 | done (`planarCPErgodicDecomposition`) |
| 2 | Gaussian collision bound and Frostman energies | App. B, (B.2) | done (`SliceGain.lean`) |
| 3 | Slice gain: averaged projected collision energy | Lemma B.1 | done (`SliceEntropy.lean`) |
| 4 | Slice gain: grid entropy, Rényi bound, concavity | Lemma B.1 | done (`slice_projection_gain`) |
| 5 | Moments of the slope law, uniform tree case | Lemma B.2 | done (`SpreadTree.moment_bound`, `fourierMoments_of_digits`) |
| 6 | Moments of the kink directions | Cor. 4.2 | done (`real_past_direction_fourier`, `complex_past_direction_fourier`) |
| 7 | Exact dimensions of horizontal marginal and slices of an ergodic CP component | §3 | done (`ergodic_cp_slice_dimensions`) |
| 8 | Conditional vertical dimension in the marked limit | (3.6) | done (`takagi_planar_cp_column`, `ae_mark_realized`) |
| 9 | Planar conclusion of Lemma 3.1 without Wu | §3 | done (`height_one_of_slice_projection`, `height_one_of_supported_perturbations`) |
| 10 | Contracting conjugate, fast case b λ \|c\| < 1, real and nonreal | §5.6, q > ρ | done (`realConj_graph`, `complexConj_ergodic_height_one`) |
| 11 | \|P(0)\| ≥ 2: past perturbations | Lemmas 5.2–5.4 | done by sign-controlled past phases (`nonunit_graph`); the tent needs no largest-atom or point-mass argument |
| 12 | Higher-dimensional Lemma 3.1 with fast coordinates | §3 | done (`h_height_one_at_supported_mark`, `h_marked_supported_slope_bound`, `HColumnWindows.lean`) |
| 13 | The conjugate cases q = ρ, q < ρ at unit constant coefficient | Lemma 5.8 | done through the lifted observation (X, Re D, Im D, Y): `lifted_cp_entropy_ge_one_bit`, `lifted_cp_column`, `lifted_event_bound`, `full_direction_law`, `height_one_of_contracting_conjugate` |
| 14 | Assembly of Theorem A | Cor. 5.14 | done (`theoremA`) |
