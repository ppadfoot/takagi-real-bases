# Roadmap: an unconditional Lean proof of Theorem A (preprint v1.1.0)

Version 1.1.0 of the preprint replaces the projection theorems of Wu and of
Cohen–Shmerkin–Wang–Zakharov by two elementary lemmas (Appendix B). The target
is one Lean theorem stating Theorem A for every b > 1, 0 < λ < 1, every phase
and every interval of positive length, with no hypotheses.

The Lean development already reduces Theorem A to
`StationaryHeightOne b λ univ` for every supercritical pair, and by
`height_lower_of_ergodic_laws` to height dimension one for every ergodic
stationary phase law.

## Work items

| # | Item | Paper | Status |
|---|------|-------|--------|
| 1 | Ergodic decomposition of a dyadic CP distribution | §3, used in Lemma 3.1 | done (`planarCPErgodicDecomposition`) |
| 2 | Gaussian collision bound and Frostman energies | App. B, (B.2) | in progress (`SliceGain.lean`) |
| 3 | Slice gain: averaged projected collision energy | Lemma B.1 | in progress |
| 4 | Slice gain: grid entropy, Rényi bound, concavity | Lemma B.1 | open |
| 5 | Moments of the slope law, uniform and scalar cases | Lemma B.2 | open |
| 6 | Moments of the kink directions | Cor. 4.2 | open |
| 7 | Exact dimensions of the horizontal marginal and vertical slices of an ergodic CP component | §3, proof of Lemma 3.1 | open |
| 8 | Conditional vertical dimension in the marked limit | (3.6) | open |
| 9 | Planar conclusion of Lemma 3.1 without Wu | §3 | open |
| 10 | Real contracting conjugate, fast case (golden generalization) | §5.6, q > ρ | draft (`RealConjugateHeightOne.lean`) |
| 11 | Remote-future case: largest atom, point masses, resampling | Lemmas 5.2–5.4 | open |
| 12 | Higher-dimensional Lemma 3.1 with fast coordinates | §3 | open |
| 13 | Successive groups and the conjugate cases q = ρ, q < ρ | Lemma 5.7 | open |
| 14 | Assembly of Theorem A | Cor. 5.14 | open |
