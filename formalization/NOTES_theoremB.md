# Plan: a Lean proof of Theorem B (preprint v1.1.0)

Theorem B (thm:spectrum-main, thm:phase-spectrum, thm:jump-rational,
thm:period-witness). Fixed: a nonconstant continuous 1-periodic profile ψ with
finitely many affine pieces per period, b > 1, b⁻¹ < λ < 1, D = 2 + log λ / log b.

## Target statement (Lean)

* (B0) every one-sided phase θ and interval J with nonempty interior:
  1 ≤ dimH Γ_J(T_θ) ≤ D.
* (B1) no cancelling two-sided phase ⇒ for every θ and J: dimH = D, and on
  bounded J the natural graph measure is exact dimensional of dimension D.
* (B2) a cancelling phase exists ⇒ a periodic cancelling phase exists.
* (B3) a cancelling phase exists ⇒ for every d ∈ [1, D], every finite set of
  prescribed coordinates, one extension θ with dimH Γ_J(T_θ) = d on every J.
* (B4) finite list of rational pairs (R, L): exceptional (b, λ) are exactly
  (R^{1/n}, L^{1/n}); R = u/v with 2 ≤ u ≤ min(M₊, M₋); candidates for L are
  roots of explicit nonzero polynomials (formal rendering of effectivity).

## Parts

1. Profile layer: `Polygonal ψ`, Lipschitz, knots/jumps, one-sided series,
   graph; bounds (B0) from `periodic_profile_series_holder`, `dimH_holder_graph_le`.
2. §7 jump equation: cancellation ⇔ bounded solution of the jump recurrence
   (needs the Fourier criterion on the orbit group H); finite support; rational
   pairs (B4).
3. §8 periodic witness (B2): states = finitely many atoms with labelled
   weights; transition relation = finite union of rational affine pieces (in
   lifted coordinates); stabilization; closing a cycle by the expansion
   argument (R^p J - I invertible).
4. Spectrum (B3): Barański-type theorem for Q(x) = Σ_k λ^{n_k} q(b^{n_k} x + w_k),
   q polygonal mean zero nonconstant; choose n_k (k², ⌊R^k⌋, k!), upper box
   covering and mass-distribution lower bound; shear by the Lipschitz T_{v*}.
5. (B1) general PL stationary alternative: generalize the tent machinery.
   * remote future trivial (b transcendental or |P(0)| ≥ 2): largest atom,
     point masses ⇒ supp μ ⊂ E₀ (contradiction), atomless ⇒ resampling ⇒ t = 1;
   * |P(0)| = 1: contracting conjugate (fast and slow) for a general profile;
   * transfer to prescribed phases.
6. Assembly `theoremB`, docs, audit, replay, push.

## Progress

* Part 1 (profile layer, B0) — done: `PolygonalProfile.lean` (`Polygonal`, `polyGraph`,
  `one_le_polyGraph_dim`, `polyGraph_dim_le`), `ProfileJumps.lean` (Bernoulli
  representation `Polygonal.bern_repr`).
* Fourier test — done: `BohrMeans.lean`, `CancellationFourier.lean`
  (`cancelling_frequency`, `cancelling_rational_power`).
* Part 2 (§7 and B4) — done:
  * `JumpMeasures.lean`: atomic measures on the circle, `Q_N`, `L_N`, Fourier
    coefficients and uniqueness.
  * `JumpEquation.lean`: the past series solves the jump equation under the
    Fourier conditions (`jump_of_fourier`); bounded solutions are unique
    (`eq_pastSeries`); mass zero.
  * `JumpCancel.lean`: least rational power (`RatPowData`), frequency classes,
    `cancelling_iff_fourierCond` (cancellation ⇔ Fourier conditions of the jump
    equation, both directions, via fibrewise grouping of the increment series).
  * `JumpSupport.lean`: finite support (`jump_support`, Lemma 7.2), atom weights
    as polynomials in `r` (`weight_repr`), `exists_root` (the nonzero polynomial
    is obtained by a purely algebraic coefficient argument — no analytic
    continuation), sign argument (`exists_negative_coset`).
  * `ExceptionalPairs.lean`: residue copy, reduction to rational pairs,
    `exceptional_rational` (u ≤ M₋, u ≤ M₊, v/(uL) root of a nonzero member of
    `jumpPolys`), `exceptional_pairs_effective`, `exceptional_pairs` (B4).
* Part 3 (B2, periodic witness) — done:
  * `TorusPieces.lean`: pieces `z + π(W)` of tori, countable hitting times, the covering
    lemma (a piece covered by finitely many pieces lies in one), finite decomposition of
    integer-affine sets (compactness), stabilization of decreasing finite unions of pieces
    (Dershowitz–Manna order on the dimensions of maximal pieces).
  * `PartitionTangent.lean`: tangent spaces described by equalities; the closing lemma
    `partSub_end_sub_start` (`ρ⁻¹J - I` injective).
  * `AffineSystem.lean`: labelled affine transition systems on tori; `exists_periodic`
    (a bi-infinite path implies a periodic path: stabilization, a cycle of pieces,
    tangent closing).
  * `JumpPaths.lean`: bounded solutions ⇒ Fourier conditions (`fourierCond_of_jump`); the
    transition system of the jump equation (atoms, labels, block schemes); both directions
    of the encoding; `periodic_cancelling_rat`, **`periodic_cancelling`** (B2 done).
* Part 4 (B3, spectrum / Barański) — sparse-series theorem done:
  * `SparseUpper.lean`: `sparseSeries`, head/tail bounds, split square cover,
    `sparse_unit_null`, `sparse_dimH_le`, `sparse_dimH_le_of_ratio`, `sparse_dimH_le_one`.
  * `SparseCantor.lean`: `SparseLowerHyp`, good intervals, `BigGap`, children,
    the address space with the uniform product law, separation, continuity, counting.
  * `SparseLower.lean`: steepness `head_steep`, `one_step`, `vertical` (multi-level
    vertical distribution, Barański telescoping), `ball_mass`, `main_term_le`,
    `ball_bound`.
  * `SparseDimension.lean`: `const_absorb`, `mass_bound`, `sparse_dimH_ge`,
    `sparse_dimH_eq` (ratio → R), `sparse_dimH_eq_one` (ratio → ∞).
  * `PhaseSpectrum.lean`: increasing knot / affine increment, Lipschitz one-sided
    sums of cancelling phases, shear invariance, `modPhase_series`, sequences
    `seqR`, `seqInf`, and **`phase_spectrum_of_exceptional`** (B3 done).
* Part 5 (B1, general profiles) — done. Plan as carried out:
  * The Theorem A development hard-codes the tent (≈130 files mention tent-dependent
    definitions). Approach: generalized copies in `Takagi/Prof/` (namespace
    `Takagi.Prof`), with a class `Profile` (normalized: 1-periodic, 1-Lipschitz,
    values in `[0, 1/2]`, piecewise affine with finitely many knots). Theorem A files
    stay untouched. Dimension statements are invariant under `ψ ↦ aψ + c`, so the
    normalization is no loss.
  * Phase A: transfer layer (`StationaryHeightOne` ⇒ dimension `D` and exact
    dimensionality) for a profile; the uniform oscillation witness comes from
    compactness and the absence of cancelling phases instead of the first harmonic.
  * Phase B: transcendental bases — resampling past coordinates on a fine grid
    `j/K` (instead of half-period flips); slope values are separated, so digit trees
    give Fourier moments.
  * Phase C: `|P(0)| ≥ 2` — the paper's route: H-invariance of stationary laws makes the
    conditional past-slope law explicit (Haar on the past fibre `G₀`); dichotomy via
    the variance (`v = 0` set is shift invariant); `v = 0` a.s. ⇒ `F` invariant under
    `⋃ Gₙ`, dense in `H` (character separation + extension via Stone–Weierstrass and
    Haar, `remote_frequency_eq_zero`) ⇒ cancelling phase; `v > 0` ⇒ resampling.
  * Phase D: `|P(0)| = 1` — contracting conjugate: generalize kink lattices to knot
    types with jumps `Δᵢ`, the unmatched-kink lemma with domination after `h` levels.
  * Phase E: assembly `theoremB`.
  * Status:
    * Tooling (outside the repo): `profcopy.py` copies a Takagi file into `Takagi/Prof`
      keeping only the profile-dependent declarations that are needed (`declinfo.py`,
      `needed.py` compute these), `pbuild.sh` builds and threads `[NoCancel b lam]`.
    * Phase A done: `Prof/Basic` (classes `Profile`, `NoCancel`), the transfer chain
      (`Prof/SharpTransfer`: `prescribed_phase_graph_dimension`,
      `sharp_graph_of_stationary_height`), the generic height-one framework
      (`Prof/SupportedPerturbation`: `height_one_of_supported_perturbations`) and
      `Prof/ErgodicHeightTransfer`.
    * `Prof/PL`: class `PLProfile` (knots, right slope, affine pieces), clearance of
      knots for stationary laws, `pastPert_derivative`.
    * Phase B done: `Prof/Transcendental` (`transcendental_ergodic_height_one`): sparse
      grid resampling, separated binary slope codes.
    * Unit case done: `Prof/RealKinks`, `Prof/KinkJump`, `Prof/ComplexKinks`, `Prof/ComplexSlope`,
      `Prof/KinkPlacement`, `Prof/ComplexPlacement` (knot types with jumps; unmatched kink lemma),
      fast conjugate case `Prof/ComplexConjugateHeightOne` (`Prof.complexConj_ergodic_height_one`),
      slow case via the profile-adapted coding (piece index `pidx`) in `Prof/UnitSlowCase`
      (`Prof.height_one_of_contracting_conjugate`).
    * Nonunit case `|P(0)| ≥ 2` — done:
      * `BadDepthTree.lean` — Lemma D.2 (slope moments), restricted scalar case with rare bad
        depths: `fourierMoments_restricted`. Proof by weights `θ^{#failures}` along a residue class
        of depths (no pattern counting), weighted propagation `DTree.wpropagate`,
        iteration `DTree.iterate_weighted`, `DTree.few_bad_bound`.
      * `DigitPhaseAlgebra.lean` — additivity and shifts of relation lifts, reduction of integer
        choices to digits, invariance of the digit law under digit-phase translations
        (`digitLaw_map_add`), backward shifts of digit phases.
      * `RemoteDensity.lean` — characters of the orbit group, separation of closed subgroups,
        density of the sums of shifted unit digit phases in the translations
        (`translation_mem_closure_unitSum`).
      * `Prof/NonunitCase.lean` — the variance `v(T)` of the past slope under digit phases and its
        dichotomy (`slopeVar_dichotomy`, by ergodicity of the backward shift); `v > 0`: ergodic
        frequency of bad depths and Fourier moments of the restricted slope law; `v = 0`: the height
        is invariant under all translations, hence additive and sublinear, hence zero, against
        `NoCancel` (`not_var_zero`); `Prof.nonunit_ergodic_height_one`.
* Part 6 (assembly) — done:
  * `PolygonalPL.lean` — `Polygonal.exists_PLProfile`: a nonconstant polygonal profile is a normalized
    `PLProfile` after `ψ ↦ aψ + c` with `a > 0` (knots `fract(P i)`, measurable periodic right slope).
  * `TheoremB.lean` — `Prof.ergodic_height_one_all` (dispatch over bases as in Theorem A),
    `Prof.sharp_graph_all`, the bi-Lipschitz vertical map `vertAff` (Hausdorff dimension and exact
    dimensionality are preserved), `polygonal_sharp` (B1) and the combined `theoremB`.
  * All modules are imported by `Takagi.lean`; compiler helpers of a few computable definitions
    (`Prof.ctent`, `sparseHead`, `jlin`, `rootX`, `rootY`, `pullEq`, `dotR`) were removed by marking
    those definitions `noncomputable`, so that the kernel replay accepts every module.
  * `theoremB` depends only on `propext`, `Classical.choice`, `Quot.sound`.
