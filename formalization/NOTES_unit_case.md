# Plan for the unit-constant case of Theorem A (working notes)

Goal: discharge `UnitSlowHeightOne` (AlgebraicTheoremA.lean): for an ergodic
stationary law η and a root `c` of the minimal polynomial with `0<|c|<1`
(exists when |P(0)|=1; any ratio of `bλ|c|` to 1), prove `HeightOneForLaw b lam η`.

Observation (a = 3): `u = (X, Re D, Im D, Y) : Fin 4 → ℝ`, where for the
parent observation `s = parentObservation b 0 z` with phase `V = timePhase b 0 z`
and input `X = timeInput 0 z`: `D = complexCoordinate (λc) b (phaseLift ∘ V|ℕ) X`,
`Y = sampledHeight`. Projections `hForm θ u = (⟪θ,(X,ReD,ImD)⟫+Y)/√(1+‖θ‖²)`.
Physical translation `T(w)_j = Re(c^j w)`, parameter `w` uniform on the unit disc.
Direction `θ_w = (A, Re w, -Im w)` so that `hForm θ u ∝ F_{V+T}(X) − K` on a piece.

Done (all compile, axioms clean):
* d-dim CP endgame `h_height_one_at_supported_mark` (HProjection),
* piece window/event machinery `h_marked_piece_event_upper` (HPieceEvent),
* `h_marked_supported_slope_bound` (HSupported): eventwise bounds at variable
  slopes ⇒ pointwise bound at supported directions,
* Lemma B.2 with variable scales (ScaleTree), vector moments of digit laws
  (VecMoments), joint tree moments for any |c| vs q (JointTreeMoments),
* `complex_joint_direction_law` (JointDirectionLaw): at a.e. centre phase V a
  law ω on HSpace 3 with VecFourierMoments, ω-a.e. θ in the essential support of
  `(vol|disc).map (centerDirection b lam c V N)` for every N.

Remaining:
C1 lifted sample u and measurability; C2 CP limit via
   `conditional_cp_endpoint_entropy` (d = 4, s = parentObservation b 0,
   w n = prefixGraphState b (N n));
C3 mean ≥ log 2: compare lifted cell information with the planar one
   (finer partition ⇒ larger information at the fine end; coarse end costs O(n));
C4 (x,D)-column slice deficit (adapt planar_column_deficit / column_coarse_cost:
   on deep prefix pieces at heightPrefixDepth, D varies by (λ|c|)^N ≪ cell size),
   plus d-dim analog of `MarkedSampleLimit.column_deficit`;
C5 piece labels: label = encode(future crossing code (parent-relative,
   `complexCrossingCode b c w U X`), past kink count, event bit) : ℕ.
   On a class the function F_{V+T} − F_V − Re(w D_V) is affine; define the slope
   and intercept by averaging over the class w.r.t. parentKernel restricted to it
   (avoids explicit formulas); conditional law of `out` given (s,label) is an
   affine image of the external-height kernel of `ExternalEventReference`
   (label := encoded label ∘ mark), so the rate t transfers;
   then `h_marked_piece_event_upper` with J = {bit = 1} for every event B.
   Identify the slope at the sample with `complexCenterSlope (centerPhase) N w`.
D  assembly as in `height_one_of_supported_perturbations`, using
   `h_marked_supported_slope_bound`, `complex_joint_direction_law` at the centre
   phase, realized slices from C4, mean from C3, `h_height_one_at_supported_mark`.

## Progress (later)
Done additionally: PieceCodes (eventually-constant codes, labels), ParentPastCells
(past half-cells fixed on the surviving interval), ParentPieces (affine piece identity),
ClassAverage (class averages; affine invariance of local dimension), LiftedExternal
(external rate after labels on any grid), LiftedSample ((X,ReD,ImD,Y)), LiftedPieces
(labels, measurability), CodeFiniteness (labels positive a.s.), LiftedEvent
(`lifted_event_bound`: event bounds for each w and event B, given a CP limit),
FullCenterSlope / DirectionAtMarks (`full_direction_law`, `mark_direction_eq_full`).

Remaining:
C2 CP limit for liftedSample (conditional_cp_endpoint_entropy, d=4, record
   ((parentObservation b 0, grid4), prefixGraphState b (N n))).
C3 mean ≥ log 2: fine end I_lift ≥ I_x (x-cell; a.e. via positive cell mass);
   ∫ I_x = ∫ scalarGridEntropy(parentKernel s_N)(offset)(2^{-J} b^N) (independent_record_joint
   with out = d + b^{-N}X_N − A_0, finite_conditional_information); rate via
   terminal_input_entropy_rate with worst-case offsets (moving trick). Coarse end:
   given the record the lifted point lies in a box (prefix_input_pullback,
   prefix_height_pullback, |D| ≤ C_D) meeting ≤ K·2^{3n} cells; entropy ≤ log card.
C4 (x,D)-column deficit: port ColumnWindows / ColumnHeightWindows / ColumnLimit to 4D
   (rectLabel4, lifted prefix graph law: D_{V_0}(d+b^{-N}u) = const + (λc)^N D_{V_N}(u)
   for u in the surviving interval — from surviving_past_halfcells).
D  assembly: lifted_event_bound + h_marked_supported_slope_bound + full_direction_law
   (centre phase measure preserving) + mark_direction_eq_full + endgame
   h_height_one_at_supported_mark.

## Status (final)
All items are done. C2/C3: `lifted_cp_entropy_ge_one_bit` (LiftedMean). C4: the complex
coordinate splits exactly on a prefix (`liftedD_split`: past pieces plus (λc)^N D at the
terminal time), so the lifted point is `auxPoint` of a whole-past record and the terminal
input (`aux_condDistrib`); coarse cost, fine row ball and the column deficit follow as in the
planar case (LiftedColumns, HColumnWindows). D: `height_one_of_contracting_conjugate`,
`unitSlow_height_one`, `theoremA` (UnitSlowCase).
