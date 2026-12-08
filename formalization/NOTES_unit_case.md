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
