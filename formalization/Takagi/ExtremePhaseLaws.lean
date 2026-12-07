import Takagi.StationaryComponents
import Mathlib.Analysis.Convex.KreinMilman

/-! Compact witnesses for stationary phase laws. Maximizing the mass of a
closed witness permits the choice of a shift-ergodic maximizing law. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

local instance extremePhaseMetric : MetricSpace PhaseSpace := metrizableSpaceMetric PhaseSpace

private def phaseMoments (μ : ProbabilityMeasure PhaseSpace) (f : PhaseSpace →ᵇ ℝ) :=
  ∫ x, f x ∂(μ : Measure PhaseSpace)

private lemma moments_injective : Function.Injective phaseMoments := by
  intro μ ν e
  apply Subtype.ext
  change (μ : Measure PhaseSpace) = (ν : Measure PhaseSpace)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => congrFun e f)

private lemma moments_cont : Continuous phaseMoments :=
  continuous_pi fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private lemma conditional_stationary {b : ℝ} (hb : 1<b) {Y : Set PhaseSpace}
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLawsOn b Y)
    {s : Set PhaseSpace} (hs : MeasurableSet s) (inv : phaseShift ⁻¹' s = s)
    (pos : (μ : Measure PhaseSpace) s ≠ 0) :
    (⟨cond (μ : Measure PhaseSpace) s,cond_isProbabilityMeasure pos⟩ : ProbabilityMeasure PhaseSpace) ∈ stationaryLawsOn b Y := by
  apply And.intro _ (cond_absolutelyContinuous hμ.2)
  apply stationary_of_invariant_density hb μ (⟨cond (μ : Measure PhaseSpace) s,cond_isProbabilityMeasure pos⟩) hμ.1 _ cond_absolutelyContinuous
  apply MeasurePreserving.smul_measure
  convert hμ.1.1.restrict_preimage hs using 1
  rw [inv]

private lemma compact_maximizers {b : ℝ} {Y K : Set PhaseSpace} (hc : IsClosed Y) (hk : IsClosed K)
    (ne : (stationaryLawsOn b Y).Nonempty) :
    ∃ c : ℝ≥0∞, (∀ μ ∈ stationaryLawsOn b Y, (μ : Measure PhaseSpace) K ≤ c) ∧
      let F := {μ ∈ stationaryLawsOn b Y | c ≤ (μ : Measure PhaseSpace) K}
      IsCompact F ∧ F.Nonempty := by
  let m (μ : ProbabilityMeasure PhaseSpace) := (μ : Measure PhaseSpace) K
  have usc : UpperSemicontinuous m := upperSemicontinuous_iff_limsup_le.2
    fun μ => ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (tendsto_id (x := 𝓝 μ)) hk
  let D := (stationaryLawsOn b Y ×ˢ (univ : Set ℝ≥0∞)) ∩ {p | p.2 ≤ m p.1}
  have compact : IsCompact D := ((compact_stationary_laws_on b hc).prod isCompact_univ).inter_right usc.IsClosed_hypograph
  obtain ⟨μ,hμ⟩ := ne
  obtain ⟨⟨ν,c⟩,hν,top⟩ := compact.exists_isMaxOn (show D.Nonempty from ⟨(μ,m μ),⟨hμ,mem_univ _⟩,(show m _ ≤ m _ from le_rfl)⟩)
    continuous_snd.continuousOn
  refine ⟨c,fun ρ hρ => top (show (ρ,m ρ) ∈ D from ⟨⟨hρ,mem_univ _⟩,(show m _ ≤ m _ from le_rfl)⟩),?_,⟨ν,hν.1.1,hν.2⟩⟩
  exact (compact_stationary_laws_on b hc).inter_right ((upperSemicontinuous_iff_isClosed_preimage.1 usc) c)

/-- A positive compact witness for a stationary law is also positive for a
shift-ergodic, physically invariant law in the same closed family. -/
theorem ergodic_witness_of_positive_compact {b : ℝ} (hb : 1<b) {Y K : Set PhaseSpace}
    (hc : IsClosed Y) (hk : IsCompact K) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLawsOn b Y) (positive : 0 < (μ : Measure PhaseSpace) K) :
    ∃ ν ∈ stationaryLawsOn b Y, Ergodic phaseShift (ν : Measure PhaseSpace) ∧ 0 < (ν : Measure PhaseSpace) K := by
  obtain ⟨c,upper,compact,ne⟩ := compact_maximizers hc hk.isClosed ⟨μ,hμ⟩
  let F := {ν ∈ stationaryLawsOn b Y | c ≤ (ν : Measure PhaseSpace) K}
  obtain ⟨x,extreme⟩ := (compact.image moments_cont).extremePoints_nonempty (ne.image phaseMoments)
  obtain ⟨ν,hν,rfl⟩ := (mem_extremePoints.1 extreme).1
  have stat : ν ∈ stationaryLawsOn b Y := hν.1
  have eq : (ν : Measure PhaseSpace) K = c := le_antisymm (upper ν stat) hν.2
  refine ⟨ν,stat,⟨stat.1.1,⟨?_⟩⟩,positive.trans_le ((upper μ hμ).trans hν.2)⟩
  intro s hs inv
  by_contra fail
  let P : Measure PhaseSpace := ν
  obtain ⟨ps,pc⟩ : P s ≠ 0 ∧ P sᶜ ≠ 0 := by
    simpa [eventuallyConst_set,ae_iff,and_comm,P] using fail
  let U : ProbabilityMeasure PhaseSpace := ⟨cond P s,cond_isProbabilityMeasure ps⟩
  let V : ProbabilityMeasure PhaseSpace := ⟨cond P sᶜ,cond_isProbabilityMeasure pc⟩
  have su : U ∈ stationaryLawsOn b Y := conditional_stationary hb ν stat hs inv ps
  have sv : V ∈ stationaryLawsOn b Y := conditional_stationary hb ν stat hs.compl (by rw [preimage_compl,inv]) pc
  let a := (P s).toReal
  let d := (P sᶜ).toReal
  have ap : 0<a := ENNReal.toReal_pos ps (measure_ne_top P _)
  have dp : 0<d := ENNReal.toReal_pos pc (measure_ne_top P _)
  have sum : a+d=1 := by
    simpa [a,d,ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P sᶜ)] using
      congrArg ENNReal.toReal (measure_add_measure_compl (μ := P) hs)
  have weighted := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := K) hs P)
  change (((U : Measure PhaseSpace) K)*(P s)+((V : Measure PhaseSpace) K)*(P sᶜ)).toReal=(P K).toReal at weighted
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),ENNReal.toReal_mul,ENNReal.toReal_mul] at weighted
  change _*a+_*d=((ν : Measure PhaseSpace) K).toReal at weighted
  rw [eq] at weighted
  have cf : c ≠ ∞ := eq ▸ measure_ne_top _ _
  have u := ENNReal.toReal_mono cf (upper U su)
  have v := ENNReal.toReal_mono cf (upper V sv)
  have both : c ≤ (U : Measure PhaseSpace) K ∧ c ≤ (V : Measure PhaseSpace) K := by
    constructor
    · apply (ENNReal.toReal_le_toReal cf (measure_ne_top _ _)).1
      by_contra! less; nlinarith [mul_pos (sub_pos.mpr less) ap, mul_nonneg (sub_nonneg.mpr v) dp.le, congrArg (c.toReal * ·) sum]
    · apply (ENNReal.toReal_le_toReal cf (measure_ne_top _ _)).1
      by_contra! less; nlinarith [mul_pos (sub_pos.mpr less) dp, mul_nonneg (sub_nonneg.mpr u) ap.le, congrArg (c.toReal * ·) sum]
  have segment : phaseMoments ν ∈ openSegment ℝ (phaseMoments U) (phaseMoments V) := by
    refine ⟨a,d,ap,dp,sum,?_⟩
    funext f
    change a*(∫ z, f z ∂cond P s)+d*(∫ z, f z ∂cond P sᶜ)=∫ z, f z ∂P
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_inv]
    change a*(a⁻¹*(∫ z in s, f z ∂P))+d*(d⁻¹*(∫ z in sᶜ, f z ∂P))=_
    simpa [←mul_assoc,ap.ne',dp.ne'] using integral_add_compl (μ := P) hs (f.integrable P)
  have equal := moments_injective ((mem_extremePoints.1 extreme).2 _ ⟨U,⟨su,both.1⟩,rfl⟩
    _ ⟨V,⟨sv,both.2⟩,rfl⟩ segment).1
  have zero : (U : Measure PhaseSpace) sᶜ=0 := by simp [U,cond_apply,hs]
  exact pc (by simpa only [equal] using zero)

/-- Any Borel property shared almost surely by all ergodic stationary laws
holds almost surely for every stationary law in the same closed family. -/
theorem stationary_ae_of_ergodic {b : ℝ} (hb : 1<b) {Y G : Set PhaseSpace} (hc : IsClosed Y)
    (mg : MeasurableSet G) (all : ∀ μ ∈ stationaryLawsOn b Y, Ergodic phaseShift (μ : Measure PhaseSpace) →
      ∀ᵐ z ∂(μ : Measure PhaseSpace), z ∈ G) (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLawsOn b Y) :
    ∀ᵐ z ∂(μ : Measure PhaseSpace), z ∈ G := by
  apply mem_ae_iff.2
  by_contra bad
  obtain ⟨K,sub,hk,hp⟩ := mg.compl.exists_lt_isCompact_of_ne_top (measure_ne_top (μ : Measure PhaseSpace) _) (pos_iff_ne_zero.2 bad)
  obtain ⟨ν,hν,erg,positive⟩ := ergodic_witness_of_positive_compact hb hc hk μ hμ hp
  exact positive.ne' (measure_mono_null sub (mem_ae_iff.1 (all ν hν erg)))

end Takagi
