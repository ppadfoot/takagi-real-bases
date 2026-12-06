import Takagi.PastResampling
import Takagi.ExponentialBase
import Takagi.SharpZeroPhase

/-! Explicit directions at the exponential test base, together with the
single remaining height estimate for every prescribed phase at this base. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem exp_four_physical_group : orbitGroup (Real.exp 4)=⊤ :=
  transcendental_orbitGroup_eq_top (Real.exp_pos _).ne' (exp_nat_transcendental (d := 4) (by decide))

/-- The true slope ratio is exp(-2). Every past coordinate can be
resampled here. The resulting direction law at every centre is atomless. -/
theorem exp_four_atomless_directions :
    let b := Real.exp 4
    let lam := Real.exp (-2)
    let q := (b*lam)⁻¹
    (∀ v : FlipAddress, (fun j => (pastFlip 1 v j : PhaseCircle)) ∈ orbitGroup b) ∧
      (∀ (v : FlipAddress) (n : ℕ), pastFlip 1 v (n:ℤ)=0) ∧
      ∀ V : ℤ → ℝ, let f := fun v => pastSlopeValue q (fun j => V j+pastFlip 1 v j)-pastSlopeValue q V
        Continuous f ∧ Function.Injective f ∧ NoAtoms (flipLaw.map f) := by
  intro b lam q
  have eq : q=(Real.exp 2)⁻¹ := by dsimp [q,b,lam]; rw [←Real.exp_add]; norm_num
  have large : 2<Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have pos : 0<q := eq ▸ inv_pos.2 (Real.exp_pos _)
  have small : q<1/2 := by rw [eq,←one_div]; exact one_div_lt_one_div_of_lt (by norm_num) large
  exact atomless_past_resampling_at_spacing exp_four_physical_group pos (by linarith)
    (L := 1) (by decide) (by rwa [pow_one])

/-- At exp(4), all prescribed phases share the same single sufficient
Haar height estimate. Hausdorff dimension is covered on unbounded
intervals too. -/
theorem exp_four_all_phases_of_haar_height (H : HeightOneForLaw (Real.exp 4) (Real.exp (-2))
    (physicalHaar (Real.exp 4))) (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph (Real.exp 4) (Real.exp (-2)) p I)=ENNReal.ofReal (3/2) ∧
    (Bornology.IsBounded I → ExactDimensional (graphMeasure (Real.exp 4) (Real.exp (-2)) p I) (3/2)) := by
  let b := Real.exp 4
  let lam := Real.exp (-2)
  have hb : 1<b := Real.one_lt_exp_iff.2 (by norm_num)
  have hs : b⁻¹<lam := by dsimp [b,lam]; rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hl : lam<1 := Real.exp_lt_one_iff.2 (by norm_num)
  have D : 2+Real.log lam/Real.log b =3/2 := by dsimp [lam,b]; rw [Real.log_exp,Real.log_exp]; norm_num
  have est : StationaryHeightOne b lam univ := by
    intro μ hμ
    have supp : ∀ᵐ z ∂(μ : Measure PhaseSpace), z ∈ orbitGroup b :=
      Eventually.of_forall (fun z => by rw [show orbitGroup b=⊤ from exp_four_physical_group]; trivial)
    rw [physicalHaar_unique b μ supp hμ.1.2]; exact H
  let V (j : ℤ) := p j.toNat
  have inc : (fun j => (V j : PhaseCircle)) ∈ (univ : Set PhaseSpace) := mem_univ _
  have sh : MapsTo phaseShift univ univ := mapsTo_univ _ _
  have tr (w : orbitGroup b) : MapsTo (fun z : PhaseSpace => z+w.val) univ univ := mapsTo_univ _ _
  constructor
  · simpa only [D,V,Int.toNat_natCast] using prescribed_phase_graph_dimension hb hs hl isClosed_univ sh tr est inc hi
  · intro hI
    simpa only [D,V,Int.toNat_natCast] using (sharp_graph_of_stationary_height hb hs hl isClosed_univ sh tr est inc hi hI).2

end Takagi
