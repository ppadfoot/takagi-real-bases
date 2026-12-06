import Takagi.GoodScales
import Takagi.PhaseAverages

/-! Endpoints of the actual scale window, including integer ties. Index the
dyadic observation scale by K=k+1 so that K is always positive. -/
noncomputable section
namespace Takagi
open Filter Set
open scoped Topology

def windowStart (A : ℝ) (k : ℕ) := ⌊(k:ℝ)/A⌋₊+1
def windowStop (B : ℝ) (k : ℕ) := ⌊((k:ℝ)+1)/B⌋₊+1

/-- At scale K=k+1 the ceiling in the horizontal mesh makes the left
inequality strict before rounding. The vertical inequality includes ties. -/
theorem mem_physical_window {A B : ℝ} (hA : 0<A) (hB : 0<B) (k n : ℕ) :
    n ∈ Finset.Ico (windowStart A k) (windowStop B k) ↔
      k+1 ≤ ⌈(n:ℝ)*A⌉₊ ∧ (n:ℝ)*B ≤ k+1 := by
  rw [Finset.mem_Ico,Nat.add_one_le_ceil_iff]
  change ⌊(k:ℝ)/A⌋₊+1 ≤ n ∧ n < ⌊((k:ℝ)+1)/B⌋₊+1 ↔ _
  rw [Nat.succ_le_iff,Nat.lt_succ_iff,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity)]
  exact and_congr (div_lt_iff₀ hA) (le_div_iff₀ hB)

private lemma rounded_rate {a t : ℝ} (ha : 0<a) (ht : 0≤t) :
    Tendsto (fun k : ℕ => ((⌊((k:ℝ)+t)/a⌋₊+1:ℕ):ℝ)/(k:ℝ)) atTop (𝓝 (1/a)) := by
  have inv := tendsto_natCast_atTop_atTop (R := ℝ)
  have upper := (tendsto_const_nhds (x := 1/a) (f := atTop (α := ℕ))).add
    (inv.const_div_atTop (t/a+1))
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have pos : 0<(k:ℝ) := by exact_mod_cast hk
    have H := Nat.lt_floor_add_one (((k:ℝ)+t)/a)
    push_cast; apply (le_div_iff₀ pos).2
    rw [add_div] at H ⊢
    linarith [div_nonneg ht ha.le,show 1/a*(k:ℝ) = k/a by ring]
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have pos : 0<(k:ℝ) := by exact_mod_cast hk
    have H := Nat.floor_le (show 0≤((k:ℝ)+t)/a by positivity)
    push_cast
    apply (div_le_iff₀ pos).2
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    rw [add_div] at H ⊢; linarith [show 1/a*(k:ℝ)=k/a by ring]

private lemma rate_top {w : ℕ → ℕ} {a : ℝ} (pos : 0<a)
    (rate : Tendsto (fun k => (w k:ℝ)/(k:ℝ)) atTop (𝓝 a)) : Tendsto w atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).1
  apply ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos pos rate).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  change (k:ℝ)*((w k:ℝ)/k) = _
  field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne']

/-- At these exact endpoints the window length grows with rate 1/B−1/A;
both endpoint-to-length ratios have the limits required by the physical
phase comparison theorem. -/
theorem physical_window_rates {A B : ℝ} (hB : 0<B) (hBA : B<A) :
    let l := windowStart A
    let r := windowStop B
    let D := 1/B-1/A
    Tendsto l atTop atTop ∧ Tendsto r atTop atTop ∧
    (∀ᶠ k in atTop, l k<r k) ∧ Tendsto (fun k => r k-l k) atTop atTop ∧
    Tendsto (fun k => ((r k-l k:ℕ):ℝ)/(k:ℝ)) atTop (𝓝 D) ∧
    Tendsto (fun k => (l k:ℝ)/((r k-l k:ℕ):ℝ)) atTop (𝓝 ((1/A)/D)) ∧
    Tendsto (fun k => (r k:ℝ)/((r k-l k:ℕ):ℝ)) atTop (𝓝 ((1/B)/D)) := by
  let l := windowStart A
  let r := windowStop B
  have hA := hB.trans hBA
  have L : Tendsto (fun k => (l k:ℝ)/(k:ℝ)) atTop (𝓝 (1/A)) := by
    simpa [l,windowStart] using rounded_rate hA (le_refl (0:ℝ))
  have R : Tendsto (fun k => (r k:ℝ)/(k:ℝ)) atTop (𝓝 (1/B)) := rounded_rate hB zero_le_one
  have sep := one_div_lt_one_div_of_lt hB hBA
  have order : ∀ᶠ k in atTop, l k < r k := by
    filter_upwards [L.eventually_lt R sep,eventually_gt_atTop 0] with k hk pos
    exact_mod_cast (div_lt_div_iff_of_pos_right (show 0<(k:ℝ) by exact_mod_cast pos)).1 hk
  have width : Tendsto (fun k => ((r k-l k:ℕ):ℝ)/(k:ℝ)) atTop (𝓝 (1/B-1/A)) := by
    apply (R.sub L).congr'
    filter_upwards [order] with k lt
    rw [Nat.cast_sub lt.le,sub_div]
  have ratio (w : ℕ → ℕ) (k : ℕ) (hk : k≠0) :
      ((w k:ℝ)/(k:ℝ))/(((r k-l k:ℕ):ℝ)/(k:ℝ)) = (w k:ℝ)/((r k-l k:ℕ):ℝ) := by
    rw [div_div_div_cancel_right₀ (by exact_mod_cast hk : (k:ℝ)≠0)]
  have pos := sub_pos.mpr sep
  exact ⟨rate_top (by positivity) L,rate_top (by positivity) R,order,rate_top pos width,width,
    (L.div width pos.ne').congr' ((eventually_gt_atTop 0).mono (fun k hk => ratio l k hk.ne')),
    (R.div width pos.ne').congr' ((eventually_gt_atTop 0).mono (fun k hk => ratio r k hk.ne'))⟩

end Takagi
