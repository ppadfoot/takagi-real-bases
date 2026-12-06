import Takagi.KinkPlacement

/-! The real Cantor construction's child selection, with one common depth
for every phase and every normalized parent. -/
noncomputable section
namespace Takagi
open Set Filter

/-- At every sufficiently fine block depth, each phase admits three closed
child intervals of the prescribed radius. All previous kink lattices are
avoided. Every choice of one point per child gives separated heights and
a determinant bounded away from zero. For each affine line, the graph over
one whole child escapes its strip. -/
theorem real_direction_children_with_placement {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1) :
    ∃ κ > 0, (∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (x : ℝ), ∃ y : ℝ,
      Metric.closedBall y (κ*|c|^n) ⊆ Metric.ball x e ∧
      ∀ i<n, Disjoint (Metric.closedBall y (κ*|c|^n)) (kinkLattice c (U i) i)) ∧ ∃ r > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ U : ℕ → ℝ, ∃ d : Fin 3 → ℝ,
      let I := fun j => Metric.closedBall (d j) (κ*|c|^n)
      (∀ j, I j ⊆ Ioo (-κ) κ ∧ ∀ i<n, Disjoint (I j) (kinkLattice c (U i) i)) ∧
      (∀ x ∈ I 0, ∀ y ∈ I 1, ∀ z ∈ I 2,
        r < slopeTriangleMargin (x,y,z) (tripleHeights (realSlopeSeries c q U) (x,y,z))) ∧
      ∀ A B C : ℝ, |A|+|B|=1 → ∃ j, ∀ t ∈ I j,
        δ < |A*t+B*realSlopeSeries c q U t+C| := by
  classical
  have nz : c ≠ 0 := by intro e; simpa [e] using irr 1 (by decide)
  obtain ⟨κ,hκ,place⟩ := real_kink_free_placement nz hc
  obtain ⟨r,hr,δ,hδ,esc⟩ := realSlopeSeries_line_escape hc irr hq h1 (show -κ<κ by linarith)
  refine ⟨κ,hκ,place,r,hr,δ,hδ,?_⟩
  filter_upwards [place r hr] with n deep
  intro U
  obtain ⟨p,hp,line⟩ := esc U
  let centers : Fin 3 → ℝ := ![p.1,p.2.1,p.2.2]
  choose d inc clear using fun j : Fin 3 => deep U (centers j)
  let I := fun j => Metric.closedBall (d j) (κ*|c|^n)
  have region {x y z : ℝ} (hx : x ∈ I 0) (hy : y ∈ I 1) (hz : z ∈ I 2) :
      (x,y,z) ∈ Metric.ball p r := by
    simpa [Metric.mem_ball,Prod.dist_eq,max_lt_iff,centers] using
      And.intro (inc 0 hx) (And.intro (inc 1 hy) (inc 2 hz))
  have own (j : Fin 3) : d j ∈ I j := Metric.mem_closedBall_self (mul_nonneg hκ.le (pow_nonneg (abs_nonneg c) n))
  refine ⟨d,fun j => ⟨?_,clear j⟩,fun x hx y hy z hz => (hp _ (region hx hy hz)).2,?_⟩
  · intro t ht
    fin_cases j
    · exact (hp _ (region ht (own 1) (own 2))).1.1
    · exact (hp _ (region (own 0) ht (own 2))).1.2.1
    · exact (hp _ (region (own 0) (own 1) ht)).1.2.2
  · intro A B C norm
    obtain ⟨x,hx,miss⟩ := line A B C norm
    have idx : ∃ j : Fin 3, centers j = x := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with e | e | e
      · exact ⟨0,e.symm⟩
      · exact ⟨1,e.symm⟩
      · exact ⟨2,e.symm⟩
    obtain ⟨j,rfl⟩ := idx
    exact ⟨j,fun t ht => miss t (inc j ht)⟩

theorem real_direction_children {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1) :
    ∃ κ > 0, ∃ r > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ U : ℕ → ℝ, ∃ d : Fin 3 → ℝ,
      let I := fun j => Metric.closedBall (d j) (κ*|c|^n)
      (∀ j, I j ⊆ Ioo (-κ) κ ∧ ∀ i<n, Disjoint (I j) (kinkLattice c (U i) i)) ∧
      (∀ x ∈ I 0, ∀ y ∈ I 1, ∀ z ∈ I 2,
        r < slopeTriangleMargin (x,y,z) (tripleHeights (realSlopeSeries c q U) (x,y,z))) ∧
      ∀ A B C : ℝ, |A|+|B|=1 → ∃ j, ∀ t ∈ I j,
        δ < |A*t+B*realSlopeSeries c q U t+C| := by
  obtain ⟨κ,hκ,_,h⟩ := real_direction_children_with_placement hc irr hq h1
  exact ⟨κ,hκ,h⟩

end Takagi
