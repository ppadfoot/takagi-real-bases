import Takagi.UniformSimplex

/-! A uniform determinant bound forces a whole child region away from every
affine line in the joint horizontal and slope plane. -/
noncomputable section
namespace Takagi
open Set

private lemma weighted_diff {u v w s t : ℝ} (hu : |u| ≤ s) (hv : |v| ≤ t) (hw : |w| ≤ t) :
    |u*(v-w)| ≤ s*(2*t) := by
  rw [abs_mul]
  have sub : |v-w| ≤ 2*t := by linarith [abs_sub v w]
  exact mul_le_mul hu sub (abs_nonneg _) ((abs_nonneg _).trans hu)

private lemma determinant_near_line {A B C x y z u v w L H δ : ℝ}
    (unit : |A|+|B|=1) (xy : |y-x| ≤ L) (xz : |z-x| ≤ L)
    (uv : |v-u| ≤ H) (uw : |w-u| ≤ H)
    (ex : |A*x+B*u+C| ≤ δ) (ey : |A*y+B*v+C| ≤ δ) (ez : |A*z+B*w+C| ≤ δ) :
    |(y-x)*(w-u)-(z-x)*(v-u)| ≤ 4*(L+H)*δ := by
  let D := (y-x)*(w-u)-(z-x)*(v-u)
  let X := A*x+B*u+C
  let Y := A*y+B*v+C
  let Z := A*z+B*w+C
  have hB : B*D = (y-x)*(Z-X)-(z-x)*(Y-X) := by dsimp [D,X,Y,Z]; ring
  have hA : A*D = (w-u)*(Y-X)-(v-u)*(Z-X) := by dsimp [D,X,Y,Z]; ring
  have b : |B| * |D| ≤ 4*L*δ := calc
    _ = |B*D| := (abs_mul ..).symm
    _ ≤ |(y-x)*(Z-X)|+|(z-x)*(Y-X)| := hB ▸ abs_sub _ _
    _ ≤ _ := by linarith [weighted_diff xy ez ex,weighted_diff xz ey ex]
  have a : |A| * |D| ≤ 4*H*δ := calc
    _ = |A*D| := (abs_mul ..).symm
    _ ≤ |(w-u)*(Y-X)|+|(v-u)*(Z-X)| := hA ▸ abs_sub _ _
    _ ≤ _ := by linarith [weighted_diff uw ey ex,weighted_diff uv ez ex]
  change |D| ≤ _
  calc
    _ = (|A|+|B|)*|D| := by rw [unit,one_mul]
    _ ≤ _ := by linarith [add_mul |A| |B| |D|]

/-- At fixed base, amplitude and window, every phase admits three child
intervals of one common radius. For each affine line, an entire one of the
three graph pieces escapes its normalized strip of a fixed positive width.
Both constants are independent of the phases and of the line. -/
theorem realSlopeSeries_line_escape {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    {a b : ℝ} (hab : a<b) :
    ∃ r > 0, ∃ δ > 0, ∀ U : ℕ → ℝ, ∃ p : SlopeTriple,
      (∀ z ∈ Metric.ball p r, z ∈ Ioo a b ×ˢ (Ioo a b ×ˢ Ioo a b) ∧
        r < slopeTriangleMargin z (tripleHeights (realSlopeSeries c q U) z)) ∧
      ∀ A B C : ℝ, |A|+|B|=1 →
        ∃ x ∈ ({p.1,p.2.1,p.2.2}:Set ℝ), ∀ t ∈ Metric.ball x r,
          δ < |A*t+B*realSlopeSeries c q U t+C| := by
  obtain ⟨r,hr,all⟩ := realSlopeSeries_uniform_triangle hc irr hq h1 hab
  let L := b-a
  let H := 2/(1-q)
  have LH : 0 < 4*(L+H) := by
    have hL : 0 < L := sub_pos.mpr hab
    have hH : 0 < H := div_pos (by norm_num) (sub_pos.mpr h1)
    positivity
  let δ := r/(4*(L+H))
  refine ⟨r,hr,δ,div_pos hr LH,?_⟩
  intro U
  obtain ⟨p,hp⟩ := all U
  refine ⟨p,hp,?_⟩
  intro A B C unit
  let F := realSlopeSeries c q U
  by_contra noEscape
  have bad (w : ℝ) (hw : w ∈ ({p.1,p.2.1,p.2.2}:Set ℝ)) :
      ∃ s ∈ Metric.ball w r, |A*s+B*F s+C| ≤ δ := by
    by_contra! h
    exact noEscape ⟨w,hw,h⟩
  obtain ⟨x,hx,ex⟩ := bad p.1 (by simp)
  obtain ⟨y,hy,ey⟩ := bad p.2.1 (by simp)
  obtain ⟨z,hz,ez⟩ := bad p.2.2 (by simp)
  have ball : (x,y,z) ∈ Metric.ball p r := by
    simpa [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using And.intro hx (And.intro hy hz)
  obtain ⟨⟨ix,iy,iz⟩,high⟩ := hp (x,y,z) ball
  have horiz {t s : ℝ} (ht : t ∈ Ioo a b) (hs : s ∈ Ioo a b) : |t-s| ≤ L :=
    abs_le.mpr ⟨by dsimp [L]; linarith [ht.1,hs.2],by dsimp [L]; linarith [ht.2,hs.1]⟩
  have vert (t s : ℝ) : |F t-F s| ≤ H := by
    calc
      _ ≤ |F t|+|F s| := abs_sub _ _
      _ ≤ 1/(1-q)+1/(1-q) := add_le_add (realSlopeSeries_abs_le hq.le h1 c U t)
        (realSlopeSeries_abs_le hq.le h1 c U s)
      _ = H := by unfold H; ring
  have low := determinant_near_line unit (horiz iy ix) (horiz iz ix) (vert y x) (vert z x) ex ey ez
  have width : 4*(L+H)*δ = r := by dsimp [δ]; field_simp [LH.ne']
  rw [width] at low
  simp only [slopeTriangleMargin,tripleHeights,lt_min_iff] at high
  exact (not_le_of_gt high.2.2.2) low

end Takagi
