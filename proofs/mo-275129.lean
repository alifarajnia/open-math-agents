import OMAStatements.S_mo_275129
import Mathlib

/-!
# A square tiling kills every alternating rational-bilinear area form

`Rect` is a half-open rectangle `(l, r] × (b, t]`, and `cover s x y` counts the rectangles of the
finite family `s` containing `(x, y)`. Two families with the same coverage function cover the same
region with the same multiplicities. If every rectangle of `S` is a square, then for any two
`ℚ`-linear functionals `a b : ℝ →ₗ[ℚ] ℝ` the alternating sum over `R` vanishes.

The proof cuts both families along the common grid of all `x`- and `y`-coordinates that occur.
This does not change the sum, since `ω` is bilinear and a rectangle's contribution is the sum of
the contributions of its grid cells; and on a single cell the coefficient of `ω (dx) (dy)` is
exactly the coverage count, which the hypothesis makes equal for `R` and `S`.
-/

namespace Mo275129

open OMA.S_mo_275129

/-! ## The alternating form -/

/-- The alternating `ℚ`-bilinear form `ω a b u v = a u * b v - b u * a v`. -/
noncomputable def omega (a b : ℝ →ₗ[ℚ] ℝ) (u v : ℝ) : ℝ := a u * b v - b u * a v

lemma omega_self (a b : ℝ →ₗ[ℚ] ℝ) (u : ℝ) : omega a b u u = 0 := by
  unfold omega
  ring

lemma omega_add_left (a b : ℝ →ₗ[ℚ] ℝ) (u₁ u₂ v : ℝ) :
    omega a b (u₁ + u₂) v = omega a b u₁ v + omega a b u₂ v := by
  unfold omega
  rw [map_add, map_add]
  ring

lemma omega_add_right (a b : ℝ →ₗ[ℚ] ℝ) (u v₁ v₂ : ℝ) :
    omega a b u (v₁ + v₂) = omega a b u v₁ + omega a b u v₂ := by
  unfold omega
  rw [map_add, map_add]
  ring

lemma omega_sum_left (a b : ℝ →ₗ[ℚ] ℝ) {ι : Type*} (t : Finset ι) (u : ι → ℝ) (v : ℝ) :
    omega a b (∑ i ∈ t, u i) v = ∑ i ∈ t, omega a b (u i) v := by
  unfold omega
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]

lemma omega_sum_right (a b : ℝ →ₗ[ℚ] ℝ) {ι : Type*} (t : Finset ι) (u : ℝ) (v : ι → ℝ) :
    omega a b u (∑ i ∈ t, v i) = ∑ i ∈ t, omega a b u (v i) := by
  unfold omega
  rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- The alternating sum attached to a family of rectangles. -/
noncomputable def area (a b : ℝ →ₗ[ℚ] ℝ) (s : Finset Rect) : ℝ :=
  ∑ c ∈ s, omega a b (c.r - c.l) (c.t - c.b)

/-- Every rectangle of `s` is a square, so its `ω`-contribution vanishes. -/
lemma area_eq_zero_of_squares (a b : ℝ →ₗ[ℚ] ℝ) (s : Finset Rect)
    (hs : ∀ c ∈ s, c.r - c.l = c.t - c.b) : area a b s = 0 := by
  unfold area
  refine Finset.sum_eq_zero (fun c hc => ?_)
  rw [hs c hc, omega_self]

/-! ## The grid -/

/-- The `i`-th point of the finite set `X`, in increasing order (junk above `X.card`). -/
noncomputable def gx (X : Finset ℝ) (i : ℕ) : ℝ :=
  if h : i < X.card then ((X.orderIsoOfFin rfl) ⟨i, h⟩ : ↥X) else 0

lemma gx_of_lt {X : Finset ℝ} {i : ℕ} (h : i < X.card) :
    gx X i = ((X.orderIsoOfFin rfl) ⟨i, h⟩ : ↥X) := dif_pos h

lemma gx_lt_iff {X : Finset ℝ} {i j : ℕ} (hi : i < X.card) (hj : j < X.card) :
    gx X i < gx X j ↔ i < j := by
  rw [gx_of_lt hi, gx_of_lt hj, Subtype.coe_lt_coe, (X.orderIsoOfFin rfl).lt_iff_lt]
  exact Fin.mk_lt_mk

lemma gx_le_iff {X : Finset ℝ} {i j : ℕ} (hi : i < X.card) (hj : j < X.card) :
    gx X i ≤ gx X j ↔ i ≤ j := by
  rw [gx_of_lt hi, gx_of_lt hj, Subtype.coe_le_coe, (X.orderIsoOfFin rfl).le_iff_le]
  exact Fin.mk_le_mk

lemma gx_mem {X : Finset ℝ} {i : ℕ} (h : i < X.card) : gx X i ∈ X := by
  rw [gx_of_lt h]
  exact ((X.orderIsoOfFin rfl) ⟨i, h⟩).2

/-- Every point of `X` is the `i`-th point for some index. -/
lemma exists_gx_eq {X : Finset ℝ} {u : ℝ} (hu : u ∈ X) : ∃ i, ∃ _h : i < X.card, gx X i = u := by
  obtain ⟨i, hi⟩ : ∃ i : Fin X.card, ((X.orderIsoOfFin rfl) i : ℝ) = u :=
    ⟨(X.orderIsoOfFin rfl).symm ⟨u, hu⟩, by simp⟩
  exact ⟨i.val, i.isLt, by rw [gx_of_lt i.isLt]; exact hi⟩

/-- A rectangle whose sides are grid points splits into consecutive grid cells. -/
lemma rect_width_sum {X : Finset ℝ} {c : Rect} (hl : c.l ∈ X) (hr : c.r ∈ X) :
    ∃ ai bi : ℕ, ai < X.card ∧ bi < X.card ∧ gx X ai = c.l ∧ gx X bi = c.r ∧
      c.r - c.l = ∑ i ∈ Finset.Ico ai bi, (gx X (i + 1) - gx X i) := by
  obtain ⟨ai, hai, hai'⟩ := exists_gx_eq hl
  obtain ⟨bi, hbi, hbi'⟩ := exists_gx_eq hr
  have hle : ai ≤ bi := by
    rw [← gx_le_iff hai hbi, hai', hbi']
    exact le_of_lt c.lr
  exact ⟨ai, bi, hai, hbi, hai', hbi', by rw [Finset.sum_Ico_sub (gx X) hle, hbi', hai']⟩

/-- Expanding `ω` of a rectangle over its grid cells. -/
lemma omega_rect_eq (a b : ℝ →ₗ[ℚ] ℝ) {X Y : Finset ℝ} {c : Rect} {ai bi aj bj : ℕ}
    (h1 : gx X ai = c.l) (h2 : gx X bi = c.r) (h3 : gx Y aj = c.b) (h4 : gx Y bj = c.t)
    (hij : ai ≤ bi) (hjk : aj ≤ bj) :
    omega a b (c.r - c.l) (c.t - c.b) =
      ∑ i ∈ Finset.Ico ai bi, ∑ j ∈ Finset.Ico aj bj,
        omega a b (gx X (i + 1) - gx X i) (gx Y (j + 1) - gx Y j) := by
  rw [← h1, ← h2, ← h3, ← h4, ← Finset.sum_Ico_sub (gx X) hij,
    ← Finset.sum_Ico_sub (gx Y) hjk, omega_sum_left]
  simp only [omega_sum_right]

/-- Index of the point `u` in the grid `X` (junk outside `X`). -/
noncomputable def ix (X : Finset ℝ) (u : ℝ) : ℕ :=
  if h : u ∈ X then Classical.choose (exists_gx_eq h) else 0

lemma ix_lt {X : Finset ℝ} {u : ℝ} (hu : u ∈ X) : ix X u < X.card := by
  rw [ix, dif_pos hu]
  exact (Classical.choose_spec (exists_gx_eq hu)).choose

lemma gx_ix {X : Finset ℝ} {u : ℝ} (hu : u ∈ X) : gx X (ix X u) = u := by
  rw [ix, dif_pos hu]
  exact (Classical.choose_spec (exists_gx_eq hu)).choose_spec

lemma ix_le_iff {X : Finset ℝ} {u : ℝ} (hu : u ∈ X) {i : ℕ} (hi : i < X.card) :
    ix X u ≤ i ↔ u ≤ gx X i := by
  rw [← gx_le_iff (ix_lt hu) hi, gx_ix hu]

lemma lt_ix_iff {X : Finset ℝ} {u : ℝ} (hu : u ∈ X) {i : ℕ} (hi : i < X.card) :
    i < ix X u ↔ gx X i < u := by
  rw [← gx_lt_iff hi (ix_lt hu), gx_ix hu]

/-- A grid point below the right end of a cell is at or below its left end. -/
lemma lt_gx_succ_iff {X : Finset ℝ} {u : ℝ} (hu : u ∈ X) {i : ℕ} (hi : i + 1 < X.card) :
    u < gx X (i + 1) ↔ u ≤ gx X i := by
  have hk := ix_lt hu
  have hi' : i < X.card := by omega
  have hstep : gx X i < gx X (i + 1) := (gx_lt_iff hi' hi).mpr (by omega)
  constructor
  · intro h
    rw [← gx_ix hu] at h ⊢
    have : ix X u < i + 1 := (gx_lt_iff hk hi).mp h
    exact (gx_le_iff hk hi').mpr (by omega)
  · intro h
    rw [← gx_ix hu] at h ⊢
    exact lt_of_le_of_lt h hstep

/-- A point at or below the left end of a cell is below its right end. -/
lemma gx_le_iff_lt {X : Finset ℝ} {u : ℝ} (hu : u ∈ X) {i : ℕ} (hi : i + 1 < X.card) :
    gx X (i + 1) ≤ u ↔ gx X i < u := by
  have hk := ix_lt hu
  have hi' : i < X.card := by omega
  have hstep : gx X i < gx X (i + 1) := (gx_lt_iff hi' hi).mpr (by omega)
  constructor
  · intro h
    exact lt_of_lt_of_le hstep h
  · intro h
    rw [← gx_ix hu] at h ⊢
    have : i < ix X u := (gx_lt_iff hi' hk).mp h
    exact (gx_le_iff hi hk).mpr (by omega)

/-- The rectangles of `T` whose grid block contains the cell `(i, j)`. -/
noncomputable def block (T : Finset Rect) (X Y : Finset ℝ) (i j : ℕ) : Finset Rect := by
  classical
  exact T.filter (fun c => ix X c.l ≤ i ∧ i < ix X c.r ∧ ix Y c.b ≤ j ∧ j < ix Y c.t)

/-- On a non-degenerate cell, the rectangles whose grid block contains the cell are exactly the
rectangles containing the cell's upper corner point, as counted by `cover`. -/
lemma block_card_eq_cover {X Y : Finset ℝ} (T : Finset Rect)
    (hXl : ∀ c ∈ T, c.l ∈ X) (hXr : ∀ c ∈ T, c.r ∈ X)
    (hYb : ∀ c ∈ T, c.b ∈ Y) (hYt : ∀ c ∈ T, c.t ∈ Y)
    {i j : ℕ} (hi : i + 1 < X.card) (hj : j + 1 < Y.card) :
    (block T X Y i j).card = cover T (gx X (i + 1)) (gx Y (j + 1)) := by
  classical
  have hb : block T X Y i j
      = T.filter (fun c => ix X c.l ≤ i ∧ i < ix X c.r ∧ ix Y c.b ≤ j ∧ j < ix Y c.t) := rfl
  have hc : cover T (gx X (i + 1)) (gx Y (j + 1))
      = (T.filter (fun c => c.contains (gx X (i + 1)) (gx Y (j + 1)))).card := rfl
  rw [hb, hc]
  congr 1
  refine Finset.filter_congr (fun c hc' => ?_)
  have hi' : i < X.card := by omega
  have hj' : j < Y.card := by omega
  show (ix X c.l ≤ i ∧ i < ix X c.r ∧ ix Y c.b ≤ j ∧ j < ix Y c.t) ↔
    (c.l < gx X (i + 1) ∧ gx X (i + 1) ≤ c.r ∧ c.b < gx Y (j + 1) ∧ gx Y (j + 1) ≤ c.t)
  rw [ix_le_iff (hXl c hc') hi', lt_ix_iff (hXr c hc') hi',
    ix_le_iff (hYb c hc') hj', lt_ix_iff (hYt c hc') hj',
    lt_gx_succ_iff (hXl c hc') hi, gx_le_iff_lt (hXr c hc') hi,
    lt_gx_succ_iff (hYb c hc') hj, gx_le_iff_lt (hYt c hc') hj]

/-- A sum over `Ico a b` written as a sum over `range n` with an indicator. -/
lemma sum_Ico_as_range {n a b : ℕ} (hb : b ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico a b, f i = ∑ i ∈ Finset.range n, if i ∈ Finset.Ico a b then f i else 0 := by
  have hset : Finset.Ico a b = (Finset.range n).filter (fun i => i ∈ Finset.Ico a b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    omega
  conv_lhs => rw [hset, Finset.sum_filter]

/-- The `ω`-contribution of a rectangle, expanded into a double sum over the cells of the grid
`(X, Y)`, with an indicator picking out the rectangle's own block of cells. -/
lemma omega_rect_eq_range (a b : ℝ →ₗ[ℚ] ℝ) {X Y : Finset ℝ} {c : Rect}
    (hl : c.l ∈ X) (hr : c.r ∈ X) (hb : c.b ∈ Y) (ht : c.t ∈ Y) :
    omega a b (c.r - c.l) (c.t - c.b) =
      ∑ i ∈ Finset.range (X.card - 1), ∑ j ∈ Finset.range (Y.card - 1),
        if (i ∈ Finset.Ico (ix X c.l) (ix X c.r) ∧ j ∈ Finset.Ico (ix Y c.b) (ix Y c.t))
          then omega a b (gx X (i + 1) - gx X i) (gx Y (j + 1) - gx Y j) else 0 := by
  classical
  have hxl := ix_lt hl
  have hxr := ix_lt hr
  have hyl := ix_lt hb
  have hyr := ix_lt ht
  have hle1 : ix X c.l ≤ ix X c.r := by
    rw [← gx_le_iff hxl hxr, gx_ix hl, gx_ix hr]
    exact le_of_lt c.lr
  have hle2 : ix Y c.b ≤ ix Y c.t := by
    rw [← gx_le_iff hyl hyr, gx_ix hb, gx_ix ht]
    exact le_of_lt c.bt
  rw [omega_rect_eq a b (gx_ix hl) (gx_ix hr) (gx_ix hb) (gx_ix ht) hle1 hle2,
    sum_Ico_as_range (n := X.card - 1) (a := ix X c.l) (b := ix X c.r) (by omega)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hp : i ∈ Finset.Ico (ix X c.l) (ix X c.r)
  · rw [if_pos hp]
    simp only [hp, true_and]
    rw [← sum_Ico_as_range (n := Y.card - 1) (a := ix Y c.b) (b := ix Y c.t) (by omega)]
  · rw [if_neg hp]
    simp only [hp, false_and, if_false, Finset.sum_const_zero]

/-- `area` as a sum over the cells of the grid, weighted by how many rectangles of `T` cover each
cell. -/
lemma area_eq_cell_sum (a b : ℝ →ₗ[ℚ] ℝ) (T : Finset Rect) {X Y : Finset ℝ}
    (hXl : ∀ c ∈ T, c.l ∈ X) (hXr : ∀ c ∈ T, c.r ∈ X)
    (hYb : ∀ c ∈ T, c.b ∈ Y) (hYt : ∀ c ∈ T, c.t ∈ Y) :
    area a b T = ∑ i ∈ Finset.range (X.card - 1), ∑ j ∈ Finset.range (Y.card - 1),
      omega a b (gx X (i + 1) - gx X i) (gx Y (j + 1) - gx Y j) *
        ((block T X Y i j).card : ℝ) := by
  classical
  have h1 : area a b T =
      ∑ c ∈ T, ∑ i ∈ Finset.range (X.card - 1), ∑ j ∈ Finset.range (Y.card - 1),
        (if (i ∈ Finset.Ico (ix X c.l) (ix X c.r) ∧ j ∈ Finset.Ico (ix Y c.b) (ix Y c.t))
          then omega a b (gx X (i + 1) - gx X i) (gx Y (j + 1) - gx Y j) else 0) := by
    unfold area
    refine Finset.sum_congr rfl (fun c hc => ?_)
    exact omega_rect_eq_range a b (hXl c hc) (hXr c hc) (hYb c hc) (hYt c hc)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hblock : block T X Y i j = T.filter (fun c =>
      i ∈ Finset.Ico (ix X c.l) (ix X c.r) ∧ j ∈ Finset.Ico (ix Y c.b) (ix Y c.t)) := by
    have hb0 : block T X Y i j = T.filter (fun c =>
        ix X c.l ≤ i ∧ i < ix X c.r ∧ ix Y c.b ≤ j ∧ j < ix Y c.t) := rfl
    rw [hb0]
    refine Finset.filter_congr (fun c _ => ?_)
    simp only [Finset.mem_Ico]
    tauto
  rw [← Finset.sum_filter, ← hblock, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The grid of all `x`-coordinates occurring in `R` and `S`. -/
noncomputable def xpts (R S : Finset Rect) : Finset ℝ :=
  (R.image Rect.l ∪ R.image Rect.r) ∪ (S.image Rect.l ∪ S.image Rect.r)

/-- The grid of all `y`-coordinates occurring in `R` and `S`. -/
noncomputable def ypts (R S : Finset Rect) : Finset ℝ :=
  (R.image Rect.b ∪ R.image Rect.t) ∪ (S.image Rect.b ∪ S.image Rect.t)

lemma xpts_mem_left {R S : Finset Rect} {c : Rect} (hc : c ∈ R) :
    c.l ∈ xpts R S ∧ c.r ∈ xpts R S := by
  constructor
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem Rect.l hc))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem Rect.r hc))

lemma xpts_mem_right {R S : Finset Rect} {c : Rect} (hc : c ∈ S) :
    c.l ∈ xpts R S ∧ c.r ∈ xpts R S := by
  constructor
  · exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem Rect.l hc))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem Rect.r hc))

lemma ypts_mem_left {R S : Finset Rect} {c : Rect} (hc : c ∈ R) :
    c.b ∈ ypts R S ∧ c.t ∈ ypts R S := by
  constructor
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem Rect.b hc))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem Rect.t hc))

lemma ypts_mem_right {R S : Finset Rect} {c : Rect} (hc : c ∈ S) :
    c.b ∈ ypts R S ∧ c.t ∈ ypts R S := by
  constructor
  · exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem Rect.b hc))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem Rect.t hc))

/-- Equal coverage by a family of squares forces every alternating area form to vanish. -/
lemma area_eq_of_cover_eq (a b : ℝ →ₗ[ℚ] ℝ) (R S : Finset Rect)
    (h : ∀ x y, cover R x y = cover S x y) : area a b R = area a b S := by
  classical
  have hRl : ∀ c ∈ R, c.l ∈ xpts R S := fun c hc => (xpts_mem_left hc).1
  have hRr : ∀ c ∈ R, c.r ∈ xpts R S := fun c hc => (xpts_mem_left hc).2
  have hRb : ∀ c ∈ R, c.b ∈ ypts R S := fun c hc => (ypts_mem_left hc).1
  have hRt : ∀ c ∈ R, c.t ∈ ypts R S := fun c hc => (ypts_mem_left hc).2
  have hSl : ∀ c ∈ S, c.l ∈ xpts R S := fun c hc => (xpts_mem_right hc).1
  have hSr : ∀ c ∈ S, c.r ∈ xpts R S := fun c hc => (xpts_mem_right hc).2
  have hSb : ∀ c ∈ S, c.b ∈ ypts R S := fun c hc => (ypts_mem_right hc).1
  have hSt : ∀ c ∈ S, c.t ∈ ypts R S := fun c hc => (ypts_mem_right hc).2
  rw [area_eq_cell_sum a b R hRl hRr hRb hRt, area_eq_cell_sum a b S hSl hSr hSb hSt]
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  have hi1 : i + 1 < (xpts R S).card := by
    have := Finset.mem_range.mp hi
    omega
  have hj1 : j + 1 < (ypts R S).card := by
    have := Finset.mem_range.mp hj
    omega
  rw [block_card_eq_cover R hRl hRr hRb hRt hi1 hj1,
    block_card_eq_cover S hSl hSr hSb hSt hi1 hj1, h]

end Mo275129
open Mo275129 in
theorem OMA.solution : type_of% @OMA.S_mo_275129.main := by
  intro R S h hs a b
  have hzero : area a b R = 0 := by
    rw [area_eq_of_cover_eq a b R S h]
    exact area_eq_zero_of_squares a b S hs
  exact hzero
