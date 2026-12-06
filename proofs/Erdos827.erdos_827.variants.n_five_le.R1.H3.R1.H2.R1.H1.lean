import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H2.R1
-- Credit: alifarajnia
-- Reused code: the radius coloring tool (two_distances, radius_unique_at_insert,
-- three_insert_impossible, radius_unique, exists_radius) is taken from the merged
-- proofs/Erdos827.erdos_827.variants.n_five_le.R1.H1.lean by @ivillar, which credits
-- @Genbox (PR #1550).

/-!
Rainbow five-set from seven disjoint radius-`r` pairs.

The link graph of radius-`r` pairs at `a` has maximum degree two (the chord bound), is
triangle-free by hypothesis, and contains a matching of seven disjoint pairs. We show a
rainbow five-set exists: assume not, so every five-set of `X` carries two triples with
equal circumradius, and derive a contradiction from the matching structure.
-/

open Erdos827 EuclideanGeometry Finset

namespace OMA.LeafH1Tool

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')


/-- The packaged radius tool: a circumradius function on triples of `X`, unique per triple,
with at most two same-radius completions of any chord. -/
theorem color_tool (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) :
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T)) ∧
      (∀ T ⊆ X, T.card = 3 → ∀ s, c T = s ↔ OnCircleOfRadius T s) ∧
      ∀ B ⊆ X, B.card = 2 → ∀ s, ((X \ B).filter (fun z => c (insert z B) = s)).card ≤ 2 := by
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ s, OnCircleOfRadius T s then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius gp.1 hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, hc, ?_, ?_⟩
  · intro T hT h3 s
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hs
      exact radius_unique h3 (hc T hT h3) hs
  · intro B hB h2 s
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible gp.2 hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz

/-- Four distinct points of `X` on one circle of radius `r` contradict `NoFourConcyclic`. -/
private theorem four_cospherical_impossible {X : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) {a b c x o : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hx : x ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hao : dist a o = r) (hbo : dist b o = r) (hco : dist c o = r) (hxo : dist x o = r) :
    False := by
  have h1 : a ∉ ({b, c, x} : Finset ℝ²) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac, fun h => hxa h.symm⟩
  have h2 : b ∉ ({c, x} : Finset ℝ²) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbc, fun h => hxb h.symm⟩
  have h3 : c ∉ ({x} : Finset ℝ²) := by
    simp only [Finset.mem_singleton]
    exact fun h => hxc h.symm
  have hcard : ({a, b, c, x} : Finset ℝ²).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3]
    simp
  refine hX (↑({a, b, c, x} : Finset ℝ²) : Set ℝ²) ?_ ?_ ⟨o, r, ?_⟩
  · intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [ha, hb, hc, hx]
  · rw [Set.ncard_coe_finset]
    exact hcard
  · intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [hao, hbo, hco, hxo]

/-- The circle through three points `a, b, c` of `X` carries no fourth point of `X`. -/
private theorem on_circle_eq_triple {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    {a b c : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {o : ℝ²} {r : ℝ}
    (hao : dist a o = r) (hbo : dist b o = r) (hco : dist c o = r)
    {x : ℝ²} (hx : x ∈ X) (hxo : dist x o = r) : x = a ∨ x = b ∨ x = c := by
  by_contra h
  rw [not_or, not_or] at h
  exact four_cospherical_impossible hX ha hb hc hx hab hac hbc h.1 h.2.1 h.2.2 hao hbo hco hxo

/-- A radius function that is injective on the ten triples of a five-set witnesses that the
five-set has pairwise distinct circumradii. -/
theorem hasDistinctCircumradii_of_injective {X Y : Finset ℝ²} (hYX : Y ⊆ X)
    {c : Finset ℝ² → ℝ}
    (hiff : ∀ T ⊆ X, T.card = 3 → ∀ s, c T = s ↔ OnCircleOfRadius T s)
    (hinj : ∀ T ⊆ Y, ∀ T' ⊆ Y, T.card = 3 → T'.card = 3 → c T = c T' → T = T') :
    HasDistinctCircumradii Y := by
  intro T hT T' hT' h3 h3' hne r hOn hOn'
  have e1 : c T = r := (hiff T (hT.trans hYX) h3 r).mpr hOn
  have e2 : c T' = r := (hiff T' (hT'.trans hYX) h3' r).mpr hOn'
  exact hne (hinj T hT T' hT' h3 h3' (e1.trans e2.symm))

end OMA.LeafH1Tool

open Erdos827 EuclideanGeometry Finset OMA.LeafH1Tool in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H2_R1.H1 := by
  intro X h37 gp a ha r F h13 hfree hM
  classical
  -- the radius coloring tool
  obtain ⟨c, hcov, hiff, hbound⟩ := color_tool X gp
  obtain ⟨M, hMF, hM7, hMdisj⟩ := hM
  sorry
