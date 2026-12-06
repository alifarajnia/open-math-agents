import OMAStatements.S_arxiv_2208_11795

-- Problem: Harmonic balls in Liouville quantum gravity
-- Lemma 9.4: two regular open sets whose symmetric difference is null coincide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV hUV hVU
  have key : ∀ A B : Set X, IsOpen A → interior (closure B) = B → μ (A \ B) = 0 → A ⊆ B := by
    intro A B hA hB hz
    have hsub : A ⊆ closure B := by
      by_contra hcon
      rw [Set.not_subset] at hcon
      obtain ⟨y, hyA, hyc⟩ := hcon
      have hopen : IsOpen (A \ closure B) := hA.sdiff isClosed_closure
      have hne : (A \ closure B).Nonempty := ⟨y, hyA, hyc⟩
      have hpos : 0 < μ (A \ closure B) := hopen.measure_pos μ hne
      have hzero : μ (A \ closure B) = 0 := by
        refine MeasureTheory.measure_mono_null ?_ hz
        intro z hz'
        exact ⟨hz'.1, fun h => hz'.2 (subset_closure h)⟩
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    have hinner : A ⊆ interior (closure B) := interior_maximal hsub hA
    rwa [hB] at hinner
  exact Set.Subset.antisymm (key U V (hU ▸ isOpen_interior) hV hUV)
    (key V U (hV ▸ isOpen_interior) hU hVU)
