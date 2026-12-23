import Research.SeparationBase

/-! Recovery from the limit of a chain and the degree-level diagonal argument. -/

set_option linter.hashCommand false

namespace EnumerationResearch.Separation
open Set

variable {T : Tables}

private theorem later_input {X : NSet} (hi : X.Infinite) (b : ℕ) :
    ∃ y ∈ X, b < y := by
  obtain ⟨y, hy, hout⟩ := hi.exists_not_mem_finset (Finset.range (b + 1))
  exact ⟨y, hy, Nat.lt_of_succ_le (not_lt.mp (fun h => hout (Finset.mem_range.mpr h)))⟩

theorem pair_safe (p : ℕ → Cond T) (hp : ∀ i j, i ≤ j → Ext (p i) (p j))
    {X : NSet} (hs : X ⊆ ⋃ i, (p i).G) : T.pairOp.eval X ⊆ ⋃ i, (p i).G := by
  intro n hn
  obtain ⟨x, hx, y, hy, hxy, ht⟩ := (T.pair_spec X n).mp hn
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨j, hyj⟩ := mem_iUnion.mp (hs hy)
  have hxm := (hp i (max i j) (le_max_left _ _)).pos hxi
  have hym := (hp j (max i j) (le_max_right _ _)).pos hyj
  exact mem_iUnion.mpr ⟨max i j, (p (max i j)).safe x hxm y hym hxy ht⟩

/-- If a pair computation misses a true label m, all promises on the
input omit m. Adjoining this one label therefore recovers the entire
limit by the very same pair operator. -/
theorem chain_advice (p : ℕ → Cond T) (hp : ∀ i j, i ≤ j → Ext (p i) (p j))
    (_hi : (⋃ i, (p i).G).Infinite) :
    ∀ X : NSet, X.Infinite → X ⊆ (⋃ i, (p i).G) →
      ∀ m ∈ (⋃ i, (p i).G), m ∉ T.pairOp.eval X →
        T.pairOp.eval (insert m X) = ⋃ i, (p i).G := by
  intro X hX hs m hm hmiss
  have hinsert : insert m X ⊆ ⋃ i, (p i).G := insert_subset hm hs
  refine Subset.antisymm (pair_safe p hp hinsert) ?_
  obtain ⟨i, hmi⟩ := mem_iUnion.mp hm
  have omitted (k : ℕ) (x : ℕ) (hx : x ∈ X) (hxk : x ∈ (p k).G) :
      m ∉ (p k).S x := by
    intro hsx
    obtain ⟨c, hc⟩ := (p k).fg.bddAbove
    obtain ⟨y, hy, hcy⟩ := later_input hX c
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hs hy)
    have hyg := (hp j (max k j) (le_max_right _ _)).pos hyj
    have hout : y ∉ (p k).G := fun h => (not_le.mpr hcy) (hc h)
    have ht := (hp k (max k j) (le_max_left _ _)).cover y hyg hout x hxk hsx
    exact hmiss ((T.pair_spec X m).mpr ⟨x, hx, y, hy, lt_of_le_of_lt (hc hxk) hcy, ht⟩)
  intro n hn
  obtain ⟨j, hnj⟩ := mem_iUnion.mp hn
  let k := max i j
  have hmk := (hp i k (le_max_left _ _)).pos hmi
  have hnk := (hp j k (le_max_right _ _)).pos hnj
  obtain ⟨c, hc⟩ := (p k).fg.bddAbove
  obtain ⟨y, hy, hcy⟩ := later_input hX c
  obtain ⟨l, hyl⟩ := mem_iUnion.mp (hs hy)
  have hyg := (hp l (max k l) (le_max_right _ _)).pos hyl
  have hout : y ∉ (p k).G := fun h => (not_le.mpr hcy) (hc h)
  have hr := (hp k (max k l) (le_max_left _ _)).rows y hyg hout m hmk
    (omitted _ y hy hyg)
  exact (T.pair_spec (insert m X) n).mpr
    ⟨m, mem_insert m X, y, mem_insert_of_mem _ hy, lt_of_le_of_lt (hc hmk) hcy, hr hnk⟩

theorem chain_intro (p : ℕ → Cond T) (hp : ∀ i j, i ≤ j → Ext (p i) (p j))
    (hi : (⋃ i, (p i).G).Infinite) : Introenumerable (⋃ i, (p i).G) := by
  refine ⟨hi, ?_⟩
  intro X hX hs
  by_cases heq : (⋃ i, (p i).G) ⊆ T.pairOp.eval X
  · exact ⟨T.pairOp, Subset.antisymm (pair_safe p hp hs) heq⟩
  obtain ⟨m, hm, hmiss⟩ := Set.not_subset.mp heq
  refine ⟨T.pairOp.augment [m], ?_⟩
  rw [EnumOp.eval_augment]
  have hset : {x | x ∈ [m]} ∪ X = insert m X := by ext x; simp
  rw [hset]
  exact chain_advice p hp hi X hX hs m hm hmiss

/-- Any uniformly introenumerable member of this degree would yield a
pair of enumeration operators violating the diagonal hypothesis. -/
theorem no_ui_of_diagonal {A : NSet}
    (hd : ∀ W J : EnumOp, (W.eval A).Infinite →
      ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval A ∧ J.eval Y ≠ A) :
    ∀ B : NSet, B ≤ₑ A → A ≤ₑ B → ¬ UniformlyIntroenumerable B := by
  rintro B ⟨W, hW⟩ ⟨V, hV⟩ ⟨hi, U, hU⟩
  obtain ⟨Y, hy, hsub, hne⟩ := hd W (V.compose U) (by rwa [hW])
  rw [hW] at hsub
  apply hne
  rw [EnumOp.eval_compose, hU Y hy hsub, hV]

#print axioms chain_advice
#print axioms chain_intro
#print axioms no_ui_of_diagonal

end EnumerationResearch.Separation
