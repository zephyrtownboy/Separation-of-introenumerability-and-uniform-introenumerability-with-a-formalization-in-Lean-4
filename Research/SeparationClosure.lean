import Research.Separation

/-! Consequences of one-parameter recovery and the diagonal property.
The third iterate stabilizes on every infinite subset of the separating set.
Proper fixed points form an infinite almost disjoint family. -/

set_option linter.hashCommand false

namespace EnumerationResearch
open Set

/-- The four conclusions of the one-parameter separation theorem. -/
structure AdviceWitness (A : NSet) (Θ : EnumOp) : Prop where
  introenum : Introenumerable A
  safe : Θ.eval A ⊆ A
  advice : ∀ X : NSet, X.Infinite → X ⊆ A →
    ∀ m ∈ A, m ∉ Θ.eval X → Θ.eval (insert m X) = A
  diagonal : ∀ W J : EnumOp, (W.eval A).Infinite →
    ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval A ∧ J.eval Y ≠ A

theorem advice_witness_exists : ∃ (A : NSet) (Θ : EnumOp), AdviceWitness A Θ := by
  obtain ⟨A, Θ, hi, hs, ha, hd⟩ := separation_with_one_parameter
  exact ⟨A, Θ, hi, hs, ha, hd⟩

/-- An infinite proper subset of A fixed by Θ. -/
structure ProperFixed (A : NSet) (Θ : EnumOp) (B : NSet) : Prop where
  inf : B.Infinite
  sub : B ⊆ A
  ne : B ≠ A
  fixed : Θ.eval B = B

namespace AdviceWitness
variable {A X B C : NSet} {Θ : EnumOp} (h : AdviceWitness A Θ)


theorem preserves (hx : X ⊆ A) : Θ.eval X ⊆ A :=
  (Θ.monotone hx).trans h.safe

/-- A missing input element could be adjoined without changing the input. -/
theorem extensive (hi : X.Infinite) (hx : X ⊆ A) : X ⊆ Θ.eval X := by
  intro m hm
  by_contra hmiss
  have he := h.advice X hi hx m (hx hm) hmiss
  rw [insert_eq_of_mem hm] at he
  exact hmiss (he.symm ▸ hx hm)

theorem fixed_top : Θ.eval A = A :=
  Subset.antisymm h.safe (h.extensive h.introenum.1 Subset.rfl)

/-- Any new element at the second step supplies the missing parameter
for the original input, so the third step gives all of A. -/
theorem third_of_new (hi : X.Infinite) (hx : X ⊆ A) {m : ℕ}
    (hm : m ∈ Θ.eval (Θ.eval X)) (hn : m ∉ Θ.eval X) :
    Θ.eval (Θ.eval (Θ.eval X)) = A := by
  have hs := h.extensive hi hx
  have hsub := h.preserves (h.preserves hx)
  refine Subset.antisymm (h.preserves hsub) ?_
  have he := h.advice X hi hx m (hsub hm) hn
  exact he ▸ Θ.monotone (insert_subset hm (hs.trans (Θ.monotone hs)))

theorem third_dichotomy (hi : X.Infinite) (hx : X ⊆ A) :
    Θ.eval (Θ.eval (Θ.eval X)) = A ∨
      (ProperFixed A Θ (Θ.eval X) ∧ Θ.eval (Θ.eval (Θ.eval X)) = Θ.eval X) := by
  by_cases he : Θ.eval (Θ.eval (Θ.eval X)) = A
  · exact Or.inl he
  have hfix : Θ.eval (Θ.eval X) = Θ.eval X := by
    refine Subset.antisymm ?_ (Θ.monotone (h.extensive hi hx))
    intro m hm
    by_contra hn
    exact he (h.third_of_new hi hx hm hn)
  have he' : Θ.eval (Θ.eval (Θ.eval X)) = Θ.eval X := by rw [hfix, hfix]
  exact Or.inr ⟨⟨hi.mono (h.extensive hi hx), h.preserves hx,
    fun e => he (he'.trans e), hfix⟩, he'⟩

theorem third_fixed (hi : X.Infinite) (hx : X ⊆ A) :
    Θ.eval (Θ.eval (Θ.eval (Θ.eval X))) = Θ.eval (Θ.eval (Θ.eval X)) := by
  rcases h.third_dichotomy hi hx with he | ⟨hb, he⟩
  · rw [he, h.fixed_top]
  · rw [he, hb.fixed]

/-- The same Θ uniformly recovers each proper fixed point on every
infinite subset of that point. -/
theorem recovers_fixed (hb : ProperFixed A Θ B) (hi : X.Infinite) (hx : X ⊆ B) :
    Θ.eval X = B := by
  refine Subset.antisymm ((Θ.monotone hx).trans hb.fixed.subset) ?_
  intro m hm
  by_contra hn
  have he := h.advice X hi (hx.trans hb.sub) m (hb.sub hm) hn
  apply hb.ne
  refine Subset.antisymm hb.sub ?_
  exact he ▸ (Θ.monotone (insert_subset hm hx)).trans hb.fixed.subset

theorem fixed_uniform (hb : ProperFixed A Θ B) : UniformlyIntroenumerable B :=
  ⟨hb.inf, Θ, fun _ hi hx => h.recovers_fixed hb hi hx⟩

theorem fixed_not_below (hb : ProperFixed A Θ B) : ¬ B ≤ₑ A :=
  fun hba => Separation.no_ui_of_diagonal h.diagonal B hba
    (h.introenum.2 B hb.inf hb.sub) (h.fixed_uniform hb)

theorem fixed_almost_disjoint (hb : ProperFixed A Θ B) (hc : ProperFixed A Θ C)
    (hne : B ≠ C) : (B ∩ C).Finite := by
  by_contra hi
  exact hne ((h.recovers_fixed hb hi (inter_subset_left _ _)).symm.trans
    (h.recovers_fixed hc hi (inter_subset_right _ _)))

/-- The third iterate works uniformly on all infinite inputs below A
in the enumeration degrees. -/
theorem third_of_reducible (hi : X.Infinite) (hx : X ⊆ A) (hr : X ≤ₑ A) :
    Θ.eval (Θ.eval (Θ.eval X)) = A := by
  rcases h.third_dichotomy hi hx with he | ⟨hb, _⟩
  · exact he
  · exact False.elim (h.fixed_not_below hb (EnumReducible.trans ⟨Θ, rfl⟩ hr))

theorem third_can_fail :
    ∃ X : NSet, X.Infinite ∧ X ⊆ A ∧ Θ.eval (Θ.eval (Θ.eval X)) ≠ A := by
  have hi : (EnumOp.identity.eval A).Infinite := by
    rw [EnumOp.eval_identity]
    exact h.introenum.1
  simpa only [EnumOp.eval_identity, EnumOp.eval_compose] using
    h.diagonal EnumOp.identity (Θ.compose (Θ.compose Θ)) hi

/-- Any prescribed finite part of A is contained in some proper fixed
point meeting X infinitely often, for every infinite X below A. -/
theorem fixed_through_finite (hi : X.Infinite) (hx : X ⊆ A) (hr : X ≤ₑ A)
    {F : NSet} (hf : F.Finite) (hfa : F ⊆ A) :
    ∃ B : NSet, ProperFixed A Θ B ∧ F ⊆ B ∧ (X ∩ B).Infinite := by
  obtain ⟨W, hw⟩ := hr
  let L := hf.toFinset.toList
  have hl : {x | x ∈ L} = F := by
    ext x
    simp only [L, mem_setOf_eq, Finset.mem_toList, hf.mem_toFinset]
  obtain ⟨Y, hy, hsub, hne⟩ :=
    h.diagonal W ((Θ.compose (Θ.compose Θ)).augment L) (by rwa [hw])
  rw [hw] at hsub
  rw [EnumOp.eval_augment, hl, EnumOp.eval_compose, EnumOp.eval_compose] at hne
  have hui : (F ∪ Y).Infinite := hy.mono (subset_union_right _ _)
  have hus : F ∪ Y ⊆ A := union_subset hfa (hsub.trans hx)
  obtain ⟨hb, _⟩ := (h.third_dichotomy hui hus).resolve_left hne
  have hinc := h.extensive hui hus
  exact ⟨Θ.eval (F ∪ Y), hb, (subset_union_left _ _).trans hinc,
    hy.mono (subset_inter hsub ((subset_union_right _ _).trans hinc))⟩

/-- If there were only finitely many proper fixed points, choosing one
omission from each would contradict the preceding theorem. -/
theorem infinitely_many_fixed : {B : NSet | ProperFixed A Θ B}.Infinite := by
  classical
  let P := {B : NSet | ProperFixed A Θ B}
  intro hfin
  have miss (B : NSet) (hb : B ∈ P) : ∃ n ∈ A, n ∉ B :=
    Set.not_subset.mp (fun ha => hb.ne (Subset.antisymm hb.sub ha))
  let z (B : NSet) := if hb : B ∈ P then Classical.choose (miss B hb) else 0
  have hz (B : NSet) (hb : B ∈ P) : z B ∈ A ∧ z B ∉ B := by
    simp only [z, dif_pos hb]
    exact Classical.choose_spec (miss B hb)
  have hs : z '' P ⊆ A := by
    rintro _ ⟨B, hb, rfl⟩
    exact (hz B hb).1
  obtain ⟨B, hb, hsub, _⟩ := h.fixed_through_finite h.introenum.1
    Subset.rfl (EnumReducible.refl A) (hfin.image z) hs
  exact (hz B hb).2 (hsub ⟨B, hb, rfl⟩)

end AdviceWitness

#print axioms advice_witness_exists
#print axioms AdviceWitness.third_fixed
#print axioms AdviceWitness.fixed_not_below
#print axioms AdviceWitness.fixed_almost_disjoint
#print axioms AdviceWitness.third_of_reducible
#print axioms AdviceWitness.third_can_fail
#print axioms AdviceWitness.fixed_through_finite
#print axioms AdviceWitness.infinitely_many_fixed

end EnumerationResearch
