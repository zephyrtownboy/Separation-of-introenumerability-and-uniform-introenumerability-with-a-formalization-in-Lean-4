import Research.SeparationBasics

/-! A shared finite set can be made into the whole positive set of
a new extension of the root. Every subsequent extension on that side
can be incorporated in the current condition while enlarging the
shared set. Only commitments at the root must survive a reset. -/

namespace EnumerationResearch.Separation
open Set

variable {T : Tables} {p q : Cond T} {n : ℕ} {C : NSet}

theorem Shared.reset (h : Shared p q n C) :
    ∃ r : Cond T, Ext p r ∧ r.G = C ∧ n ∈ r.N ∧
      ∀ t : Cond T, Ext r t → ∃ u : Cond T, Ext q u ∧ Shared p u n t.G := by
  classical
  -- Outside the root all shared points now promise the whole of C.
  -- Current exclusive points become negative with payload q.G.
  let r : Cond T := {
    G := C
    N := q.N ∪ (q.G \ C)
    S := fun x => if x ∈ p.G then p.S x else C
    P := fun x => if x ∈ q.N then q.P x else q.G
    fg := q.fg.subset h.inside
    fnn := q.fnn.union (q.fg.subset (diff_subset _ _))
    disj := by
      rintro x hx (hn | hn)
      · exact q.disj x (h.inside hx) hn
      · exact hn.2 hx
    sub := by
      intro x _
      dsimp only
      split
      · exact (p.sub x ‹x ∈ p.G›).trans h.old
      · exact Subset.rfl
    fp := by
      intro x _
      dsimp only
      split
      · exact q.fp x ‹x ∈ q.N›
      · exact q.fg
    safe := h.safe
  }
  have hr : Ext p r := {
    pos := h.old
    neg := fun _ hx => Or.inl (h.base.neg hx)
    keepS := by
      intro x hx
      exact if_pos hx
    keepP := by
      intro x hx
      exact (if_pos (h.base.neg hx)).trans (h.base.keepP x hx)
    later := fun y hy => h.base.later y (h.inside hy)
    cover := fun y hy => h.base.cover y (h.inside hy)
    rows := by
      intro y _ hnew m hm hmissing
      have hs : r.S y = C := if_neg hnew
      exact False.elim (hmissing (hs.symm ▸ h.old hm))
    prescribe := fun y hy => h.base.prescribe y (h.inside hy)
  }
  have oldNeg : q.N ⊆ r.N := fun _ hx => Or.inl hx
  have exclusive (x : ℕ) (hx : x ∈ q.G) (hc : x ∉ C) : x ∈ r.N :=
    Or.inr ⟨hx, hc⟩
  have prior (x : ℕ) (hx : x ∈ q.G) : x ∈ r.G ∪ r.N := by
    by_cases hc : x ∈ C
    · exact Or.inl hc
    · exact Or.inr (exclusive x hx hc)
  have hn : n ∈ r.N := exclusive n h.mark h.omit
  refine ⟨r, hr, rfl, hn, ?_⟩
  intro t ht
  have sharedOld (x : ℕ) (hx : x ∈ q.G) (hxt : x ∈ t.G) : x ∈ C :=
    by
      by_contra hc
      exact t.disj x hxt (ht.neg (exclusive x hx hc))
  have payload (x : ℕ) (hx : x ∈ q.G) (hc : x ∉ C)
      (y : ℕ) (hy : y ∈ t.G) (hnew : y ∉ C) :
      T.theta x y = q.G := by
    have ha := ht.prescribe y hy hnew x (exclusive x hx hc)
    exact ha.trans (if_neg (q.disj x hx))
  -- All newly shared points promise t.G on the current side.
  let u : Cond T := {
    G := q.G ∪ t.G
    N := q.N
    S := fun x => if x ∈ q.G then q.S x else t.G
    P := q.P
    fg := q.fg.union t.fg
    fnn := q.fnn
    disj := by
      rintro x (hx | hx) hnq
      · exact q.disj x hx hnq
      · exact t.disj x hx (ht.neg (oldNeg hnq))
    sub := by
      intro x _
      dsimp only
      split
      · exact (q.sub x ‹x ∈ q.G›).trans (subset_union_left _ _)
      · exact subset_union_right _ _
    fp := q.fp
    safe := by
      intro x hx y hy hxy
      by_cases hyq : y ∈ q.G
      · have hxq : x ∈ q.G := by
          by_contra hnew
          have hxt : x ∈ t.G := hx.resolve_left hnew
          have hxc : x ∉ C := fun hm => hnew (h.inside hm)
          exact (not_lt_of_ge hxy.le) (ht.later x hxt hxc y (prior y hyq))
        exact (q.safe x hxq y hyq hxy).trans (subset_union_left _ _)
      · have hyt : y ∈ t.G := hy.resolve_left hyq
        have hyc : y ∉ C := fun hm => hyq (h.inside hm)
        by_cases hxt : x ∈ t.G
        · exact (t.safe x hxt y hyt hxy).trans (subset_union_right _ _)
        · have hxq : x ∈ q.G := hx.resolve_right hxt
          have hxc : x ∉ C := fun hm => hxt (ht.pos hm)
          rw [payload x hxq hxc y hyt hyc]
          exact subset_union_left _ _
  }
  have hu : Ext q u := {
    pos := subset_union_left _ _
    neg := Subset.rfl
    keepS := fun _ hx => if_pos hx
    keepP := fun _ _ => rfl
    later := by
      intro y hy hnew x hx
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hm => hnew (h.inside hm)
      apply ht.later y hyt hyc
      rcases hx with hq | hq
      · exact prior x hq
      · exact Or.inr (oldNeg hq)
    cover := by
      intro y hy hnew x hx
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hm => hnew (h.inside hm)
      by_cases hxc : x ∈ C
      · have hxcov := ht.cover y hyt hyc x hxc
        by_cases hxp : x ∈ p.G
        · rw [h.base.keepS x hxp, ← hr.keepS x hxp]
          exact hxcov
        · have hs : r.S x = C := if_neg hxp
          rw [hs] at hxcov
          exact (h.sub x hxc).trans hxcov
      · rw [payload x hx hxc y hyt hyc]
        exact q.sub x hx
    rows := by
      intro y hy hnew m hm hmissing
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hx => hnew (h.inside hx)
      have hs : u.S y = t.G := if_neg hnew
      rw [hs] at hmissing
      have hmc : m ∉ C := fun hx => hmissing (ht.pos hx)
      exact (payload m hm hmc y hyt hyc).symm.subset
    prescribe := by
      intro y hy hnew x hx
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hm => hnew (h.inside hm)
      have ha := ht.prescribe y hyt hyc x (oldNeg hx)
      exact ha.trans (if_pos hx)
  }
  refine ⟨u, hu, ?_⟩
  exact {
    base := h.base.trans hu
    old := h.old.trans ht.pos
    inside := subset_union_right _ _
    mark := hu.pos h.mark
    omit := fun hm => t.disj n hm (ht.neg hn)
    sub := by
      intro x hx
      by_cases hq : x ∈ q.G
      · rw [hu.keepS x hq]
        exact (h.sub x (sharedOld x hq hx)).trans ht.pos
      · have hs : u.S x = t.G := if_neg hq
        exact hs.subset
    safe := t.safe
  }

end EnumerationResearch.Separation
