import Research.SeparationBasics

/-! One can always add a new positive point while respecting the
prescriptions at negative points. -/

namespace EnumerationResearch.Separation
open Set
variable {T : Tables}

theorem grow (p : Cond T) : ∃ q : Cond T, ∃ n : ℕ, Shared p q n p.G := by
  classical
  let D := p.G ∪ p.N
  let P := fun x => if x ∈ p.G then p.G else p.P x
  have fp (x : ℕ) (hx : x ∈ D) : (P x).Finite := by
    dsimp [P]
    split
    · exact p.fg
    · exact p.fp x (hx.resolve_left ‹x ∉ p.G›)
  obtain ⟨n,hn,ht⟩ := T.fresh D (p.fg.union p.fnn) P fp
  have hnew : n ∉ D := fun h => lt_irrefl n (hn n h)
  have hpos : n ∉ p.G := fun h => hnew (Or.inl h)
  have hneg : n ∉ p.N := fun h => hnew (Or.inr h)
  have hval (x : ℕ) (hx : x ∈ p.G) : T.theta x n = p.G :=
    (ht x (Or.inl hx)).trans (if_pos hx)
  let q : Cond T := {
    G := insert n p.G
    N := p.N
    S := fun x => if x = n then p.G else p.S x
    P := p.P
    fg := p.fg.insert n
    fnn := p.fnn
    disj := by
      rintro x (rfl | hx)
      · exact hneg
      · exact p.disj _ hx
    sub := by
      intro x hx
      apply Subset.trans _ (subset_insert _ _)
      dsimp only
      split
      · exact Subset.rfl
      · exact p.sub x (hx.resolve_left ‹x ≠ n›)
    fp := p.fp
    safe := by
      intro x hx y hy hxy
      have hold : x ∈ p.G := by
        rcases hx with he | hx
        · subst x
          rcases hy with he | hy
          · exact False.elim (ne_of_lt hxy he.symm)
          · exact False.elim (not_lt_of_ge hxy.le (hn y (Or.inl hy)))
        · exact hx
      apply Subset.trans _ (subset_insert _ _)
      rcases hy with he | hy
      · subst y
        exact (hval x hold).subset
      · exact p.safe x hold y hy hxy
  }
  have e : Ext p q := {
    pos := subset_insert _ _
    neg := Subset.rfl
    keepS := fun x hx => if_neg (fun h : x = n => hpos (h ▸ hx))
    keepP := fun _ _ => rfl
    later := by
      intro y hy h
      have he : y = n := hy.resolve_right h
      exact he.symm ▸ hn
    cover := by
      intro y hy h x hx
      have he : y = n := hy.resolve_right h
      rw [he, hval x hx]
      exact p.sub x hx
    rows := by
      intro y hy h m hm hmiss
      have he : y = n := hy.resolve_right h
      have hs : q.S y = p.G := if_pos he
      exact False.elim (hmiss (hs.symm ▸ hm))
    prescribe := by
      intro y hy h x hx
      have he : y = n := hy.resolve_right h
      rw [he]
      have hnot : x ∉ p.G := fun hh => p.disj x hh hx
      exact (ht x (Or.inr hx)).trans (if_neg hnot)
  }
  exact ⟨q,n,e,Subset.rfl,e.pos,Or.inl rfl,hpos,
    fun x hx => (e.keepS x hx).symm ▸ p.sub x hx,p.safe⟩

end EnumerationResearch.Separation
