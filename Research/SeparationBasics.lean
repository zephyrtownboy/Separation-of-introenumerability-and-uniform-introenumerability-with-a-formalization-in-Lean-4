import Research.SeparationBase

/-! Extension and preservation of a shared finite set. -/
namespace EnumerationResearch.Separation
open Set

variable {T : Tables} {p q r : Cond T}

theorem Ext.refl (p : Cond T) : Ext p p where
  pos := Subset.rfl
  neg := Subset.rfl
  keepS := fun _ _ => rfl
  keepP := fun _ _ => rfl
  later := fun _ h k => False.elim (k h)
  cover := fun _ h k => False.elim (k h)
  rows := fun _ h k => False.elim (k h)
  prescribe := fun _ h k => False.elim (k h)

theorem Ext.trans (hpq : Ext p q) (hqr : Ext q r) : Ext p r where
  pos := hpq.pos.trans hqr.pos
  neg := hpq.neg.trans hqr.neg
  keepS := fun x h => (hqr.keepS x (hpq.pos h)).trans (hpq.keepS x h)
  keepP := fun x h => (hqr.keepP x (hpq.neg h)).trans (hpq.keepP x h)
  later := by
    intro y hy hnew x hx
    by_cases h : y ∈ q.G
    · exact hpq.later y h hnew x hx
    · exact hqr.later y hy h x (union_subset_union hpq.pos hpq.neg hx)
  cover := by
    intro y hy hnew x hx
    by_cases h : y ∈ q.G
    · exact hpq.cover y h hnew x hx
    · rw [← hpq.keepS x hx]
      exact hqr.cover y hy h x (hpq.pos hx)
  rows := by
    intro y hy hnew m hm hno
    by_cases h : y ∈ q.G
    · rw [hqr.keepS y h] at hno
      exact hpq.rows y h hnew m hm hno
    · exact hpq.pos.trans (hqr.rows y hy h m (hpq.pos hm) hno)
  prescribe := by
    intro y hy hnew x hx
    by_cases h : y ∈ q.G
    · exact hpq.prescribe y h hnew x hx
    · rw [← hpq.keepP x hx]
      exact hqr.prescribe y hy h x (hpq.neg hx)

theorem Shared.persist {n : ℕ} {C : NSet} (h : Shared p q n C) (e : Ext q r) :
    Shared p r n C where
  base := h.base.trans e
  old := h.old
  inside := h.inside.trans e.pos
  mark := e.pos h.mark
  omit := h.omit
  sub := by
    intro x hx
    rw [e.keepS x (h.inside hx)]
    exact h.sub x hx
  safe := h.safe

def emptyCond (T : Tables) : Cond T where
  G := ∅
  N := ∅
  S := fun _ => ∅
  P := fun _ => ∅
  fg := finite_empty
  fnn := finite_empty
  disj := by simp
  sub := by simp
  fp := by simp
  safe := by simp

end EnumerationResearch.Separation
