import Research.SeparationCopy
import Research.SeparationGrowth

/-! The two finite outcomes and the way to make progress when neither
outcome is available. A pending request remembers its root existentially. -/

namespace EnumerationResearch.Separation
open Set

variable {T : Tables}

def BoundedImage (W : EnumOp) (p : Cond T) : Prop :=
  ∃ b : ℕ, ∀ q : Cond T, Ext p q → ∀ x ∈ W.eval q.G, x ≤ b

def ErrorAt (W J : EnumOp) (p : Cond T) : Prop :=
  ∃ x ∈ p.N, x ∈ J.eval (W.eval p.G)

structure Available (W J : EnumOp) (p : Cond T) : Prop where
  large : ∀ q : Cond T, Ext p q → ¬ BoundedImage W q
  safe : ∀ q : Cond T, Ext p q → ¬ ErrorAt W J q

def Pending (W J : EnumOp) (n : ℕ) (C : NSet) (q : Cond T) : Prop :=
  ∃ p : Cond T, Available W J p ∧ Shared p q n C

variable {W J : EnumOp} {p q : Cond T} {n : ℕ} {C : NSet}

theorem Pending.persist (h : Pending W J n C p) (e : Ext p q) :
    Pending W J n C q := by
  obtain ⟨b,hb,hs⟩ := h
  exact ⟨b,hb,hs.persist e⟩

theorem Pending.facts (h : Pending W J n C q) :
    C ⊆ q.G ∧ n ∈ q.G ∧ n ∉ J.eval (W.eval C) := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨r,hr,he,hn,_⟩ := hs.reset
  refine ⟨hs.inside, hs.mark, fun hf => hp.safe r hr ⟨n,hn,?_⟩⟩
  rw [he]
  exact hf

theorem Pending.advance (h : Pending W J n C q) (k : ℕ) :
    ∃ u : Cond T, Ext q u ∧ ∃ D : NSet, C ⊆ D ∧ Pending W J n D u ∧
      ∃ x ∈ W.eval D, k < x := by
  classical
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨r,hr,he,_,copy⟩ := hs.reset
  have step : ∃ t : Cond T, Ext r t ∧ ∃ x ∈ W.eval t.G, k < x := by
    by_contra hno
    apply hp.large r hr
    exact ⟨k,fun t et x hx => le_of_not_gt (fun hgt => hno ⟨t,et,x,hx,hgt⟩)⟩
  obtain ⟨t,ht,hx⟩ := step
  obtain ⟨u,hu,hshared⟩ := copy t ht
  exact ⟨u,hu,t.G,he ▸ ht.pos,⟨p,hp,hshared⟩,hx⟩

def Started (W J : EnumOp) (q : Cond T) : Prop :=
  BoundedImage W q ∨ ErrorAt W J q ∨ ∃ n C, Pending W J n C q

theorem start (W J : EnumOp) (p : Cond T) : ∃ q : Cond T, Ext p q ∧ Started W J q := by
  classical
  by_cases hb : ∃ q : Cond T, Ext p q ∧ BoundedImage W q
  · obtain ⟨q,e,h⟩ := hb
    exact ⟨q,e,Or.inl h⟩
  by_cases he : ∃ q : Cond T, Ext p q ∧ ErrorAt W J q
  · obtain ⟨q,e,h⟩ := he
    exact ⟨q,e,Or.inr (Or.inl h)⟩
  have ha : Available W J p :=
    ⟨fun q e h => hb ⟨q,e,h⟩,fun q e h => he ⟨q,e,h⟩⟩
  obtain ⟨q,n,hs⟩ := grow p
  exact ⟨q,hs.base,Or.inr (Or.inr ⟨n,p.G,p,ha,hs⟩)⟩

end EnumerationResearch.Separation
