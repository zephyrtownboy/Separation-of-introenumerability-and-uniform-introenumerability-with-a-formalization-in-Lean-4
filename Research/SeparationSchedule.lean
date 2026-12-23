import Mathlib.Data.Countable.Basic
import Research.SeparationRequirements

/-! Scheduling the countably many requirements. Every finite request
recurs arbitrarily late. Only its finite shared set needs to be scheduled. -/
namespace EnumerationResearch.Separation
open Set

variable {T : Tables}

abbrev Demand := EnumOp × EnumOp × ℕ × List ℕ × ℕ

def Revisit (d : Demand) (p q : Cond T) : Prop :=
  let (W,J,n,L,k) := d
  Pending W J n {x | x ∈ L} p →
  ∃ D : NSet, {x | x ∈ L} ⊆ D ∧ Pending W J n D q ∧ ∃ x ∈ W.eval D, k < x

theorem round_exists (d : Demand) (p : Cond T) :
    ∃ q : Cond T, Ext p q ∧ (∃ x ∈ q.G, x ∉ p.G) ∧
      (∃ r : Cond T, Ext p r ∧ Ext r q ∧ Started d.1 d.2.1 r) ∧ Revisit d p q := by
  classical
  obtain ⟨W,J,n,L,k⟩ := d
  obtain ⟨r,e,hs⟩ := start W J p
  obtain ⟨v,x,hv⟩ := grow r
  have eg := e.trans hv.base
  have ng : x ∉ p.G := fun h => hv.omit (e.pos h)
  by_cases h : Pending W J n {z | z ∈ L} p
  · obtain ⟨u,eu,hu⟩ := (h.persist eg).advance k
    exact ⟨u,eg.trans eu,⟨x,eu.pos hv.mark,ng⟩,⟨r,e,hv.base.trans eu,hs⟩,fun _ => hu⟩
  · exact ⟨v,eg,⟨x,hv.mark,ng⟩,⟨r,e,hv.base,hs⟩,fun hh => False.elim (h hh)⟩

structure Schedule (p : ℕ → Cond T) : Prop where
  chain : ∀ i j : ℕ, i ≤ j → Ext (p i) (p j)
  grows : ∀ i, ∃ x ∈ (p (i+1)).G, x ∉ (p i).G
  start_all : ∀ W J : EnumOp, ∃ i : ℕ, ∃ r : Cond T, Ext (p i) r ∧
    Ext r (p (i+1)) ∧ Started W J r
  again : ∀ d : Demand, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ Revisit d (p j) (p (j+1))

theorem schedule_exists (T : Tables) : ∃ p : ℕ → Cond T, Schedule p := by
  classical
  letI : Nonempty EnumOp := ⟨EnumOp.empty⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat Demand
  let sched (i : ℕ) := f i.unpair.1
  have recur (d : Demand) (b : ℕ) : ∃ j, b ≤ j ∧ sched j = d := by
    obtain ⟨a, rfl⟩ := hf d
    exact ⟨Nat.pair a b,Nat.right_le_pair _ _,by simp [sched]⟩
  let next (i : ℕ) (q : Cond T) := Classical.choose (round_exists (sched i) q)
  let p : ℕ → Cond T := Nat.rec (emptyCond T) next
  have step (i : ℕ) : Ext (p i) (p (i+1)) ∧ (∃ x ∈ (p (i+1)).G, x ∉ (p i).G) ∧
      (∃ r : Cond T, Ext (p i) r ∧ Ext r (p (i+1)) ∧ Started (sched i).1 (sched i).2.1 r) ∧
      Revisit (sched i) (p i) (p (i+1)) :=
    Classical.choose_spec (round_exists (sched i) (p i))
  refine ⟨p,?_,fun i => (step i).2.1,?_,?_⟩
  · intro i j hij
    induction j,hij using Nat.le_induction with
    | base => exact Ext.refl _
    | succ j _ ih => exact ih.trans (step j).1
  · intro W J
    obtain ⟨i,_,he⟩ := recur (W,J,0,[],0) 0
    have hi := (step i).2.2.1
    rw [he] at hi
    exact ⟨i,hi⟩
  · intro d i
    obtain ⟨j,hj,he⟩ := recur d i
    exact ⟨j,hj,he ▸ (step j).2.2.2⟩

end EnumerationResearch.Separation
