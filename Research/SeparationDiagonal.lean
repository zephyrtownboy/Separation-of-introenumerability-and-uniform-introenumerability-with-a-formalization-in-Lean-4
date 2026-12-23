import Research.SeparationSchedule

/-! Passing to infinite subsets and defeating all candidate decoders. -/
set_option linter.hashCommand false
namespace EnumerationResearch.Separation
open Set
variable {T : Tables} {p : ℕ → Cond T}

private theorem at_stage (U : EnumOp) {C : ℕ → NSet} (hc : Monotone C) {x : ℕ}
    (hx : x ∈ U.eval (⋃ i, C i)) : ∃ i, x ∈ U.eval (C i) := by
  have together (L : List ℕ) (h : ∀ a ∈ L, a ∈ ⋃ i, C i) : ∃ i, ∀ a ∈ L, a ∈ C i := by
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a L ih =>
      obtain ⟨i,hi⟩ := mem_iUnion.mp (h a (List.mem_cons_self _ _))
      obtain ⟨j,hj⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      refine ⟨max i j, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hc (le_max_left _ _) hi
      · exact hc (le_max_right _ _) (hj b hb)
  obtain ⟨L,hL,hxL⟩ := U.finite_support hx
  obtain ⟨i,hi⟩ := together L hL
  exact ⟨i,U.monotone (fun a ha => hi a ha) hxL⟩

theorem Schedule.infinite (h : Schedule p) : (⋃ i, (p i).G).Infinite := by
  let x (i : ℕ) := Classical.choose (h.grows i)
  have hx (i : ℕ) := Classical.choose_spec (h.grows i)
  have ne (i j : ℕ) (hlt : i < j) : x i ≠ x j := by
    intro he
    have hi : x i ∈ (p j).G := (h.chain (i+1) j hlt).pos (hx i).1
    rw [he] at hi
    exact (hx j).2 hi
  have inj : Function.Injective x := by
    intro i j hij
    exact le_antisymm (le_of_not_gt (fun hji => ne j i hji hij.symm))
      (le_of_not_gt (fun hlt => ne i j hlt hij))
  apply (infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨i+1,(hx i).1⟩

def Traced (p : ℕ → Cond T) (W J : EnumOp) (n : ℕ) (C : NSet) : Prop :=
  ∃ i, Pending W J n C (p i)

variable {W J : EnumOp} {n : ℕ} {C : NSet}

theorem Schedule.enlarge (h : Schedule p) (ht : Traced p W J n C) (k : ℕ) :
    ∃ D : NSet, C ⊆ D ∧ Traced p W J n D ∧ ∃ x ∈ W.eval D, k < x := by
  classical
  obtain ⟨i,hi⟩ := ht
  have fc := (p i).fg.subset hi.facts.1
  let L := fc.toFinset.toList
  have he : {x | x ∈ L} = C := by
    ext x
    simp only [L,mem_setOf_eq,Finset.mem_toList,fc.mem_toFinset]
  obtain ⟨j,hij,hj⟩ := h.again (W,J,n,L,k) i
  change Pending W J n {x | x ∈ L} (p j) →
    ∃ D : NSet, {x | x ∈ L} ⊆ D ∧ Pending W J n D (p (j+1)) ∧
      ∃ x ∈ W.eval D, k < x at hj
  rw [he] at hj
  obtain ⟨D,hD,hd,hx⟩ := hj (hi.persist (h.chain i j hij))
  exact ⟨D,hD,⟨j+1,hd⟩,hx⟩

theorem Schedule.omission (h : Schedule p) (ht : Traced p W J n C) :
    ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval (⋃ i, (p i).G) ∧ J.eval Y ≠ ⋃ i, (p i).G := by
  classical
  let Carrier := {D : NSet // Traced p W J n D}
  let advance (k : ℕ) (s : Carrier) : Carrier :=
    ⟨Classical.choose (h.enlarge s.property k),
      (Classical.choose_spec (h.enlarge s.property k)).2.1⟩
  let seq : ℕ → Carrier := Nat.rec ⟨C,ht⟩ advance
  let D (k : ℕ) := (seq k).val
  have trace (k : ℕ) : Traced p W J n (D k) := (seq k).property
  have step (k : ℕ) : D k ⊆ D (k+1) ∧ Traced p W J n (D (k+1)) ∧
      ∃ x ∈ W.eval (D (k+1)), k < x :=
    Classical.choose_spec (h.enlarge (seq k).property k)
  let L (k : ℕ) := W.eval (D k)
  have hmono : Monotone L := by
    intro i j hij
    induction j,hij using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j _ ih => exact Subset.trans ih (W.monotone (step j).1)
  refine ⟨⋃ k, L k, ?_, ?_, ?_⟩
  · intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    obtain ⟨x,hx,hgt⟩ := (step b).2.2
    exact (not_le.mpr hgt) (hb (mem_iUnion.mpr ⟨b+1,hx⟩))
  · apply iUnion_subset
    intro k
    obtain ⟨i,hi⟩ := trace k
    exact W.monotone (hi.facts.1.trans (subset_iUnion (fun j => (p j).G) i))
  · intro heq
    obtain ⟨i,hi⟩ := ht
    have hn : n ∈ ⋃ j, (p j).G := mem_iUnion.mpr ⟨i,hi.facts.2.1⟩
    obtain ⟨k,hk⟩ := at_stage J hmono (heq.symm ▸ hn)
    obtain ⟨j,hj⟩ := trace k
    exact hj.facts.2.2 hk

theorem Schedule.diagonal (h : Schedule p) (W J : EnumOp)
    (hi : (W.eval (⋃ i, (p i).G)).Infinite) :
    ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval (⋃ i, (p i).G) ∧ J.eval Y ≠ ⋃ i, (p i).G := by
  obtain ⟨i,r,_,er,hs⟩ := h.start_all W J
  have later (j : ℕ) : Ext r (p (max (i+1) j)) :=
    er.trans (h.chain _ _ (le_max_left _ _))
  have hmono : Monotone (fun j => (p j).G) := fun a b hab => (h.chain a b hab).pos
  rcases hs with ⟨b,hb⟩ | ⟨x,hneg,hx⟩ | ⟨n,C,hc⟩
  · exfalso
    apply hi
    apply (Finset.range (b+1)).finite_toSet.subset
    intro x hx
    obtain ⟨j,hj⟩ := at_stage W hmono hx
    have hm := W.monotone (h.chain j (max (i+1) j) (le_max_right _ _)).pos hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb _ (later j) x hm))
  · refine ⟨_,hi,Subset.rfl,?_⟩
    intro heq
    have hr : r.G ⊆ ⋃ j, (p j).G :=
      er.pos.trans (subset_iUnion (fun j => (p j).G) (i+1))
    have hit := J.monotone (W.monotone hr) hx
    rw [heq] at hit
    obtain ⟨j,hj⟩ := mem_iUnion.mp hit
    exact (p (max (i+1) j)).disj x (hmono (le_max_right _ _) hj) ((later j).neg hneg)
  · exact h.omission (W := W) (J := J) (n := n) (C := C) ⟨i+1,hc.persist er⟩

#print axioms Schedule.diagonal
end EnumerationResearch.Separation
