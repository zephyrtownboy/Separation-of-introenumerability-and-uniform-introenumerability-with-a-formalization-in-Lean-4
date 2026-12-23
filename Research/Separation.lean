import Research.SeparationDiagonal
import Research.SeparationTables
import Research.SeparationLimit

/-! The degree separation. There are no assumptions on the tables, the
enumeration operators, or the extension relation in the final statements. -/
set_option linter.hashCommand false
namespace EnumerationResearch
open Set Separation

theorem separation_with_one_parameter :
    ∃ (A : NSet) (Θ : EnumOp), Introenumerable A ∧ Θ.eval A ⊆ A ∧
      (∀ X : NSet, X.Infinite → X ⊆ A →
        ∀ m ∈ A, m ∉ Θ.eval X → Θ.eval (insert m X) = A) ∧
      ∀ W J : EnumOp, (W.eval A).Infinite →
        ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval A ∧ J.eval Y ≠ A := by
  obtain ⟨T⟩ := tables_exist
  obtain ⟨p,h⟩ := schedule_exists T
  exact ⟨⋃ i, (p i).G, T.pairOp, chain_intro p h.chain h.infinite,
    pair_safe p h.chain Subset.rfl, chain_advice p h.chain h.infinite, h.diagonal⟩

theorem introenumerable_no_uniform_image :
    ∃ A : NSet, Introenumerable A ∧
      ∀ W J : EnumOp, (W.eval A).Infinite →
        ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval A ∧ J.eval Y ≠ A := by
  obtain ⟨A,_,hi,_,_,hd⟩ := separation_with_one_parameter
  exact ⟨A,hi,hd⟩

theorem introenumerable_degree_without_uniform_representative :
    ∃ A : NSet, Introenumerable A ∧
      ∀ B : NSet, B ≤ₑ A → A ≤ₑ B → ¬ UniformlyIntroenumerable B := by
  obtain ⟨A,hi,hd⟩ := introenumerable_no_uniform_image
  exact ⟨A,hi,no_ui_of_diagonal hd⟩

#print axioms separation_with_one_parameter
#print axioms introenumerable_no_uniform_image
#print axioms introenumerable_degree_without_uniform_representative
end EnumerationResearch
