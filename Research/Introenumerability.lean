import Research.EnumerationPresentation
import Research.Composition

set_option linter.hashCommand false

/-! Standard introductory facts about actual enumeration reducibility and
introenumerability. In particular the immunity fact used in the research is
proved from computability, rather than taken as an abstract closure axiom. -/
set_option maxHeartbeats 4000000
namespace EnumerationResearch

def Introenumerable (A : NSet) : Prop :=
  A.Infinite ∧ ∀ X : NSet, X.Infinite → X ⊆ A → A ≤ₑ X

def CEnum (A : NSet) : Prop := RePred (fun n => n ∈ A)

theorem uniformly_introenumerable_implies_introenumerable {A : NSet}
    (hA : UniformlyIntroenumerable A) : Introenumerable A := by
  obtain ⟨hinf, W, hW⟩ := hA
  exact ⟨hinf, fun X hX hXA => ⟨W, hW X hX hXA⟩⟩

private def constantEnumerator (f : ℕ → Option ℕ) (hf : Computable f) : EnumOp where
  enumerate s := (f s).map (fun n => (n, []))
  computable_enumerate := Computable.option_map hf
    ((Computable.id.pair (Computable.const [])).comp Computable.snd).to₂

private theorem eval_constantEnumerator (f : ℕ → Option ℕ) (hf : Computable f) (X : NSet) :
    (constantEnumerator f hf).eval X = {n | ∃ s, f s = some n} := by
  ext n
  constructor
  · rintro ⟨s, L, hs, _⟩
    cases he : f s with
    | none => simp [constantEnumerator, he] at hs
    | some m =>
      have hp : (m, []) = (n, L) := Option.some.inj (by simpa [constantEnumerator, he] using hs)
      have hmn : m = n := congrArg Prod.fst hp
      exact ⟨s, hmn ▸ he⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, [], by simp [constantEnumerator, hs], by simp⟩

theorem cenum_reducible_to_any {A : NSet} (hA : CEnum A) (X : NSet) : A ≤ₑ X := by
  obtain ⟨f, hf, he⟩ := re_has_optional_enumerator (fun n => n ∈ A) hA
  refine ⟨constantEnumerator f hf, ?_⟩
  rw [eval_constantEnumerator]
  ext n
  exact (he n).symm

theorem EnumOp.eval_empty_cenum (W : EnumOp) : CEnum (W.eval ∅) := by
  have hp : RePred (fun n => (n, ([] : List ℕ)) ∈ W.axioms) :=
    Partrec.comp W.axioms_re (Computable.id.pair (Computable.const []))
  apply hp.of_eq
  intro n
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, [], hs, by simp⟩
  · rintro ⟨s, L, hs, hL⟩
    cases L with
    | nil => exact ⟨s, hs⟩
    | cons x L => exact False.elim (hL x (by simp))

theorem cenum_of_reducible {A B : NSet} (hAB : A ≤ₑ B) (hB : CEnum B) : CEnum A := by
  have hA0 := hAB.trans (cenum_reducible_to_any hB ∅)
  obtain ⟨W, hW⟩ := hA0
  rw [← hW]
  exact W.eval_empty_cenum

theorem cenum_iff_reducible_to_empty (A : NSet) : CEnum A ↔ A ≤ₑ ∅ := by
  constructor
  · exact fun hA => cenum_reducible_to_any hA ∅
  · rintro ⟨W, hW⟩
    rw [← hW]
    exact W.eval_empty_cenum

/-- A non-c.e. introenumerable set contains no infinite c.e. subset. -/
theorem introenumerable_immune {A : NSet} (hA : Introenumerable A) (hnce : ¬ CEnum A)
    {C : NSet} (hC : CEnum C) (hCA : C ⊆ A) : C.Finite := by
  by_contra hfin
  exact hnce (cenum_of_reducible (hA.2 C hfin hCA) hC)

#print axioms cenum_iff_reducible_to_empty
#print axioms introenumerable_immune
end EnumerationResearch
