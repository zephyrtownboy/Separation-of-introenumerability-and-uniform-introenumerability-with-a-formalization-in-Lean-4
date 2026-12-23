import Research.EnumerationOperators
import Research.ComputableLists

set_option linter.hashCommand false

/-! Equivalence between the optional computable-enumerator presentation used
here and Mathlib's standard recursively enumerable predicates. -/
set_option maxHeartbeats 4000000
namespace EnumerationResearch
open Encodable
open Nat.Partrec

private theorem code_dom_iff_bounded (c : Code) (n : ℕ) :
    (Code.eval c n).Dom ↔ ∃ k, (Code.evaln k c n).isSome = true := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hv
    exact ⟨k, by cases he : Code.evaln k c n <;> simp_all⟩
  · rintro ⟨k, hk⟩
    cases he : Code.evaln k c n with
    | none => simp [he] at hk
    | some v => exact ⟨v, Code.evaln_sound (k := k) (by simp [he])⟩

/-- Every recursively enumerable predicate has a total computable optional
enumerator; this allows empty predicates and never assumes a first element. -/
theorem re_has_optional_enumerator {α : Type*} [Primcodable α]
    (p : α → Prop) (hp : RePred p) :
    ∃ f : ℕ → Option α, Computable f ∧ ∀ a, p a ↔ ∃ s, f s = some a := by
  have hnat := Partrec.bind_decode₂_iff.mp hp
  obtain ⟨c, hc⟩ := Code.exists_code.mp hnat
  have hdom : ∀ a : α, (Code.eval c (encode a)).Dom ↔ p a := by
    intro a
    rw [hc]
    simp [encodek₂, Part.assert]
  let f : ℕ → Option α := fun s => (decode s.unpair.1 : Option α).bind (fun a =>
    if (Code.evaln s.unpair.2 c (encode a)).isSome then some a else none)
  have hf : Computable f := by
    have heval : Computable (fun q : ℕ × α => Code.evaln q.1.unpair.2 c (encode q.2)) :=
      Code.evaln_prim.to_comp.comp
        (((Computable.snd.comp Computable.unpair).comp Computable.fst).pair (Computable.const c) |>.pair
          (Computable.encode.comp Computable.snd))
    have hrule : Computable (fun q : ℕ × α =>
        if (Code.evaln q.1.unpair.2 c (encode q.2)).isSome then some q.2 else none) :=
      computable_if _
        (Primrec.eq.to_comp.comp (Primrec.option_isSome.to_comp.comp heval) (Computable.const true))
        (Computable.option_some.comp Computable.snd) (Computable.const none)
    exact Computable.option_bind (Computable.decode.comp (Computable.fst.comp Computable.unpair)) hrule.to₂
  refine ⟨f, hf, ?_⟩
  intro a
  constructor
  · intro ha
    obtain ⟨k, hk⟩ := (code_dom_iff_bounded c (encode a)).mp ((hdom a).mpr ha)
    exact ⟨Nat.pair (encode a) k, by simp [f, hk]⟩
  · rintro ⟨s, hs⟩
    cases hd : (decode s.unpair.1 : Option α) with
    | none => simp [f, hd] at hs
    | some b =>
      simp only [f, hd, Option.some_bind] at hs
      split_ifs at hs with hb
      have hba : b = a := Option.some.inj hs
      subst b
      exact (hdom a).mp ((code_dom_iff_bounded c (encode a)).mpr ⟨s.unpair.2, hb⟩)

theorem re_iff_optional_enumerable {α : Type*} [Primcodable α] (p : α → Prop) :
    RePred p ↔ ∃ f : ℕ → Option α, Computable f ∧ ∀ a, p a ↔ ∃ s, f s = some a := by
  constructor
  · exact re_has_optional_enumerator p
  · rintro ⟨f, hf, h⟩
    exact (enumerable_range_is_re hf).of_eq (fun a => (h a).symm)

def EnumOp.axioms (W : EnumOp) : Set Rule := {r | ∃ s, W.enumerate s = some r}

theorem EnumOp.axioms_re (W : EnumOp) : RePred (fun r => r ∈ W.axioms) :=
  enumerable_range_is_re W.computable_enumerate

/-- Every conventional c.e. set of finite enumeration axioms is represented by
one of our operators, with exactly the prescribed axiom set. -/
theorem enumOp_of_re_axioms (P : Set Rule) (hP : RePred (fun r => r ∈ P)) :
    ∃ W : EnumOp, W.axioms = P := by
  obtain ⟨f, hf, h⟩ := re_has_optional_enumerator (fun r => r ∈ P) hP
  refine ⟨⟨f, hf⟩, ?_⟩
  ext r
  exact (h r).symm

#print axioms re_iff_optional_enumerable
#print axioms enumOp_of_re_axioms
end EnumerationResearch
