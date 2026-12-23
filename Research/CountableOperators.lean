import Research.EnumerationPresentation

/-! Actual computable enumeration operators form a countable type. -/
set_option linter.hashCommand false
namespace EnumerationResearch
open Encodable
open Nat.Partrec

private theorem EnumOp.exists_code (W : EnumOp) :
    ∃ c : Code, Code.eval c = fun s => Part.some (encode (W.enumerate s)) := by
  apply Code.exists_code.mp
  exact Partrec.nat_iff.mp (Computable.encode.comp W.computable_enumerate).partrec

private noncomputable def EnumOp.code (W : EnumOp) : Code :=
  Classical.choose W.exists_code

private theorem EnumOp.code_injective : Function.Injective EnumOp.code := by
  intro W V hcode
  have hW := Classical.choose_spec W.exists_code
  have hV := Classical.choose_spec V.exists_code
  change Code.eval W.code = _ at hW
  change Code.eval V.code = _ at hV
  rw [hcode] at hW
  have he : W.enumerate = V.enumerate := by
    funext s
    have hp := congrFun (hW.symm.trans hV) s
    exact Encodable.encode_injective (Part.some_injective hp)
  cases W
  cases V
  cases he
  rfl

instance : Countable EnumOp := EnumOp.code_injective.countable

#print axioms EnumOp.code_injective
end EnumerationResearch
