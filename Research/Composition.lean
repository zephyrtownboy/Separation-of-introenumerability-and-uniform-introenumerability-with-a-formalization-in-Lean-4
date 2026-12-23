import Research.EnumerationOperators
import Research.ComputableLists

set_option linter.hashCommand false

/-! Effective composition of enumeration operators, including the finite-stage
witness translation. No closure property of reducibility is assumed. -/
set_option maxHeartbeats 4000000
namespace EnumerationResearch
open Encodable

private def stageList (s : ℕ) : List ℕ := (decode s : Option (List ℕ)).getD []
private theorem computable_stageList : Computable stageList :=
  Computable.option_getD Computable.decode (Computable.const [])

private def innerOutputs (V : EnumOp) (K : List ℕ) : List (Option ℕ) :=
  K.map (fun t => (V.enumerate t).map Prod.fst)
private def innerSupports (V : EnumOp) (K : List ℕ) : List ℕ :=
  (K.map (fun t => ((V.enumerate t).getD (0, [])).2)).join

private theorem computable_innerOutputs (V : EnumOp) : Computable (innerOutputs V) := by
  apply computable_list_map
  exact Computable.option_map V.computable_enumerate (Computable.fst.comp Computable.snd).to₂
private theorem computable_innerSupports (V : EnumOp) : Computable (innerSupports V) := by
  apply Primrec.list_join.to_comp.comp
  apply computable_list_map
  exact Computable.snd.comp (Computable.option_getD V.computable_enumerate (Computable.const (0, [])))

private def compRule (V : EnumOp) (p : List ℕ × Rule) : Option Rule :=
  if innerOutputs V p.1 = p.2.2.map some then some (p.2.1, innerSupports V p.1) else none

private theorem computable_compRule (V : EnumOp) : Computable (compRule V) := by
  have hleft : Computable (fun p : List ℕ × Rule => innerOutputs V p.1) :=
    (computable_innerOutputs V).comp Computable.fst
  have hright : Computable (fun p : List ℕ × Rule => p.2.2.map some) :=
    (computable_list_map Computable.option_some).comp (Computable.snd.comp Computable.snd)
  have htest : Computable (fun p : List ℕ × Rule => decide (innerOutputs V p.1 = p.2.2.map some)) :=
    Primrec.eq.to_comp.comp hleft hright
  apply (Computable.cond htest
    (Computable.option_some.comp ((Computable.fst.comp Computable.snd).pair
      ((computable_innerSupports V).comp Computable.fst))) (Computable.const none)).of_eq
  intro p
  simp [compRule]

def EnumOp.compose (W V : EnumOp) : EnumOp where
  enumerate s := (W.enumerate s.unpair.1).bind (fun p => compRule V (stageList s.unpair.2, p))
  computable_enumerate := by
    have hK : Computable (fun s : ℕ => stageList s.unpair.2) :=
      computable_stageList.comp (Computable.snd.comp Computable.unpair)
    exact Computable.option_bind
      (W.computable_enumerate.comp (Computable.fst.comp Computable.unpair))
      ((computable_compRule V).comp ((hK.comp Computable.fst).pair Computable.snd)).to₂

private theorem support_witnesses (V : EnumOp) (A : NSet) (L : List ℕ) :
    (∃ K, innerOutputs V K = L.map some ∧ ∀ x ∈ innerSupports V K, x ∈ A) ↔
      ∀ x ∈ L, x ∈ V.eval A := by
  constructor
  · rintro ⟨K, hK, hA⟩ x hx
    have hm : some x ∈ innerOutputs V K := hK ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
    cases hp : V.enumerate t with
    | none => simp [hp] at heq
    | some p =>
      cases p with
      | mk n S =>
        have hn : n = x := Option.some.inj (by simpa [hp] using heq)
        subst n
        refine ⟨t, S, hp, ?_⟩
        intro y hy
        apply hA y
        apply List.mem_join.mpr
        refine ⟨S, ?_, hy⟩
        exact List.mem_map.mpr ⟨t, ht, by simp [hp]⟩
  · intro hL
    induction L with
    | nil => exact ⟨[], rfl, by simp [innerSupports]⟩
    | cons x L ih =>
      obtain ⟨t, S, ht, hS⟩ := hL x (by simp)
      obtain ⟨K, hK, hA⟩ := ih (fun y hy => hL y (by simp [hy]))
      refine ⟨t :: K, ?_, ?_⟩
      · simp only [innerOutputs, List.map_cons, ht, Option.map_some]
        exact congrArg (some x :: ·) hK
      · intro y hy
        have : y ∈ S ++ innerSupports V K := by simpa [innerSupports, ht] using hy
        rcases List.mem_append.mp this with hyS | hyK
        · exact hS y hyS
        · exact hA y hyK

@[simp] theorem EnumOp.eval_compose (W V : EnumOp) (A : NSet) :
    (W.compose V).eval A = W.eval (V.eval A) := by
  ext n
  constructor
  · rintro ⟨s, L, hs, hL⟩
    cases hp : W.enumerate s.unpair.1 with
    | none => simp [EnumOp.compose, hp] at hs
    | some p =>
      cases p with
      | mk m K =>
        simp only [EnumOp.compose, hp, Option.bind_some, compRule] at hs
        change (if innerOutputs V (stageList s.unpair.2) = K.map some then
          some (m, innerSupports V (stageList s.unpair.2)) else none) = some (n, L) at hs
        split_ifs at hs with htest
        · have heq := Option.some.inj hs
          have hmn := congrArg Prod.fst heq
          have hKL := congrArg Prod.snd heq
          simp only at hmn hKL
          subst m
          refine ⟨s.unpair.1, K, hp, ?_⟩
          apply (support_witnesses V A K).mp
          exact ⟨stageList s.unpair.2, htest, hKL ▸ hL⟩
  · rintro ⟨s, L, hs, hL⟩
    obtain ⟨K, hK, hA⟩ := (support_witnesses V A L).mpr hL
    refine ⟨Nat.pair s (encode K), innerSupports V K, ?_, hA⟩
    simp [EnumOp.compose, stageList, hs, compRule, hK]

def EnumOp.identity : EnumOp where
  enumerate s := some (s, [s])
  computable_enumerate := Computable.option_some.comp
    (Computable.id.pair (Primrec.list_cons.to_comp.comp Computable.id (Computable.const [])))

@[simp] theorem EnumOp.eval_identity (A : NSet) : EnumOp.identity.eval A = A := by
  ext n
  constructor
  · rintro ⟨s, L, hs, hL⟩
    have hp : (s, [s]) = (n, L) := Option.some.inj hs
    cases hp
    exact hL n (by simp)
  · intro hn
    exact ⟨n, [n], rfl, by simpa using hn⟩

theorem EnumReducible.refl (A : NSet) : A ≤ₑ A := ⟨EnumOp.identity, EnumOp.eval_identity A⟩
theorem EnumReducible.trans {A B C : NSet} (hAB : A ≤ₑ B) (hBC : B ≤ₑ C) : A ≤ₑ C := by
  obtain ⟨W, hW⟩ := hAB
  obtain ⟨V, hV⟩ := hBC
  exact ⟨W.compose V, by rw [EnumOp.eval_compose, hV, hW]⟩

#print axioms EnumOp.eval_compose
#print axioms EnumReducible.trans
end EnumerationResearch
