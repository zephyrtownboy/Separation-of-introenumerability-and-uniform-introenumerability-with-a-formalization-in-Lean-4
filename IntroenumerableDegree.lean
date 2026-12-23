import Mathlib.Computability.Halting
import Mathlib.Data.Set.Finite
import Mathlib.Data.Countable.Basic

/-!
A separating enumeration degree.

This file combines the local modules in import order.
It needs only the three Mathlib imports above. The ordinary computable
enumeration operators and reducibility definitions are given first.

The main result is introduced in the Separation section by
   theorem introenumerable_degree_without_uniform_representative
and the stronger form by
   theorem separation_with_one_parameter
in namespace EnumerationResearch. The last section gives consequences
for proper fixed points. The final commands display the type and axioms.
-/

/- ================== EnumerationOperators ================== -/

set_option linter.hashCommand false

/-!
Actual enumeration operators, presented by computable enumerations of finite
axioms. This uses Mathlib's `Computable`, rather than postulating abstract
monotonicity or finite support. Lists code finite supports; repetitions do not
change their meaning. A stage may emit no axiom.
-/
set_option maxHeartbeats 2000000

namespace EnumerationResearch

abbrev NSet := Set ℕ
abbrev Rule := ℕ × List ℕ

structure EnumOp where
  enumerate : ℕ → Option Rule
  computable_enumerate : Computable enumerate

def EnumOp.eval (W : EnumOp) (A : NSet) : NSet :=
  {n | ∃ s L, W.enumerate s = some (n, L) ∧ ∀ x ∈ L, x ∈ A}

def EnumReducible (A B : NSet) : Prop := ∃ W : EnumOp, W.eval B = A

infix:50 " ≤ₑ " => EnumReducible

def UniformlyIntroenumerable (A : NSet) : Prop :=
  A.Infinite ∧ ∃ W : EnumOp, ∀ X : NSet, X.Infinite → X ⊆ A → W.eval X = A

theorem EnumOp.monotone (W : EnumOp) {A B : NSet} (h : A ⊆ B) : W.eval A ⊆ W.eval B := by
  rintro n ⟨s, L, hs, hL⟩
  exact ⟨s, L, hs, fun x hx => h (hL x hx)⟩

theorem EnumOp.finite_support (W : EnumOp) {A : NSet} {n : ℕ} (h : n ∈ W.eval A) :
    ∃ L : List ℕ, (∀ x ∈ L, x ∈ A) ∧ n ∈ W.eval {x | x ∈ L} := by
  obtain ⟨s, L, hs, hL⟩ := h
  exact ⟨L, hL, s, L, hs, fun _ hx => hx⟩

def EnumOp.empty : EnumOp := ⟨fun _ => none, Computable.const _⟩

@[simp] theorem EnumOp.eval_empty (A : NSet) : EnumOp.empty.eval A = ∅ := by
  ext n
  simp [EnumOp.eval, EnumOp.empty]

def EnumOp.union (W V : EnumOp) : EnumOp where
  enumerate s := Nat.casesOn s.unpair.1 (W.enumerate s.unpair.2)
    (fun _ => V.enumerate s.unpair.2)
  computable_enumerate :=
    Computable.nat_casesOn (Computable.fst.comp Computable.unpair)
      (W.computable_enumerate.comp (Computable.snd.comp Computable.unpair))
      ((V.computable_enumerate.comp (Computable.snd.comp Computable.unpair)).comp Computable.fst).to₂

@[simp] theorem EnumOp.eval_union (W V : EnumOp) (A : NSet) :
    (W.union V).eval A = W.eval A ∪ V.eval A := by
  ext n
  constructor
  · rintro ⟨s, L, hs, hL⟩
    cases h : s.unpair.1 with
    | zero => exact Or.inl ⟨s.unpair.2, L, by simpa [EnumOp.union, h] using hs, hL⟩
    | succ k => exact Or.inr ⟨s.unpair.2, L, by simpa [EnumOp.union, h] using hs, hL⟩
  · intro h
    rcases h with ⟨s, L, hs, hL⟩ | ⟨s, L, hs, hL⟩
    · exact ⟨Nat.pair 0 s, L, by simpa [EnumOp.union] using hs, hL⟩
    · exact ⟨Nat.pair 1 s, L, by simpa [EnumOp.union] using hs, hL⟩

def EnumOp.unionList : List EnumOp → EnumOp
  | [] => EnumOp.empty
  | W :: rest => W.union (EnumOp.unionList rest)

@[simp] theorem EnumOp.eval_unionList (Ws : List EnumOp) (A : NSet) (n : ℕ) :
    n ∈ (EnumOp.unionList Ws).eval A ↔ ∃ W ∈ Ws, n ∈ W.eval A := by
  induction Ws with
  | nil => simp [EnumOp.unionList]
  | cons W rest ih => simp [EnumOp.unionList, ih, or_and_right, exists_or]

def eraseSupport (F L : List ℕ) : List ℕ :=
  L.foldr (fun x acc => if x ∈ F then acc else x :: acc) []

@[simp] theorem mem_eraseSupport (F L : List ℕ) (x : ℕ) :
    x ∈ eraseSupport F L ↔ x ∈ L ∧ x ∉ F := by
  induction L with
  | nil => simp [eraseSupport]
  | cons y rest ih =>
    change x ∈ (if y ∈ F then eraseSupport F rest else y :: eraseSupport F rest) ↔
      x ∈ y :: rest ∧ x ∉ F
    by_cases hy : y ∈ F
    · simp [hy, ih]
      aesop
    · simp [hy, ih]
      aesop

theorem primrec_mem_fixed_list (F : List ℕ) : PrimrecPred (fun x : ℕ => x ∈ F) := by
  induction F with
  | nil => exact (Primrec.const false).of_eq (by simp)
  | cons y rest ih =>
    exact ((Primrec.eq.comp Primrec.id (Primrec.const y)).or ih).of_eq (by simp)

theorem primrec_eraseSupport (F : List ℕ) : Primrec (eraseSupport F) := by
  have hs : Primrec (fun p : ℕ × List ℕ => if p.1 ∈ F then p.2 else p.1 :: p.2) :=
    Primrec.ite ((primrec_mem_fixed_list F).comp Primrec.fst) Primrec.snd
      (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const []) (hs.comp Primrec.snd).to₂

def EnumOp.augment (W : EnumOp) (F : List ℕ) : EnumOp where
  enumerate s := (W.enumerate s).map (fun p => (p.1, eraseSupport F p.2))
  computable_enumerate := by
    have hm : Computable (fun p : Rule => (p.1, eraseSupport F p.2)) :=
      (Primrec.fst.pair ((primrec_eraseSupport F).comp Primrec.snd)).to_comp
    exact Computable.option_map W.computable_enumerate (hm.comp Computable.snd).to₂

@[simp] theorem EnumOp.eval_augment (W : EnumOp) (F : List ℕ) (A : NSet) :
    (W.augment F).eval A = W.eval ({x | x ∈ F} ∪ A) := by
  ext n
  constructor
  · rintro ⟨s, L, hs, hL⟩
    cases hp : W.enumerate s with
    | none => simp [EnumOp.augment, hp] at hs
    | some p =>
      cases p with
      | mk m K =>
        simp only [EnumOp.augment, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        refine ⟨s, K, hp, ?_⟩
        intro x hx
        by_cases hF : x ∈ F
        · exact Or.inl hF
        · exact Or.inr (hL x ((mem_eraseSupport F K x).mpr ⟨hx, hF⟩))
  · rintro ⟨s, K, hs, hK⟩
    refine ⟨s, eraseSupport F K, ?_, ?_⟩
    · simp [EnumOp.augment, hs]
    · intro x hx
      obtain ⟨hxK, hxF⟩ := (mem_eraseSupport F K x).mp hx
      exact (hK x hxK).resolve_left hxF

#print axioms EnumOp.eval_augment
#print axioms EnumOp.eval_unionList

end EnumerationResearch

/- ================== ComputableLists ================== -/

set_option linter.hashCommand false

namespace EnumerationResearch

private def prefixMap {α β : Type*} (f : α → β) (d : α) (L : List α) (n : ℕ) : List β :=
  Nat.rec [] (fun i acc => acc ++ [f (L.getD i d)]) n

private theorem prefixMap_eq {α β : Type*} (f : α → β) (d : α) (L : List α)
    (n : ℕ) (hn : n ≤ L.length) : prefixMap f d L n = (L.take n).map f := by
  induction n with
  | zero => simp [prefixMap]
  | succ n ih =>
    have hlt : n < L.length := by omega
    change prefixMap f d L n ++ [f (L.getD n d)] = (L.take (n+1)).map f
    rw [ih (by omega), List.take_succ, List.map_append,
      List.get?_eq_get hlt, List.getD_eq_get L d hlt]
    rfl

theorem computable_list_map {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited α] {f : α → β} (hf : Computable f) : Computable (List.map f) := by
  have hi : Computable (fun p : List α × (ℕ × List β) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hg : Computable (fun p : List α × (ℕ × List β) => p.1.getD p.2.1 default) :=
    (Primrec.list_getD default).to_comp.comp Computable.fst hi
  have ha : Computable (fun p : List α × (ℕ × List β) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep : Computable (fun p : List α × (ℕ × List β) =>
      p.2.2 ++ [f (p.1.getD p.2.1 default)]) :=
    Computable.list_concat.comp ha (hf.comp hg)
  have hrec := Computable.nat_rec Computable.list_length (Computable.const []) hstep.to₂
  apply hrec.of_eq
  intro L
  change prefixMap f default L L.length = L.map f
  simpa using prefixMap_eq f default L L.length (Nat.le_refl _)

theorem computable_list_map₂ {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Inhabited α] [Inhabited β] {f : α → β → γ}
    (hf : Computable₂ f) {g : α → List β} (hg : Computable g) :
    Computable (fun a => (g a).map (f a)) := by
  have htag : Primrec (fun p : α × List β => p.2.map (fun b => (p.1, b))) :=
    Primrec.list_map Primrec.snd ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).to₂
  have h := (computable_list_map hf).comp (htag.to_comp.comp (Computable.id.pair hg))
  apply h.of_eq
  intro a
  simp only [List.map_map]
  rfl

theorem computable_if {α β : Type*} [Primcodable α] [Primcodable β]
    (p : α → Prop) [DecidablePred p] {f g : α → β}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  apply (Computable.cond hp hf hg).of_eq
  intro a
  by_cases h : p a <;> simp [h]

theorem enumerable_range_is_re {α : Type*} [Primcodable α]
    {f : ℕ → Option α} (hf : Computable f) : RePred (fun a => ∃ s, f s = some a) := by
  classical
  have htest : Computable₂ (fun a s => decide (f s = some a)) :=
    (Primrec.eq.to_comp.comp (hf.comp Computable.snd)
      (Computable.option_some.comp Computable.fst)).to₂
  have hp := Partrec.rfind htest.partrec₂
  apply hp.dom_re.of_eq
  intro a
  simp [Nat.rfind_dom, Part.mem_some_iff]

#print axioms computable_list_map
#print axioms enumerable_range_is_re

end EnumerationResearch

/- ================== Composition ================== -/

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

/- ================== EnumerationPresentation ================== -/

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

/- ================== CountableOperators ================== -/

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

/- ================== Introenumerability ================== -/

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

/- ================== SeparationBase ================== -/

/-! Finite conditions for separating the two classes of enumeration degrees.
The first argument of the table is the older point or parameter.
All computations will be made by actual enumeration operators. -/

namespace EnumerationResearch.Separation
open Set

structure Tables where
  theta : ℕ → ℕ → NSet
  fresh : ∀ (D : NSet), D.Finite → ∀ P : ℕ → NSet,
    (∀ x ∈ D, (P x).Finite) →
    ∃ y : ℕ, (∀ x ∈ D, x < y) ∧ ∀ x ∈ D, theta x y = P x
  pairOp : EnumOp
  pair_spec : ∀ (X : NSet) (n : ℕ), n ∈ pairOp.eval X ↔
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ n ∈ theta x y

structure Cond (T : Tables) where
  G : NSet
  N : NSet
  S : ℕ → NSet
  P : ℕ → NSet
  fg : G.Finite
  fnn : N.Finite
  disj : ∀ x ∈ G, x ∉ N
  sub : ∀ x ∈ G, S x ⊆ G
  fp : ∀ x ∈ N, (P x).Finite
  safe : ∀ x ∈ G, ∀ y ∈ G, x < y → T.theta x y ⊆ G

variable {T : Tables}

/-- `Ext p q` reads from older to newer. Finite promises made by p
apply to all points acquired on the way to q. -/
structure Ext (p q : Cond T) : Prop where
  pos : p.G ⊆ q.G
  neg : p.N ⊆ q.N
  keepS : ∀ x ∈ p.G, q.S x = p.S x
  keepP : ∀ x ∈ p.N, q.P x = p.P x
  later : ∀ y ∈ q.G, y ∉ p.G → ∀ x ∈ p.G ∪ p.N, x < y
  cover : ∀ y ∈ q.G, y ∉ p.G → ∀ x ∈ p.G, p.S x ⊆ T.theta x y
  rows : ∀ y ∈ q.G, y ∉ p.G → ∀ m ∈ p.G, m ∉ q.S y →
    p.G ⊆ T.theta m y
  prescribe : ∀ y ∈ q.G, y ∉ p.G → ∀ x ∈ p.N,
    T.theta x y = p.P x

/-- A finite part of the positive condition that can be used as the
positive part of a new extension of p on the other side. -/
structure Shared (p q : Cond T) (n : ℕ) (C : NSet) : Prop where
  base : Ext p q
  old : p.G ⊆ C
  inside : C ⊆ q.G
  mark : n ∈ q.G
  omit : n ∉ C
  sub : ∀ x ∈ C, q.S x ⊆ C
  safe : ∀ x ∈ C, ∀ y ∈ C, x < y → T.theta x y ⊆ C

end EnumerationResearch.Separation

/- ================== SeparationTables ================== -/

/-! Universal table for the separation construction. Each natural number
stores a finite graph and a free padding coordinate, so that every finite
graph can be realized above an arbitrary bound. -/
set_option linter.hashCommand false

namespace EnumerationResearch.Separation
open Set Denumerable Encodable

private abbrev Entries := List (ℕ × ℕ)

private def graph (y : ℕ) : Entries := ofNat Entries y.unpair.2

private def theta (x y : ℕ) : NSet := {n | (x, n) ∈ graph y}

private theorem finite_graph (D : NSet) (hD : D.Finite) (P : ℕ → NSet)
    (hP : ∀ x ∈ D, (P x).Finite) :
    ∃ L : Entries, ∀ x ∈ D, ∀ n, (x, n) ∈ L ↔ n ∈ P x := by
  let E := ⋃ x ∈ D, (fun n => (x, n)) '' P x
  have hE : E.Finite := hD.biUnion (fun x hx => (hP x hx).image _)
  refine ⟨hE.toFinset.toList, ?_⟩
  intro x hx n
  rw [Finset.mem_toList, hE.mem_toFinset]
  constructor
  · intro h
    obtain ⟨z, _, a, ha, he⟩ := mem_iUnion₂.mp h
    cases he
    exact ha
  · intro h
    exact mem_iUnion₂.mpr ⟨x, hx, n, h, rfl⟩

private theorem fresh (D : NSet) (hD : D.Finite) (P : ℕ → NSet)
    (hP : ∀ x ∈ D, (P x).Finite) :
    ∃ y : ℕ, (∀ x ∈ D, x < y) ∧ ∀ x ∈ D, theta x y = P x := by
  obtain ⟨L, hL⟩ := finite_graph D hD P hP
  obtain ⟨b, hb⟩ := hD.bddAbove
  refine ⟨Nat.pair (b + 1) (encode L), ?_, ?_⟩
  · exact fun _ hx => lt_of_lt_of_le (Nat.lt_succ_of_le (hb hx)) (Nat.left_le_pair _ _)
  · intro x hx
    ext n
    simpa only [theta, mem_setOf_eq, graph, Nat.unpair_pair, ofNat_encode] using hL x hx n

private theorem graph_prim : Primrec graph :=
  (Primrec.ofNat Entries).comp (Primrec.snd.comp Primrec.unpair)

private theorem graph_mem {d : ℕ → ℕ × ℕ} {L : ℕ → Entries}
    (hd : Primrec d) (hL : Primrec L) :
    Primrec (fun s => decide (d s ∈ L s)) := by
  have hg : Primrec (fun p : (ℕ × ℕ) × Entries =>
      p.2.foldr (fun x acc => decide (p.1 = x) || acc) false) :=
    Primrec.list_foldr Primrec.snd (Primrec.const false)
      (Primrec.or.comp
        (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  apply (hg.comp (hd.pair hL)).of_eq
  intro s
  change (L s).foldr (fun x acc => decide (d s = x) || acc) false = decide (d s ∈ L s)
  induction L s with
  | nil => rfl
  | cons x rest ih => simp only [List.foldr_cons, List.mem_cons, Bool.decide_or, ih]

private def pairOp : EnumOp where
  enumerate s :=
    let x := s.unpair.2.unpair.1
    let y := s.unpair.1
    let n := s.unpair.2.unpair.2
    if x < y ∧ (x, n) ∈ graph y then some (n, [x, y]) else none
  computable_enumerate := by
    have hy := Primrec.fst.comp Primrec.unpair
    have hv := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    have hx := Primrec.fst.comp hv
    have hn := Primrec.snd.comp hv
    have htest := graph_mem (hx.pair hn) (graph_prim.comp hy)
    exact computable_if _ (by simpa only [Bool.decide_and] using
        (Primrec.and.comp (Primrec.nat_lt.comp hx hy) htest).to_comp)
      (Primrec.option_some.comp (hn.pair (Primrec.list_cons.comp hx
        (Primrec.list_cons.comp hy (Primrec.const []))))).to_comp
      (Computable.const none)

private theorem pair_spec (X : NSet) (n : ℕ) :
    n ∈ pairOp.eval X ↔ ∃ x ∈ X, ∃ y ∈ X, x < y ∧ n ∈ theta x y := by
  constructor
  · rintro ⟨s, L, hs, hL⟩
    simp only [pairOp] at hs
    split_ifs at hs with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ⟨_, hL _ (List.mem_cons_self _ _), _, hL _ (by simp), h⟩
  · rintro ⟨x, hx, y, hy, hxy, hn⟩
    refine ⟨Nat.pair y (Nat.pair x n), [x, y], ?_, ?_⟩
    · simp only [pairOp, Nat.unpair_pair]
      exact if_pos ⟨hxy, hn⟩
    · simpa using And.intro hx hy


/-- The computable table realizes all finite profiles, and its pair outputs
are witnessed by an actual enumeration operator. -/
theorem tables_exist : Nonempty Tables :=
  ⟨⟨theta, fresh, pairOp, pair_spec⟩⟩

#print axioms tables_exist
end EnumerationResearch.Separation

/- ================== SeparationBasics ================== -/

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

/- ================== SeparationCopy ================== -/

/-! A shared finite set can be made into the whole positive set of
a new extension of the root. Every subsequent extension on that side
can be incorporated in the current condition while enlarging the
shared set. Only commitments at the root must survive a reset. -/

namespace EnumerationResearch.Separation
open Set

variable {T : Tables} {p q : Cond T} {n : ℕ} {C : NSet}

theorem Shared.reset (h : Shared p q n C) :
    ∃ r : Cond T, Ext p r ∧ r.G = C ∧ n ∈ r.N ∧
      ∀ t : Cond T, Ext r t → ∃ u : Cond T, Ext q u ∧ Shared p u n t.G := by
  classical
  -- Outside the root all shared points now promise the whole of C.
  -- Current exclusive points become negative with payload q.G.
  let r : Cond T := {
    G := C
    N := q.N ∪ (q.G \ C)
    S := fun x => if x ∈ p.G then p.S x else C
    P := fun x => if x ∈ q.N then q.P x else q.G
    fg := q.fg.subset h.inside
    fnn := q.fnn.union (q.fg.subset (diff_subset _ _))
    disj := by
      rintro x hx (hn | hn)
      · exact q.disj x (h.inside hx) hn
      · exact hn.2 hx
    sub := by
      intro x _
      dsimp only
      split
      · exact (p.sub x ‹x ∈ p.G›).trans h.old
      · exact Subset.rfl
    fp := by
      intro x _
      dsimp only
      split
      · exact q.fp x ‹x ∈ q.N›
      · exact q.fg
    safe := h.safe
  }
  have hr : Ext p r := {
    pos := h.old
    neg := fun _ hx => Or.inl (h.base.neg hx)
    keepS := by
      intro x hx
      exact if_pos hx
    keepP := by
      intro x hx
      exact (if_pos (h.base.neg hx)).trans (h.base.keepP x hx)
    later := fun y hy => h.base.later y (h.inside hy)
    cover := fun y hy => h.base.cover y (h.inside hy)
    rows := by
      intro y _ hnew m hm hmissing
      have hs : r.S y = C := if_neg hnew
      exact False.elim (hmissing (hs.symm ▸ h.old hm))
    prescribe := fun y hy => h.base.prescribe y (h.inside hy)
  }
  have oldNeg : q.N ⊆ r.N := fun _ hx => Or.inl hx
  have exclusive (x : ℕ) (hx : x ∈ q.G) (hc : x ∉ C) : x ∈ r.N :=
    Or.inr ⟨hx, hc⟩
  have prior (x : ℕ) (hx : x ∈ q.G) : x ∈ r.G ∪ r.N := by
    by_cases hc : x ∈ C
    · exact Or.inl hc
    · exact Or.inr (exclusive x hx hc)
  have hn : n ∈ r.N := exclusive n h.mark h.omit
  refine ⟨r, hr, rfl, hn, ?_⟩
  intro t ht
  have sharedOld (x : ℕ) (hx : x ∈ q.G) (hxt : x ∈ t.G) : x ∈ C :=
    by
      by_contra hc
      exact t.disj x hxt (ht.neg (exclusive x hx hc))
  have payload (x : ℕ) (hx : x ∈ q.G) (hc : x ∉ C)
      (y : ℕ) (hy : y ∈ t.G) (hnew : y ∉ C) :
      T.theta x y = q.G := by
    have ha := ht.prescribe y hy hnew x (exclusive x hx hc)
    exact ha.trans (if_neg (q.disj x hx))
  -- All newly shared points promise t.G on the current side.
  let u : Cond T := {
    G := q.G ∪ t.G
    N := q.N
    S := fun x => if x ∈ q.G then q.S x else t.G
    P := q.P
    fg := q.fg.union t.fg
    fnn := q.fnn
    disj := by
      rintro x (hx | hx) hnq
      · exact q.disj x hx hnq
      · exact t.disj x hx (ht.neg (oldNeg hnq))
    sub := by
      intro x _
      dsimp only
      split
      · exact (q.sub x ‹x ∈ q.G›).trans (subset_union_left _ _)
      · exact subset_union_right _ _
    fp := q.fp
    safe := by
      intro x hx y hy hxy
      by_cases hyq : y ∈ q.G
      · have hxq : x ∈ q.G := by
          by_contra hnew
          have hxt : x ∈ t.G := hx.resolve_left hnew
          have hxc : x ∉ C := fun hm => hnew (h.inside hm)
          exact (not_lt_of_ge hxy.le) (ht.later x hxt hxc y (prior y hyq))
        exact (q.safe x hxq y hyq hxy).trans (subset_union_left _ _)
      · have hyt : y ∈ t.G := hy.resolve_left hyq
        have hyc : y ∉ C := fun hm => hyq (h.inside hm)
        by_cases hxt : x ∈ t.G
        · exact (t.safe x hxt y hyt hxy).trans (subset_union_right _ _)
        · have hxq : x ∈ q.G := hx.resolve_right hxt
          have hxc : x ∉ C := fun hm => hxt (ht.pos hm)
          rw [payload x hxq hxc y hyt hyc]
          exact subset_union_left _ _
  }
  have hu : Ext q u := {
    pos := subset_union_left _ _
    neg := Subset.rfl
    keepS := fun _ hx => if_pos hx
    keepP := fun _ _ => rfl
    later := by
      intro y hy hnew x hx
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hm => hnew (h.inside hm)
      apply ht.later y hyt hyc
      rcases hx with hq | hq
      · exact prior x hq
      · exact Or.inr (oldNeg hq)
    cover := by
      intro y hy hnew x hx
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hm => hnew (h.inside hm)
      by_cases hxc : x ∈ C
      · have hxcov := ht.cover y hyt hyc x hxc
        by_cases hxp : x ∈ p.G
        · rw [h.base.keepS x hxp, ← hr.keepS x hxp]
          exact hxcov
        · have hs : r.S x = C := if_neg hxp
          rw [hs] at hxcov
          exact (h.sub x hxc).trans hxcov
      · rw [payload x hx hxc y hyt hyc]
        exact q.sub x hx
    rows := by
      intro y hy hnew m hm hmissing
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hx => hnew (h.inside hx)
      have hs : u.S y = t.G := if_neg hnew
      rw [hs] at hmissing
      have hmc : m ∉ C := fun hx => hmissing (ht.pos hx)
      exact (payload m hm hmc y hyt hyc).symm.subset
    prescribe := by
      intro y hy hnew x hx
      have hyt : y ∈ t.G := hy.resolve_left hnew
      have hyc : y ∉ C := fun hm => hnew (h.inside hm)
      have ha := ht.prescribe y hyt hyc x (oldNeg hx)
      exact ha.trans (if_pos hx)
  }
  refine ⟨u, hu, ?_⟩
  exact {
    base := h.base.trans hu
    old := h.old.trans ht.pos
    inside := subset_union_right _ _
    mark := hu.pos h.mark
    omit := fun hm => t.disj n hm (ht.neg hn)
    sub := by
      intro x hx
      by_cases hq : x ∈ q.G
      · rw [hu.keepS x hq]
        exact (h.sub x (sharedOld x hq hx)).trans ht.pos
      · have hs : u.S x = t.G := if_neg hq
        exact hs.subset
    safe := t.safe
  }

end EnumerationResearch.Separation

/- ================== SeparationGrowth ================== -/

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

/- ================== SeparationRequirements ================== -/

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

/- ================== SeparationSchedule ================== -/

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

/- ================== SeparationLimit ================== -/

/-! Recovery from the limit of a chain and the degree-level diagonal argument. -/

set_option linter.hashCommand false

namespace EnumerationResearch.Separation
open Set

variable {T : Tables}

private theorem later_input {X : NSet} (hi : X.Infinite) (b : ℕ) :
    ∃ y ∈ X, b < y := by
  obtain ⟨y, hy, hout⟩ := hi.exists_not_mem_finset (Finset.range (b + 1))
  exact ⟨y, hy, Nat.lt_of_succ_le (not_lt.mp (fun h => hout (Finset.mem_range.mpr h)))⟩

theorem pair_safe (p : ℕ → Cond T) (hp : ∀ i j, i ≤ j → Ext (p i) (p j))
    {X : NSet} (hs : X ⊆ ⋃ i, (p i).G) : T.pairOp.eval X ⊆ ⋃ i, (p i).G := by
  intro n hn
  obtain ⟨x, hx, y, hy, hxy, ht⟩ := (T.pair_spec X n).mp hn
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨j, hyj⟩ := mem_iUnion.mp (hs hy)
  have hxm := (hp i (max i j) (le_max_left _ _)).pos hxi
  have hym := (hp j (max i j) (le_max_right _ _)).pos hyj
  exact mem_iUnion.mpr ⟨max i j, (p (max i j)).safe x hxm y hym hxy ht⟩

/-- If a pair computation misses a true label m, all promises on the
input omit m. Adjoining this one label therefore recovers the entire
limit by the very same pair operator. -/
theorem chain_advice (p : ℕ → Cond T) (hp : ∀ i j, i ≤ j → Ext (p i) (p j))
    (_hi : (⋃ i, (p i).G).Infinite) :
    ∀ X : NSet, X.Infinite → X ⊆ (⋃ i, (p i).G) →
      ∀ m ∈ (⋃ i, (p i).G), m ∉ T.pairOp.eval X →
        T.pairOp.eval (insert m X) = ⋃ i, (p i).G := by
  intro X hX hs m hm hmiss
  have hinsert : insert m X ⊆ ⋃ i, (p i).G := insert_subset hm hs
  refine Subset.antisymm (pair_safe p hp hinsert) ?_
  obtain ⟨i, hmi⟩ := mem_iUnion.mp hm
  have omitted (k : ℕ) (x : ℕ) (hx : x ∈ X) (hxk : x ∈ (p k).G) :
      m ∉ (p k).S x := by
    intro hsx
    obtain ⟨c, hc⟩ := (p k).fg.bddAbove
    obtain ⟨y, hy, hcy⟩ := later_input hX c
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hs hy)
    have hyg := (hp j (max k j) (le_max_right _ _)).pos hyj
    have hout : y ∉ (p k).G := fun h => (not_le.mpr hcy) (hc h)
    have ht := (hp k (max k j) (le_max_left _ _)).cover y hyg hout x hxk hsx
    exact hmiss ((T.pair_spec X m).mpr ⟨x, hx, y, hy, lt_of_le_of_lt (hc hxk) hcy, ht⟩)
  intro n hn
  obtain ⟨j, hnj⟩ := mem_iUnion.mp hn
  let k := max i j
  have hmk := (hp i k (le_max_left _ _)).pos hmi
  have hnk := (hp j k (le_max_right _ _)).pos hnj
  obtain ⟨c, hc⟩ := (p k).fg.bddAbove
  obtain ⟨y, hy, hcy⟩ := later_input hX c
  obtain ⟨l, hyl⟩ := mem_iUnion.mp (hs hy)
  have hyg := (hp l (max k l) (le_max_right _ _)).pos hyl
  have hout : y ∉ (p k).G := fun h => (not_le.mpr hcy) (hc h)
  have hr := (hp k (max k l) (le_max_left _ _)).rows y hyg hout m hmk
    (omitted _ y hy hyg)
  exact (T.pair_spec (insert m X) n).mpr
    ⟨m, mem_insert m X, y, mem_insert_of_mem _ hy, lt_of_le_of_lt (hc hmk) hcy, hr hnk⟩

theorem chain_intro (p : ℕ → Cond T) (hp : ∀ i j, i ≤ j → Ext (p i) (p j))
    (hi : (⋃ i, (p i).G).Infinite) : Introenumerable (⋃ i, (p i).G) := by
  refine ⟨hi, ?_⟩
  intro X hX hs
  by_cases heq : (⋃ i, (p i).G) ⊆ T.pairOp.eval X
  · exact ⟨T.pairOp, Subset.antisymm (pair_safe p hp hs) heq⟩
  obtain ⟨m, hm, hmiss⟩ := Set.not_subset.mp heq
  refine ⟨T.pairOp.augment [m], ?_⟩
  rw [EnumOp.eval_augment]
  have hset : {x | x ∈ [m]} ∪ X = insert m X := by ext x; simp
  rw [hset]
  exact chain_advice p hp hi X hX hs m hm hmiss

/-- Any uniformly introenumerable member of this degree would yield a
pair of enumeration operators violating the diagonal hypothesis. -/
theorem no_ui_of_diagonal {A : NSet}
    (hd : ∀ W J : EnumOp, (W.eval A).Infinite →
      ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval A ∧ J.eval Y ≠ A) :
    ∀ B : NSet, B ≤ₑ A → A ≤ₑ B → ¬ UniformlyIntroenumerable B := by
  rintro B ⟨W, hW⟩ ⟨V, hV⟩ ⟨hi, U, hU⟩
  obtain ⟨Y, hy, hsub, hne⟩ := hd W (V.compose U) (by rwa [hW])
  rw [hW] at hsub
  apply hne
  rw [EnumOp.eval_compose, hU Y hy hsub, hV]

#print axioms chain_advice
#print axioms chain_intro
#print axioms no_ui_of_diagonal

end EnumerationResearch.Separation

/- ================== SeparationDiagonal ================== -/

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

/- ================== Separation ================== -/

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

/- ================== SeparationClosure ================== -/

/-! Consequences of one-parameter recovery and the diagonal property.
The third iterate stabilizes on every infinite subset of the separating set.
Proper fixed points form an infinite almost disjoint family. -/

set_option linter.hashCommand false

namespace EnumerationResearch
open Set

/-- The four conclusions of the one-parameter separation theorem. -/
structure AdviceWitness (A : NSet) (Θ : EnumOp) : Prop where
  introenum : Introenumerable A
  safe : Θ.eval A ⊆ A
  advice : ∀ X : NSet, X.Infinite → X ⊆ A →
    ∀ m ∈ A, m ∉ Θ.eval X → Θ.eval (insert m X) = A
  diagonal : ∀ W J : EnumOp, (W.eval A).Infinite →
    ∃ Y : NSet, Y.Infinite ∧ Y ⊆ W.eval A ∧ J.eval Y ≠ A

theorem advice_witness_exists : ∃ (A : NSet) (Θ : EnumOp), AdviceWitness A Θ := by
  obtain ⟨A, Θ, hi, hs, ha, hd⟩ := separation_with_one_parameter
  exact ⟨A, Θ, hi, hs, ha, hd⟩

/-- An infinite proper subset of A fixed by Θ. -/
structure ProperFixed (A : NSet) (Θ : EnumOp) (B : NSet) : Prop where
  inf : B.Infinite
  sub : B ⊆ A
  ne : B ≠ A
  fixed : Θ.eval B = B

namespace AdviceWitness
variable {A X B C : NSet} {Θ : EnumOp} (h : AdviceWitness A Θ)


theorem preserves (hx : X ⊆ A) : Θ.eval X ⊆ A :=
  (Θ.monotone hx).trans h.safe

/-- A missing input element could be adjoined without changing the input. -/
theorem extensive (hi : X.Infinite) (hx : X ⊆ A) : X ⊆ Θ.eval X := by
  intro m hm
  by_contra hmiss
  have he := h.advice X hi hx m (hx hm) hmiss
  rw [insert_eq_of_mem hm] at he
  exact hmiss (he.symm ▸ hx hm)

theorem fixed_top : Θ.eval A = A :=
  Subset.antisymm h.safe (h.extensive h.introenum.1 Subset.rfl)

/-- Any new element at the second step supplies the missing parameter
for the original input, so the third step gives all of A. -/
theorem third_of_new (hi : X.Infinite) (hx : X ⊆ A) {m : ℕ}
    (hm : m ∈ Θ.eval (Θ.eval X)) (hn : m ∉ Θ.eval X) :
    Θ.eval (Θ.eval (Θ.eval X)) = A := by
  have hs := h.extensive hi hx
  have hsub := h.preserves (h.preserves hx)
  refine Subset.antisymm (h.preserves hsub) ?_
  have he := h.advice X hi hx m (hsub hm) hn
  exact he ▸ Θ.monotone (insert_subset hm (hs.trans (Θ.monotone hs)))

theorem third_dichotomy (hi : X.Infinite) (hx : X ⊆ A) :
    Θ.eval (Θ.eval (Θ.eval X)) = A ∨
      (ProperFixed A Θ (Θ.eval X) ∧ Θ.eval (Θ.eval (Θ.eval X)) = Θ.eval X) := by
  by_cases he : Θ.eval (Θ.eval (Θ.eval X)) = A
  · exact Or.inl he
  have hfix : Θ.eval (Θ.eval X) = Θ.eval X := by
    refine Subset.antisymm ?_ (Θ.monotone (h.extensive hi hx))
    intro m hm
    by_contra hn
    exact he (h.third_of_new hi hx hm hn)
  have he' : Θ.eval (Θ.eval (Θ.eval X)) = Θ.eval X := by rw [hfix, hfix]
  exact Or.inr ⟨⟨hi.mono (h.extensive hi hx), h.preserves hx,
    fun e => he (he'.trans e), hfix⟩, he'⟩

theorem third_fixed (hi : X.Infinite) (hx : X ⊆ A) :
    Θ.eval (Θ.eval (Θ.eval (Θ.eval X))) = Θ.eval (Θ.eval (Θ.eval X)) := by
  rcases h.third_dichotomy hi hx with he | ⟨hb, he⟩
  · rw [he, h.fixed_top]
  · rw [he, hb.fixed]

/-- The same Θ uniformly recovers each proper fixed point on every
infinite subset of that point. -/
theorem recovers_fixed (hb : ProperFixed A Θ B) (hi : X.Infinite) (hx : X ⊆ B) :
    Θ.eval X = B := by
  refine Subset.antisymm ((Θ.monotone hx).trans hb.fixed.subset) ?_
  intro m hm
  by_contra hn
  have he := h.advice X hi (hx.trans hb.sub) m (hb.sub hm) hn
  apply hb.ne
  refine Subset.antisymm hb.sub ?_
  exact he ▸ (Θ.monotone (insert_subset hm hx)).trans hb.fixed.subset

theorem fixed_uniform (hb : ProperFixed A Θ B) : UniformlyIntroenumerable B :=
  ⟨hb.inf, Θ, fun _ hi hx => h.recovers_fixed hb hi hx⟩

theorem fixed_not_below (hb : ProperFixed A Θ B) : ¬ B ≤ₑ A :=
  fun hba => Separation.no_ui_of_diagonal h.diagonal B hba
    (h.introenum.2 B hb.inf hb.sub) (h.fixed_uniform hb)

theorem fixed_almost_disjoint (hb : ProperFixed A Θ B) (hc : ProperFixed A Θ C)
    (hne : B ≠ C) : (B ∩ C).Finite := by
  by_contra hi
  exact hne ((h.recovers_fixed hb hi (inter_subset_left _ _)).symm.trans
    (h.recovers_fixed hc hi (inter_subset_right _ _)))

/-- The third iterate works uniformly on all infinite inputs below A
in the enumeration degrees. -/
theorem third_of_reducible (hi : X.Infinite) (hx : X ⊆ A) (hr : X ≤ₑ A) :
    Θ.eval (Θ.eval (Θ.eval X)) = A := by
  rcases h.third_dichotomy hi hx with he | ⟨hb, _⟩
  · exact he
  · exact False.elim (h.fixed_not_below hb (EnumReducible.trans ⟨Θ, rfl⟩ hr))

theorem third_can_fail :
    ∃ X : NSet, X.Infinite ∧ X ⊆ A ∧ Θ.eval (Θ.eval (Θ.eval X)) ≠ A := by
  have hi : (EnumOp.identity.eval A).Infinite := by
    rw [EnumOp.eval_identity]
    exact h.introenum.1
  simpa only [EnumOp.eval_identity, EnumOp.eval_compose] using
    h.diagonal EnumOp.identity (Θ.compose (Θ.compose Θ)) hi

/-- Any prescribed finite part of A is contained in some proper fixed
point meeting X infinitely often, for every infinite X below A. -/
theorem fixed_through_finite (hi : X.Infinite) (hx : X ⊆ A) (hr : X ≤ₑ A)
    {F : NSet} (hf : F.Finite) (hfa : F ⊆ A) :
    ∃ B : NSet, ProperFixed A Θ B ∧ F ⊆ B ∧ (X ∩ B).Infinite := by
  obtain ⟨W, hw⟩ := hr
  let L := hf.toFinset.toList
  have hl : {x | x ∈ L} = F := by
    ext x
    simp only [L, mem_setOf_eq, Finset.mem_toList, hf.mem_toFinset]
  obtain ⟨Y, hy, hsub, hne⟩ :=
    h.diagonal W ((Θ.compose (Θ.compose Θ)).augment L) (by rwa [hw])
  rw [hw] at hsub
  rw [EnumOp.eval_augment, hl, EnumOp.eval_compose, EnumOp.eval_compose] at hne
  have hui : (F ∪ Y).Infinite := hy.mono (subset_union_right _ _)
  have hus : F ∪ Y ⊆ A := union_subset hfa (hsub.trans hx)
  obtain ⟨hb, _⟩ := (h.third_dichotomy hui hus).resolve_left hne
  have hinc := h.extensive hui hus
  exact ⟨Θ.eval (F ∪ Y), hb, (subset_union_left _ _).trans hinc,
    hy.mono (subset_inter hsub ((subset_union_right _ _).trans hinc))⟩

/-- If there were only finitely many proper fixed points, choosing one
omission from each would contradict the preceding theorem. -/
theorem infinitely_many_fixed : {B : NSet | ProperFixed A Θ B}.Infinite := by
  classical
  let P := {B : NSet | ProperFixed A Θ B}
  intro hfin
  have miss (B : NSet) (hb : B ∈ P) : ∃ n ∈ A, n ∉ B :=
    Set.not_subset.mp (fun ha => hb.ne (Subset.antisymm hb.sub ha))
  let z (B : NSet) := if hb : B ∈ P then Classical.choose (miss B hb) else 0
  have hz (B : NSet) (hb : B ∈ P) : z B ∈ A ∧ z B ∉ B := by
    simp only [z, dif_pos hb]
    exact Classical.choose_spec (miss B hb)
  have hs : z '' P ⊆ A := by
    rintro _ ⟨B, hb, rfl⟩
    exact (hz B hb).1
  obtain ⟨B, hb, hsub, _⟩ := h.fixed_through_finite h.introenum.1
    Subset.rfl (EnumReducible.refl A) (hfin.image z) hs
  exact (hz B hb).2 (hsub ⟨B, hb, rfl⟩)

end AdviceWitness

#print axioms advice_witness_exists
#print axioms AdviceWitness.third_fixed
#print axioms AdviceWitness.fixed_not_below
#print axioms AdviceWitness.fixed_almost_disjoint
#print axioms AdviceWitness.third_of_reducible
#print axioms AdviceWitness.third_can_fail
#print axioms AdviceWitness.fixed_through_finite
#print axioms AdviceWitness.infinitely_many_fixed

end EnumerationResearch

#check EnumerationResearch.introenumerable_degree_without_uniform_representative
#print axioms EnumerationResearch.introenumerable_degree_without_uniform_representative
