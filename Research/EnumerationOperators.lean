import Mathlib.Computability.Halting
import Mathlib.Data.Set.Finite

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
