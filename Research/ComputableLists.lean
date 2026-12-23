import Mathlib.Computability.Halting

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
