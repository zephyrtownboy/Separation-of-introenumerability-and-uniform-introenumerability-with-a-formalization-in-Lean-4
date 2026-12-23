import Research.SeparationBase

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
