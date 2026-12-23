import Research.Introenumerability
import Research.CountableOperators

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
