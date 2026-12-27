import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! # Exact three-colour Ramsey number for a star, matching, and pendant triangle

All copies are ordinary subgraphs. The two lists of matching endpoints are each injective
and have disjoint ranges. The blue copy has no non-edge requirements.
-/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Function Set

variable {V : Type*}

/-- Exactly m disjoint edges, with an orientation chosen on each edge. -/
def Matching (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ a b : Fin m → V, Injective a ∧ Injective b ∧ (∀ i j, a i ≠ b j) ∧
    ∀ i, G.Adj (a i) (b i)

/-- The graph left after deleting U, preserving isolates. -/
abbrev Rest (G : SimpleGraph V) (U : Set V) := G.induce Uᶜ

/-- Odd components only. -/
noncomputable abbrev oddCount (G : SimpleGraph V) (U : Set V) := (Rest G U).oddComponents.ncard

/-- Three colours on unordered pairs of distinct vertices. Diagonal entries are ignored. -/
inductive Colour where
  | red
  | green
  | blue
  deriving DecidableEq

open Colour

/-- Symmetry off the diagonal is enough, since equality on the diagonal is automatic. -/
structure Painting (V : Type*) where
  col : V → V → Colour
  symm : ∀ x y, col x y = col y x

namespace Painting

variable (P : Painting V)

/-- Graph of one colour, with all original vertices. -/
def graph (c : Colour) : SimpleGraph V where
  Adj x y := x ≠ y ∧ P.col x y = c
  symm.symm x y h := ⟨h.1.symm, (P.symm y x).trans h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- A star with t distinct leaves, without restrictions on edges between leaves. -/
def Star (t : ℕ) : Prop :=
  ∃ x : V, ∃ f : Fin t → V, Injective f ∧ ∀ i, (P.graph red).Adj x (f i)

/-- Blue triangle x,y,z and fourth vertex w incident to x. -/
def Paw : Prop :=
  ∃ x y z w : V, (P.graph blue).Adj x y ∧ (P.graph blue).Adj x z ∧
    (P.graph blue).Adj y z ∧ (P.graph blue).Adj x w ∧ w ≠ y ∧ w ≠ z

/-- The three alternatives in the Ramsey problem. -/
def Hit (t m : ℕ) : Prop := P.Star t ∨ Matching (P.graph green) m ∨ P.Paw

end Painting

/-- A positive order for which every three-colouring has a required subgraph. -/
def Forces (t m N : ℕ) : Prop :=
  0 < N ∧ ∀ P : Painting (Fin N), P.Hit t m

/-- The predicted exact order. -/
def bound (t m : ℕ) := max (2 * m + t) (2 * t + m)

end Proof37
