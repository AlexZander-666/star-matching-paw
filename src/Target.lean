import Proof37

open SimpleGraph Proof37 Proof37.Colour
open scoped Sym2

/-- Ramsey property at its first positive order for ordinary (not induced) copies. -/
def StarMatchingPaw : Prop :=
  ∀ (t m : ℕ), 4 ≤ t → 3 ≤ m →
    IsLeast {n : ℕ | 0 < n ∧
      ∀ f : (⊤ : SimpleGraph (Fin n)).edgeSet → Colour,
        let E := fun (k : Colour) (x y : Fin n) ↦
          ∃ p : s(x,y) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, f ⟨s(x,y),p⟩ = k
        (∃ u : Fin n, ∃ l : Fin t ↪ Fin n, ∀ i, E red u (l i)) ∨
        (∃ l : (Fin m × Bool) ↪ Fin n, ∀ i, E green (l (i,false)) (l (i,true))) ∨
        (∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          E blue a b ∧ E blue a c ∧ E blue b c ∧ E blue a d)}
      (max (2*m+t) (2*t+m))

example : StarMatchingPaw := Proof37.statement
