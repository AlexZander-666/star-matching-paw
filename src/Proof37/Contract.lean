import Proof37.Original

/-! # Independent statement of the original quantifiers

The only problem-specific type used in the statement is the three-element colour type.
Thus there is no correctness or matching hypothesis on a colouring.
-/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Colour
open scoped Sym2

/-- Expanding all the problem-specific predicates gives the following assignment of types. -/
theorem statement (t m : ℕ) (ht : 4 ≤ t) (hm : 3 ≤ m) :
    IsLeast {N : ℕ | 0 < N ∧
      ∀ c : (⊤ : SimpleGraph (Fin N)).edgeSet → Colour,
        let edge := fun (k : Colour) (x y : Fin N) ↦
          ∃ h : s(x,y) ∈ (⊤ : SimpleGraph (Fin N)).edgeSet, c ⟨s(x,y),h⟩ = k
        (∃ x : Fin N, ∃ l : Fin t ↪ Fin N, ∀ i, edge red x (l i)) ∨
        (∃ e : (Fin m × Bool) ↪ Fin N, ∀ i, edge green (e (i,false)) (e (i,true))) ∨
        (∃ x y z w : Fin N, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
          edge blue x y ∧ edge blue x z ∧ edge blue y z ∧ edge blue x w)}
      (max (2 * m + t) (2 * t + m)) :=
  Original.ramsey t m ht hm

end Proof37
