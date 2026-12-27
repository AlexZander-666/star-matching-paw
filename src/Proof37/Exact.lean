import Proof37.Lower

/-! # Exact Ramsey number in the parameter range of the question -/

set_option autoImplicit false

namespace Proof37

/-- The precise positive threshold. The order is sufficient and every smaller order fails. -/
theorem threshold (t m N : ℕ) (ht : 4 ≤ t) (hm : 3 ≤ m) :
    Forces t m N ↔ max (2 * m + t) (2 * t + m) ≤ N :=
  ⟨lower ht hm, fun h ↦
    have hpos : 0 < N := by omega
    ⟨hpos,fun P ↦ P.upper ht (h.trans_eq (Nat.card_fin N).symm)⟩⟩

/-- Answer to Guo–Zhang §5 on the full specified domain. -/
theorem exact_ramsey (t m : ℕ) (ht : 4 ≤ t) (hm : 3 ≤ m) :
    IsLeast {N : ℕ | Forces t m N} (max (2 * m + t) (2 * t + m)) :=
  ⟨(threshold t m _ ht hm).mpr le_rfl,fun {_} h ↦ lower ht hm h⟩

end Proof37
