import Proof37.Obstructions

/-! # The two lower colourings of Guo–Zhang, Theorem 3 -/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Set Function Sum Colour

abbrev First (t m : ℕ) := Fin t ⊕ Fin (2 * m - 1)
abbrev Second (t m : ℕ) := (Fin t ⊕ Fin t) ⊕ Fin (m - 1)

/-- A red t-clique, a green (2m−1)-clique, and blue cross edges. -/
def first (t m : ℕ) : Painting (First t m) where
  col
    | inl _, inl _ => red
    | inr _, inr _ => green
    | _, _ => blue
  symm
    | inl _, inl _ | inl _, inr _ | inr _, inl _ | inr _, inr _ => rfl

/-- Two red t-cliques with blue edges between them. The last m−1 vertices meet
only green edges. -/
def second (t m : ℕ) : Painting (Second t m) where
  col
    | inl (inl _), inl (inl _) | inl (inr _), inl (inr _) => red
    | inl _, inl _ => blue
    | _, _ => green
  symm
    | inl (inl _), inl (inl _) | inl (inr _), inl (inr _)
    | inl (inl _), inl (inr _) | inl (inr _), inl (inl _)
    | inl (inl _), inr _ | inl (inr _), inr _
    | inr _, inl (inl _) | inr _, inl (inr _) | inr _, inr _ => rfl

variable {t m : ℕ}

theorem first_no_star (ht : 4 ≤ t) : ¬(first t m).Star t :=
  have hpos : 1 ≤ t := by omega
  no_star fun
    | inl x =>
      ⟨range (inl : Fin t → First t m),
        ((ncard_range_of_injective inl_injective).trans (Nat.card_fin _)).le,
        ⟨x,rfl⟩,fun
          | inl y, _ => ⟨y,rfl⟩
          | inr _, h => nomatch h⟩
    | inr x =>
      ⟨{inr x},(ncard_singleton _).le.trans hpos,rfl,fun
        | inl _, h | inr _, h => nomatch h⟩

theorem first_no_paw (t m : ℕ) : ¬(first t m).Paw :=
  no_paw Sum.isLeft fun
    | inl _, inl _, h | inr _, inr _, h => nomatch h
    | inl _, inr _, _ | inr _, inl _, _ => Bool.noConfusion

theorem first_no_matching (t : ℕ) (hm : 3 ≤ m) : ¬Matching ((first t m).graph green) m :=
  let S := range (inr : Fin (2 * m - 1) → First t m)
  have hc : S.ncard = 2 * m - 1 :=
    (ncard_range_of_injective inr_injective).trans (Nat.card_fin _)
  no_match_inside S (by omega) fun
    | inr x, inr y, _ => ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    | inl _, inl _, h | inl _, inr _, h | inr _, inl _, h => nomatch h

theorem second_no_star (ht : 4 ≤ t) : ¬(second t m).Star t :=
  have hpos : 1 ≤ t := by omega
  no_star fun
    | inl (inl x) =>
      ⟨range ((inl ∘ inl) : Fin t → Second t m),
        ((ncard_range_of_injective (inl_injective.comp inl_injective)).trans (Nat.card_fin _)).le,
        ⟨x,rfl⟩,fun
          | inl (inl y), _ => ⟨y,rfl⟩
          | inl (inr _), h | inr _, h => nomatch h⟩
    | inl (inr x) =>
      ⟨range ((inl ∘ inr) : Fin t → Second t m),
        ((ncard_range_of_injective (inl_injective.comp inr_injective)).trans (Nat.card_fin _)).le,
        ⟨x,rfl⟩,fun
          | inl (inr y), _ => ⟨y,rfl⟩
          | inl (inl _), h | inr _, h => nomatch h⟩
    | inr x =>
      ⟨{inr x},(ncard_singleton _).le.trans hpos,rfl,fun
        | inl (inl _), h | inl (inr _), h | inr _, h => nomatch h⟩

theorem second_no_paw (t m : ℕ) : ¬(second t m).Paw :=
  no_paw (Sum.elim Sum.isLeft (fun _ ↦ false)) fun
    | inl (inl _), inl (inr _), _ | inl (inr _), inl (inl _), _ => Bool.noConfusion
    | inl (inl _), inl (inl _), h | inl (inr _), inl (inr _), h
    | inl (inl _), inr _, h | inl (inr _), inr _, h
    | inr _, inl (inl _), h | inr _, inl (inr _), h | inr _, inr _, h => nomatch h

theorem second_no_matching (t : ℕ) (hm : 3 ≤ m) : ¬Matching ((second t m).graph green) m :=
  let S := range (inr : Fin (m - 1) → Second t m)
  have hc : S.ncard = m - 1 :=
    (ncard_range_of_injective inr_injective).trans (Nat.card_fin _)
  no_match_cover S (by omega) fun
    | inr x, _, _ => .inl ⟨x,rfl⟩
    | inl _, inr y, _ => .inr ⟨y,rfl⟩
    | inl (inl _), inl (inl _), h | inl (inr _), inl (inr _), h
    | inl (inl _), inl (inr _), h | inl (inr _), inl (inl _), h => nomatch h

theorem first_avoids (ht : 4 ≤ t) (hm : 3 ≤ m) : ¬(first t m).Hit t m :=
  fun h ↦ h.elim (first_no_star ht) (fun k ↦ k.elim (first_no_matching t hm) (first_no_paw t m))

theorem second_avoids (ht : 4 ≤ t) (hm : 3 ≤ m) : ¬(second t m).Hit t m :=
  fun h ↦ h.elim (second_no_star ht)
    (fun k ↦ k.elim (second_no_matching t hm) (second_no_paw t m))

theorem order_first (t m : ℕ) : Nat.card (First t m) = t + (2 * m - 1) :=
  Nat.card_sum.trans (congrArg₂ (· + ·) (Nat.card_fin _) (Nat.card_fin _))

theorem order_second (t m : ℕ) : Nat.card (Second t m) = (t + t) + (m - 1) :=
  Nat.card_sum.trans (congrArg₂ (· + ·)
    (Nat.card_sum.trans (congrArg₂ (· + ·) (Nat.card_fin _) (Nat.card_fin _))) (Nat.card_fin _))

/-- Both lower constructions work at their own orders, including the tie. -/
theorem lower (ht : 4 ≤ t) (hm : 3 ≤ m) {N : ℕ} (h : Forces t m N) : bound t m ≤ N :=
  have h₁ := lt_of_not_ge (fun hn ↦ not_forced (first t m) (first_avoids ht hm) hn h)
  have h₂ := lt_of_not_ge (fun hn ↦ not_forced (second t m) (second_avoids ht hm) hn h)
  have hA := order_first t m
  have hB := order_second t m
  show max (2 * m + t) (2 * t + m) ≤ N by omega

end Proof37
