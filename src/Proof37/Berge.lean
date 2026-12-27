import Proof37.Pairs

/-! # The Tutte–Berge formula, deduced from Mathlib's perfect matching theorem -/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Set Function Sum

variable {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}

theorem no_perfect_pad {D : Type*} [Finite D] (h : ¬Matching G m)
    (hs : 2 * m + Nat.card D ≤ Nat.card V) :
    ∀ M : (pad G D).Subgraph, ¬M.IsPerfectMatching :=
  fun _ hM ↦ h (recover_pairs hM hs)

/-- When the original graph has room for m edges, add n−2m universal vertices.
The enlarged graph has even order. A violating set must contain all added vertices. -/
theorem witness_large (h : ¬Matching G m) (hs : 2 * m ≤ Nat.card V) :
    ∃ U : Set V, Nat.card V + U.ncard + 2 ≤ oddCount G U + 2 * m :=
  let D := Fin (Nat.card V - 2 * m)
  have hD : Nat.card D = Nat.card V - 2 * m := Nat.card_fin _
  have hN : Nat.card (V ⊕ D) = Nat.card V + Nat.card D := Nat.card_sum
  have he : Even (Nat.card (V ⊕ D)) := Nat.even_iff.mpr (by omega)
  have hnp := no_perfect_pad (D := D) h (by omega)
  match exists_isTutteViolator hnp he with
  | ⟨X,hX⟩ =>
    let U := inl ⁻¹' X
    have hv : (pad G D).IsTutteViolator (cut D U) := cut_eq (must_delete hX he) ▸ hX
    have hg := gap_two hv he
    have hq : ((⊤ : (pad G D).Subgraph).deleteVerts (cut D U)).coe.oddComponents.ncard =
        oddCount G U := (odd_iso (restIso G D U)).symm
    have hc := card_cut (D := D) G U
    ⟨U, by omega⟩

theorem witness_small (G : SimpleGraph V) (hs : Nat.card V < 2 * m) :
    ∃ U : Set V, Nat.card V + U.ncard + 2 ≤ oddCount G U + 2 * m :=
  let U : Set V := ∅
  have he : U.ncard = 0 := ncard_empty V
  have hc : Nat.card (Uᶜ : Set V) + U.ncard = Nat.card V :=
    (congrArg (· + U.ncard) (Nat.card_coe_set_eq _)).trans U.ncard_compl_add_ncard
  have ho : Odd (oddCount G U) ↔ Odd (Nat.card (Uᶜ : Set V)) :=
    odd_ncard_oddComponents (Rest G U)
  have hp := Nat.odd_iff.symm.trans (ho.trans Nat.odd_iff)
  ⟨U, by omega⟩

theorem witness (h : ¬ Matching G m) :
    ∃ U : Set V, Nat.card V + U.ncard + 2 ≤ oddCount G U + 2 * m :=
  (le_or_gt (2 * m) (Nat.card V)).elim (witness_large h) (witness_small G)

omit [Finite V] in
theorem zero_matching (G : SimpleGraph V) : Matching G 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

open scoped Classical in
theorem greatest_matching (G : SimpleGraph V) :
    ∃ ν, IsGreatest {r | Matching G r} ν :=
  let n := Nat.card V
  let ν := Nat.findGreatest (Matching G) n
  have hm : Matching G ν := Nat.findGreatest_spec (Nat.zero_le n) (zero_matching G)
  have hub (r : ℕ) (hr : Matching G r) : r ≤ ν :=
    Nat.le_findGreatest ((Nat.le_mul_of_pos_left r (show 0 < 2 from Nat.succ_pos _)).trans
      hr.size) hr
  ⟨ν,hm,fun {_} hr ↦ hub _ hr⟩

/-- Doubled Tutte–Berge, with an attained minimum on the original vertex set. -/
theorem tutte_berge (G : SimpleGraph V) :
    ∃ ν : ℕ, IsGreatest {r | Matching G r} ν ∧
      (∃ U : Set V, oddCount G U + 2 * ν = Nat.card V + U.ncard) ∧
      ∀ U : Set V, oddCount G U + 2 * ν ≤ Nat.card V + U.ncard :=
  match greatest_matching G with
  | ⟨ν,hν⟩ =>
    have h : ¬ Matching G (ν + 1) := fun h' ↦ Nat.not_succ_le_self ν (hν.2 h')
    have hupper : Matching G ν := hν.1
    match witness h with
    | ⟨U,hU⟩ =>
      have hup := hupper.odd_bound U
      ⟨ν,hν,⟨U,by omega⟩,hupper.odd_bound⟩

end Proof37
