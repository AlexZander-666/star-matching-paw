import Proof37.Blue

/-! # Certificates that a colouring avoids the three subgraphs -/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Set Function Colour

variable {V : Type*} {P : Painting V} {t m : ℕ}

theorem no_paw (side : V → Bool)
    (h : ∀ x y, P.col x y = blue → side x ≠ side y) : ¬P.Paw :=
  fun ⟨x,y,z,_,e,f,g,_⟩ ↦ h y z g.2
    ((Bool.eq_not_of_ne (h x y e.2).symm).trans (Bool.eq_not_of_ne (h x z f.2).symm).symm)

variable [Finite V]

theorem no_star (h : ∀ x : V, ∃ S : Set V,
    S.ncard ≤ t ∧ x ∈ S ∧ ∀ y, P.col x y = red → y ∈ S) : ¬P.Star t :=
  fun ⟨x,f,hf,he⟩ ↦
    match h x with
    | ⟨S,hS,hx,hR⟩ =>
      have hx' : x ∉ range f := fun ⟨i,hi⟩ ↦ (he i).1 hi.symm
      have hsub : insert x (range f) ⊆ S :=
        insert_subset hx (range_subset_iff.mpr (fun i ↦ hR _ (he i).2))
      have hc := (ncard_le_ncard hsub).trans hS
      have hi := ncard_insert_of_notMem hx'
      have hn := (ncard_range_of_injective hf).trans (Nat.card_fin t)
      show False by omega

theorem no_match_inside (S : Set V) (hs : S.ncard < 2 * m)
    (h : ∀ x y, P.col x y = green → x ∈ S ∧ y ∈ S) :
    ¬ Matching (P.graph green) m :=
  fun ⟨a,b,ha,hb,hd,he⟩ ↦
    have hc : range a ∪ range b ⊆ S :=
      union_subset (range_subset_iff.mpr fun i ↦ (h _ _ (he i).2).1)
        (range_subset_iff.mpr fun i ↦ (h _ _ (he i).2).2)
    not_lt_of_ge ((fin_pair_card ha hb hd).symm.le.trans (ncard_le_ncard hc)) hs

theorem no_match_cover (S : Set V) (hs : S.ncard < m)
    (h : ∀ x y, P.col x y = green → x ∈ S ∨ y ∈ S) :
    ¬ Matching (P.graph green) m :=
  fun ⟨a,b,ha,hb,hd,he⟩ ↦
    have pick (i : Fin m) : ∃ z : S, z.val = a i ∨ z.val = b i :=
      (h _ _ (he i).2).elim (fun hi ↦ ⟨⟨a i,hi⟩,.inl rfl⟩)
        (fun hi ↦ ⟨⟨b i,hi⟩,.inr rfl⟩)
    let f := fun i ↦ Classical.choose (pick i)
    have hp (i) : (f i).val = a i ∨ (f i).val = b i := Classical.choose_spec (pick i)
    have hf : Injective f := fun i j e ↦
      have ee := congrArg Subtype.val e
      match hp i, hp j with
      | .inl u, .inl v => ha (u.symm.trans (ee.trans v))
      | .inr u, .inr v => hb (u.symm.trans (ee.trans v))
      | .inl u, .inr v => False.elim (hd i j (u.symm.trans (ee.trans v)))
      | .inr u, .inl v => False.elim (hd j i (v.symm.trans (ee.symm.trans u)))
    have hcard := Nat.card_le_card_of_injective f hf
    not_lt_of_ge (((Nat.card_fin m).symm.le.trans hcard).trans_eq (Nat.card_coe_set_eq S)) hs

/-- Restrict a witness to any smaller vertex set. -/
theorem not_forced {N : ℕ} (P : Painting V) (h : ¬P.Hit t m)
    (hc : N ≤ Nat.card V) : ¬Forces t m N :=
  fun hN ↦ h (Painting.lift_hit (takeFin hc).injective (hN.2 (P.pull (takeFin hc))))

end Proof37
