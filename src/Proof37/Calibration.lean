import Proof37.Lower

/-! # Sharpness checks on the two lower colourings

The Ramsey theorem does not need exact matching numbers on the lower examples.
They are proved separately so that a non-dominant example cannot be miscounted.
-/

set_option autoImplicit false

namespace Proof37.Calibration

open SimpleGraph Set Function Sum Colour

variable {V I : Type*} {G : SimpleGraph V} {t m : ℕ}

/-- A label whose distinct vertices are adjacent cannot be used by two components. -/
theorem count_by_labels [Finite I] (G : SimpleGraph V) (label : V → I)
    (h : ∀ x y, label x = label y → x = y ∨ G.Adj x y) :
    Nat.card G.ConnectedComponent ≤ Nat.card I :=
  let rep := fun c : G.ConnectedComponent ↦ Classical.choose c.nonempty_supp
  have here (c : G.ConnectedComponent) : G.connectedComponentMk (rep c) = c :=
    Classical.choose_spec c.nonempty_supp
  have hi : Injective (label ∘ rep) := fun a b e ↦
    have he : G.connectedComponentMk (rep a) = G.connectedComponentMk (rep b) :=
      (h (rep a) (rep b) e).elim (congrArg G.connectedComponentMk)
        (fun he ↦ ConnectedComponent.sound he.reachable)
    (here a).symm.trans (he.trans (here b))
  Nat.card_le_card_of_injective _ hi

def labelA (t m : ℕ) : First t m → Fin t ⊕ Unit :=
  Sum.elim inl (fun _ ↦ inr ())

abbrev GA (t m : ℕ) := (first t m).graph green
abbrev GB (t m : ℕ) := (second t m).graph green

theorem same_label (x y : First t m) (h : labelA t m x = labelA t m y) :
    x = y ∨ (GA t m).Adj x y :=
  match x,y with
  | inl _,inl _ => Or.inl (congrArg inl (inl_injective h))
  | inr _,inr _ => Classical.byCases Or.inl (fun hn ↦ Or.inr ⟨hn,rfl⟩)
  | inl _,inr _ | inr _,inl _ => nomatch h

theorem first_count (U : Set (First t m)) :
    Nat.card (Rest (GA t m) U).ConnectedComponent ≤ t + 1 :=
  let f := fun x : ↥(Uᶜ : Set (First t m)) ↦ labelA t m x.val
  have h (x y : ↥(Uᶜ : Set (First t m))) (e : f x = f y) :
      x = y ∨ (Rest (GA t m) U).Adj x y :=
    (same_label _ _ e).imp (fun he ↦ Subtype.ext he) id
  (count_by_labels _ f h).trans_eq
    (Nat.card_sum.trans (congrArg₂ (· + ·) (Nat.card_fin t) (by simp)))

/-- For the first colouring the empty set is the only equality case in the deletion
formula. In particular the maximum matching always has m−1 edges. -/
theorem first_calibration (t : ℕ) (hm : 3 ≤ m) :
    IsGreatest {r | Matching (GA t m) r} (m - 1) ∧
    oddCount (GA t m) ∅ = t + 1 ∧
    Nat.card (Rest (GA t m) ∅).ConnectedComponent = t + 1 ∧
    oddCount (GA t m) ∅ + 2 * (m - 1) = Nat.card (First t m) :=
  match tutte_berge (GA t m) with
  | ⟨ν,hν,⟨U,he⟩,_⟩ =>
    have h₁ : ν < m :=
      lt_of_not_ge fun h ↦ first_no_matching t hm (Painting.truncate hν.1 h)
    have h₂ : oddCount (GA t m) U ≤ Nat.card (Rest (GA t m) U).ConnectedComponent :=
      ncard_le_card _
    have h₃ := first_count U
    have hn := order_first t m
    have hu : U.ncard = 0 := by omega
    have hU : U = ∅ := (ncard_eq_zero (s := U)).mp hu
    have hm' : ν = m - 1 := by omega
    have hq : oddCount (GA t m) U = t + 1 := by omega
    have hk : Nat.card (Rest (GA t m) U).ConnectedComponent = t + 1 := by omega
    have ha : oddCount (GA t m) U + 2 * (m - 1) = Nat.card (First t m) := by omega
    ⟨hm' ▸ hν,hU ▸ hq,hU ▸ hk,hU ▸ ha⟩

theorem components_le [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ Nat.card V :=
  Nat.card_le_card_of_surjective G.connectedComponentMk fun c ↦ c.nonempty_supp

theorem odd_le [Finite V] (G : SimpleGraph V) :
    G.oddComponents.ncard ≤ Nat.card V :=
  (ncard_le_card _).trans (components_le G)

theorem singleton_support (x : V) :
    ((⊥ : SimpleGraph V).connectedComponentMk x).supp = {x} :=
  Set.ext fun _ ↦ ConnectedComponent.eq.trans reachable_bot

theorem bottom_odd [Finite V] :
    (⊥ : SimpleGraph V).oddComponents.ncard = Nat.card V :=
  let G : SimpleGraph V := ⊥
  have ho (x : V) : Odd (G.connectedComponentMk x).supp.ncard :=
    have he := (congrArg Set.ncard (singleton_support x)).trans (ncard_singleton x)
    he.symm ▸ (show Odd 1 from ⟨0,rfl⟩)
  let f := fun x : V ↦ (⟨G.connectedComponentMk x,ho x⟩ : G.oddComponents)
  have hf : Injective f := fun _ _ e ↦
    reachable_bot.mp (ConnectedComponent.eq.mp (congrArg Subtype.val e))
  le_antisymm (odd_le G)
    ((Nat.card_le_card_of_injective f hf).trans_eq (Nat.card_coe_set_eq _))

/-- Extra vertices in the second colouring. -/
def extras (t m : ℕ) : Set (Second t m) := range inr

theorem extras_card (t m : ℕ) : (extras t m).ncard = m - 1 :=
  (ncard_range_of_injective inr_injective).trans (Nat.card_fin _)

theorem touch {x y : Second t m} (h : (GB t m).Adj x y) :
    x ∈ extras t m ∨ y ∈ extras t m :=
  match x,y with
  | inr i,_ => .inl ⟨i,rfl⟩
  | inl _,inr i => .inr ⟨i,rfl⟩
  | inl (inl _),inl (inl _) | inl (inr _),inl (inr _)
  | inl (inl _),inl (inr _) | inl (inr _),inl (inl _) => nomatch h.2

theorem after_extras (t m : ℕ) : Rest (GB t m) (extras t m) = ⊥ :=
  SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext
    ⟨fun h ↦ False.elim ((touch (induce_adj.mp h)).elim x.prop y.prop),False.elim⟩)

theorem order_rest [Finite V] (U : Set V) :
    Nat.card (Uᶜ : Set V) + U.ncard = Nat.card V :=
  (congrArg (· + U.ncard) (Nat.card_coe_set_eq _)).trans U.ncard_compl_add_ncard

theorem second_count (t m : ℕ) : oddCount (GB t m) (extras t m) = 2 * t :=
  have h₁ := order_second t m
  have h₂ := extras_card t m
  have h₃ := order_rest (extras t m)
  have h₄ : Nat.card ↥((extras t m)ᶜ) = 2 * t := by omega
  (congrArg (fun F ↦ (SimpleGraph.oddComponents F).ncard) (after_extras t m)).trans
    (bottom_odd.trans h₄)

/-- If there are enough clique vertices, match each extra vertex to a different one. -/
theorem small_match (hs : m - 1 ≤ 2 * t) : Matching (GB t m) (m - 1) :=
  have he : Nat.card (Fin t ⊕ Fin t) = 2 * t :=
    Nat.card_sum.trans
      ((congrArg₂ (· + ·) (Nat.card_fin t) (Nat.card_fin t)).trans (two_mul t).symm)
  let p : Fin (m - 1) ↪ (Fin t ⊕ Fin t) := takeFin (hs.trans_eq he.symm)
  have hcol : ∀ (u : Fin t ⊕ Fin t) (i : Fin (m - 1)), (second t m).col (inl u) (inr i) = green
    | inl _, _ | inr _, _ => rfl
  ⟨inl ∘ p,inr,inl_injective.comp p.injective,inr_injective,fun _ _ ↦ inl_ne_inr,
    fun i ↦ ⟨inl_ne_inr,hcol (p i) i⟩⟩

theorem second_small (ht : m - 1 ≤ 2 * t) (hm : 3 ≤ m) :
    IsGreatest {r | Matching (GB t m) r} (m - 1) ∧
    oddCount (GB t m) (extras t m) = 2 * t ∧
    oddCount (GB t m) (extras t m) + 2 * (m - 1) =
      Nat.card (Second t m) + (extras t m).ncard :=
  have hub (r) (h : Matching (GB t m) r) : r ≤ m - 1 :=
    have hlt : r < m :=
      lt_of_not_ge fun h' ↦ second_no_matching t hm (Painting.truncate h h')
    show _ by omega
  have hn := order_second t m
  have hs := extras_card t m
  have hq := second_count t m
  ⟨⟨small_match ht,fun {_} h ↦ hub _ h⟩,hq,by omega⟩

theorem universal_extra {x : Second t m} (hx : x ∈ extras t m)
    (y : Second t m) (hne : x ≠ y) : (GB t m).Adj x y :=
  have hcol (i : Fin (m - 1)) : ∀ z : Second t m, (second t m).col (inr i) z = green
    | inl (inl _) | inl (inr _) | inr _ => rfl
  match hx with
  | ⟨i,he⟩ => ⟨hne,he ▸ hcol i y⟩

theorem one_odd {U : Set (Second t m)} (h : ¬ extras t m ⊆ U) :
    oddCount (GB t m) U ≤ 1 :=
  match Set.not_subset.mp h with
  | ⟨x,hx,hxu⟩ =>
    let z : ↥(Uᶜ : Set (Second t m)) := ⟨x,hxu⟩
    at_most_one (G := Rest (GB t m) U) z
      (fun y hzy ↦ universal_extra hx y.val (fun e ↦ hzy (Subtype.ext e)))

theorem second_large (h : 2 * t < m - 1) :
    IsGreatest {r | Matching (GB t m) r} (Nat.card (Second t m) / 2) ∧
    oddCount (GB t m) ∅ = Nat.card (Second t m) % 2 ∧
    oddCount (GB t m) ∅ + 2 * (Nat.card (Second t m) / 2) = Nat.card (Second t m) :=
  match tutte_berge (GB t m) with
  | ⟨ν,hν,⟨U,he⟩,_⟩ =>
    have hn := order_second t m
    have hu := order_rest U
    have hx := extras_card t m
    have hν' : Matching (GB t m) ν := hν.1
    have hmax := hν'.size
    have hq : oddCount (GB t m) U ≤ Nat.card (Uᶜ : Set (Second t m)) :=
      odd_le (Rest (GB t m) U)
    have missing : ¬ extras t m ⊆ U := fun hu' ↦
      have hle := ncard_le_ncard hu'
      show False by omega
    have hle := one_odd missing
    have hhalf : ν = Nat.card (Second t m) / 2 := by omega
    have he0 := ncard_empty (Second t m)
    have hem : ¬ extras t m ⊆ ∅ := fun hs ↦
      have hl := ncard_le_ncard hs
      show False by omega
    have hle' := one_odd hem
    have ht := order_rest (∅ : Set (Second t m))
    have hp : Odd (oddCount (GB t m) ∅) ↔ Odd (Nat.card (∅ᶜ : Set (Second t m))) :=
      odd_ncard_oddComponents (Rest (GB t m) ∅)
    have hpar := Nat.odd_iff.symm.trans (hp.trans Nat.odd_iff)
    ⟨hhalf ▸ hν,by omega,by omega⟩

end Proof37.Calibration
