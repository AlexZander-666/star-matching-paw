import Proof37.Padding

/-! # Encoding and recovering disjoint pairs -/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Set Function Sum

variable {V I D : Type*} {G : SimpleGraph V} {m : ℕ}

/-- Inject a list of prescribed length into any sufficiently large finite set. -/
noncomputable def takeFin [Finite V] (h : m ≤ Nat.card V) : Fin m ↪ V :=
  (Fin.castLEEmb h).trans (Finite.equivFin V).symm.toEmbedding

theorem pair_card [Finite V] {a b : I → V} (ha : Injective a) (hb : Injective b)
    (h : ∀ i j, a i ≠ b j) :
    (range a ∪ range b).ncard = 2 * Nat.card I :=
  (ncard_union_eq (disjoint_range_iff.mpr h)).trans
    ((congrArg₂ (· + ·) (ncard_range_of_injective ha) (ncard_range_of_injective hb)).trans
      (two_mul _).symm)

theorem fin_pair_card [Finite V] {a b : Fin m → V} (ha : Injective a) (hb : Injective b)
    (h : ∀ i j, a i ≠ b j) :
    (range a ∪ range b).ncard = 2 * m :=
  (pair_card ha hb h).trans (congrArg (2 * ·) (Nat.card_fin m))

theorem Matching.size [Finite V] (h : Matching G m) : 2 * m ≤ Nat.card V :=
  match h with
  | ⟨_, _, ha, hb, hd, _⟩ => (fin_pair_card ha hb hd).symm.le.trans (ncard_le_card _)

/-- If two injective endpoint lists with disjoint ranges cover all vertices, the matching
is perfect in the subgraph formulation of Tutte's theorem. -/
theorem perfect_of_pairs {a b : I → V} (ha : Injective a) (hb : Injective b)
    (hd : ∀ i j, a i ≠ b j) (he : ∀ i, G.Adj (a i) (b i))
    (hc : ∀ x, x ∈ range a ∪ range b) :
    ∃ M : G.Subgraph, M.IsPerfectMatching :=
  let e := Equiv.ofInjective a ha
  let f := Equiv.ofInjective b hb
  have h (x : range a) : G.Adj x.val (f (e.symm x)).val :=
    have hx : a (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    hx ▸ he (e.symm x)
  match Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
      (disjoint_range_iff.mpr hd) (e.symm.trans f) h with
  | ⟨M,hv,hm⟩ => ⟨M, hm, fun x ↦ hv.symm ▸ hc x⟩

/-- Use precisely the uncovered vertices as indices for the auxiliary clique. -/
theorem extend_pairs {a b : I → V} (ha : Injective a) (hb : Injective b)
    (hd : ∀ i j, a i ≠ b j) (he : ∀ i, G.Adj (a i) (b i)) :
    ∃ M : (pad G ↥((range a ∪ range b)ᶜ : Set V)).Subgraph, M.IsPerfectMatching :=
  let S := (range a ∪ range b)ᶜ
  let p : I ⊕ S → V ⊕ S := Sum.elim (inl ∘ a) (inl ∘ Subtype.val)
  let q : I ⊕ S → V ⊕ S := Sum.elim (inl ∘ b) inr
  have hp : Injective p :=
    (inl_injective.comp ha).sumElim (inl_injective.comp Subtype.val_injective)
      fun i z e ↦ z.prop (.inl ⟨i, inl_injective e⟩)
  have hq : Injective q :=
    (inl_injective.comp hb).sumElim inr_injective fun _ _ ↦ Sum.inl_ne_inr
  have hd' : ∀ i j, p i ≠ q j
    | inl i, inl j => fun e ↦ hd i j (inl_injective e)
    | inr z, inl j => fun e ↦ z.prop (.inr ⟨j, (inl_injective e).symm⟩)
    | inl _, inr _ | inr _, inr _ => Sum.inl_ne_inr
  have he' : ∀ i, (pad G S).Adj (p i) (q i)
    | inl i => he i
    | inr _ => trivial
  have hc : ∀ x, x ∈ range p ∪ range q
    | inr z => .inr ⟨inr z,rfl⟩
    | inl x => Classical.byCases (p := x ∈ range a ∪ range b)
        (fun
          | .inl ⟨i,hi⟩ => .inl ⟨inl i,congrArg inl hi⟩
          | .inr ⟨i,hi⟩ => .inr ⟨inl i,congrArg inl hi⟩)
        (fun h ↦ .inl ⟨inr ⟨x,h⟩,rfl⟩)
  perfect_of_pairs hp hq hd' he' hc

/-- Every deleted set bounds the size of every matching. -/
theorem Matching.odd_bound [Finite V] (h : Matching G m) (U : Set V) :
    oddCount G U + 2 * m ≤ Nat.card V + U.ncard :=
  match h with
  | ⟨a,b,ha,hb,hd,he⟩ =>
    let S := range a ∪ range b
    have hc : S.ncard = 2 * m := fin_pair_card ha hb hd
    have hdummy : Nat.card (Sᶜ : Set V) + S.ncard = Nat.card V :=
      (congrArg (· + S.ncard) (Nat.card_coe_set_eq _)).trans S.ncard_compl_add_ncard
    have h₁ := tutte.mp (extend_pairs ha hb hd he) (cut ↥(Sᶜ : Set V) U)
    have h₂ : oddCount G U ≤ U.ncard + Nat.card (Sᶜ : Set V) :=
      le_of_not_gt fun ht ↦ h₁ ((cut_count G U).mpr ht)
    show _ by omega

/-- Orient only the pairs of a padded matching that lie entirely in V.
A finite enumeration supplies the auxiliary order, without assumptions on V. -/
noncomputable def oriented [Finite V] {G : SimpleGraph V} (M : (pad G D).Subgraph) :
    Set (V × V) :=
  {e | M.Adj (inl e.1) (inl e.2) ∧ Finite.equivFin V e.1 < Finite.equivFin V e.2}

variable [Finite V] {M : (pad G D).Subgraph}

theorem left_inj (h : M.IsMatching) :
    Injective (fun e : oriented M ↦ e.val.1) :=
  fun x y hx ↦ Subtype.ext (Prod.ext hx
    (inl_injective (h.eq_of_adj_left (congrArg inl hx ▸ x.prop.1) y.prop.1)))

theorem right_inj (h : M.IsMatching) :
    Injective (fun e : oriented M ↦ e.val.2) :=
  fun x y hx ↦ Subtype.ext (Prod.ext
    (inl_injective (h.eq_of_adj_right (congrArg inl hx ▸ x.prop.1) y.prop.1)) hx)

theorem separated (h : M.IsMatching) (x y : oriented M) : x.val.1 ≠ y.val.2 :=
  fun he ↦
    have he' : x.val.2 = y.val.1 :=
      inl_injective (h.eq_of_adj_left (congrArg inl he ▸ x.prop.1) y.prop.1.symm)
    have hrev : Finite.equivFin V x.val.2 < Finite.equivFin V x.val.1 :=
      he.symm ▸ he'.symm ▸ y.prop.2
    (not_lt_of_ge x.prop.2.le) hrev

abbrev used (M : (pad G D).Subgraph) :=
  range (fun e : oriented M ↦ e.val.1) ∪ range (fun e : oriented M ↦ e.val.2)

theorem used_of_pair {x y : V} (he : M.Adj (inl x) (inl y)) : x ∈ used M :=
  have hn : x ≠ y := fun h ↦ (M.adj_sub he).ne (congrArg inl h)
  match lt_or_gt_of_ne ((Finite.equivFin V).injective.ne hn) with
  | .inl hlt => .inl ⟨⟨(x,y),he,hlt⟩,rfl⟩
  | .inr hgt => .inr ⟨⟨(y,x),he.symm,hgt⟩,rfl⟩

theorem outside_partner (h : M.IsPerfectMatching) (x : ↥(used M)ᶜ) :
    ∃ d : D, M.Adj (inl x.val) (inr d) :=
  match (Subgraph.isPerfectMatching_iff.mp h (inl x.val)).exists with
  | ⟨inr d,hd⟩ => ⟨d,hd⟩
  | ⟨inl _,he⟩ => False.elim (x.prop (used_of_pair he))

/-- In a perfect matching, the original vertices not paired together inject into D. -/
theorem outside_bound [Finite D] (h : M.IsPerfectMatching) :
    (used M)ᶜ.ncard ≤ Nat.card D :=
  let f := fun x ↦ Classical.choose (outside_partner h x)
  have hf (x) : M.Adj (inl x.val) (inr (f x)) := Classical.choose_spec (outside_partner h x)
  have hi : Injective f := fun x y e ↦
    Subtype.ext (inl_injective (h.1.eq_of_adj_right ((congrArg inr e) ▸ hf x) (hf y)))
  (Nat.card_coe_set_eq _).symm.le.trans (Nat.card_le_card_of_injective f hi)

theorem recover_pairs [Finite D] (h : M.IsPerfectMatching)
    (hs : 2 * m + Nat.card D ≤ Nat.card V) : Matching G m :=
  let a := fun e : oriented M ↦ e.val.1
  let b := fun e : oriented M ↦ e.val.2
  have hc : (used M).ncard = 2 * Nat.card (oriented M) :=
    pair_card (left_inj h.1) (right_inj h.1) (separated h.1)
  have hU := (used M).ncard_compl_add_ncard
  have hD := outside_bound h
  have hE : m ≤ Nat.card (oriented M) := by omega
  let l := takeFin hE
  ⟨a ∘ l, b ∘ l, (left_inj h.1).comp l.injective, (right_inj h.1).comp l.injective,
    fun i j ↦ separated h.1 (l i) (l j), fun i ↦ M.adj_sub (l i).prop.1⟩

end Proof37
