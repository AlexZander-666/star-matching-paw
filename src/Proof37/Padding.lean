import Proof37.Definitions
import Mathlib.Data.Finite.Sum

/-! # Universal vertices and odd-component counts

Deleting all auxiliary vertices identifies the remaining graph with the original induced
graph. A Tutte violator of the even-order enlarged graph must delete every auxiliary vertex.
-/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Set Function Sum

variable {V W D : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Add a clique of universal vertices indexed by D. -/
def pad (G : SimpleGraph V) (D : Type*) : SimpleGraph (V ⊕ D) where
  Adj
    | inl x, inl y => G.Adj x y
    | inr x, inr y => x ≠ y
    | _, _ => True
  symm.symm
    | inl _, inl _ => G.adj_symm
    | inr _, inr _ => Ne.symm
    | inl _, inr _ | inr _, inl _ => id
  loopless.irrefl
    | inl _ => G.loopless.irrefl _
    | inr _ => fun h ↦ h rfl

/-- Delete the original set together with every auxiliary vertex. -/
def cut (D : Type*) (U : Set V) : Set (V ⊕ D) := {x | x.elim (· ∈ U) (fun _ ↦ True)}

theorem cut_eq {X : Set (V ⊕ D)} (h : ∀ d, inr d ∈ X) :
    X = cut D (inl ⁻¹' X) :=
  Set.ext fun
    | inl _ => Iff.rfl
    | inr d => ⟨fun _ ↦ trivial, fun _ ↦ h d⟩

theorem odd_iso (e : G ≃g H) : G.oddComponents.ncard = H.oddComponents.ncard :=
  have hs (c : G.ConnectedComponent) :
      c.supp.ncard = (e.connectedComponentEquiv c).supp.ncard :=
    (Nat.card_coe_set_eq _).symm.trans
      ((Nat.card_congr (c.isoEquivSupp e)).trans (Nat.card_coe_set_eq _))
  have ho (c : G.ConnectedComponent) :
      c ∈ G.oddComponents ↔ e.connectedComponentEquiv c ∈ H.oddComponents :=
    iff_of_eq (congrArg Odd (hs c))
  (Nat.card_coe_set_eq _).symm.trans
    ((Nat.card_congr (e.connectedComponentEquiv.subtypeEquiv ho)).trans (Nat.card_coe_set_eq _))

/-- The carrier of Mathlib's vertex-deletion subgraph. -/
abbrev LeftOver (G : SimpleGraph V) (U : Set V) := ((⊤ : G.Subgraph).deleteVerts U).verts

theorem card_left [Finite V] (G : SimpleGraph V) (U : Set V) :
    Nat.card (LeftOver G U) + U.ncard = Nat.card V := by
  simpa [LeftOver, ← Set.compl_eq_univ_sdiff] using U.ncard_compl_add_ncard

/-- The inverse retains exactly the original vertices outside U. -/
def liftRest (G : SimpleGraph V) (D : Type*) (U : Set V) :
    (Uᶜ : Set V) → LeftOver (pad G D) (cut D U) :=
  fun x ↦ ⟨inl x.val, trivial, x.prop⟩

theorem lift_bijective (G : SimpleGraph V) (D : Type*) (U : Set V) :
    Bijective (liftRest G D U) :=
  ⟨fun _ _ e ↦ Subtype.ext (inl_injective (congrArg Subtype.val e)), fun
    | ⟨inl x, hx⟩ => ⟨⟨x,hx.2⟩, rfl⟩
    | ⟨inr _, hx⟩ => False.elim (hx.2 trivial)⟩

noncomputable def restIso (G : SimpleGraph V) (D : Type*) (U : Set V) :
    Rest G U ≃g ((⊤ : (pad G D).Subgraph).deleteVerts (cut D U)).coe where
  toEquiv := Equiv.ofBijective _ (lift_bijective G D U)
  map_rel_iff' {x y} :=
    ⟨fun h ↦ Subgraph.top_adj.mp (Subgraph.deleteVerts_adj.mp h).2.2.2.2,
      fun h ↦ Subgraph.deleteVerts_adj.mpr
        ⟨trivial, x.prop, trivial, y.prop, Subgraph.top_adj.mpr h⟩⟩

theorem card_cut [Finite V] [Finite D] (G : SimpleGraph V) (U : Set V) :
    (cut D U).ncard = U.ncard + Nat.card D :=
  have h₁ := card_left (pad G D) (cut D U)
  have h₂ : Nat.card (Uᶜ : Set V) = Nat.card (LeftOver (pad G D) (cut D U)) :=
    Nat.card_congr (restIso G D U).toEquiv
  have h₃ : Nat.card (Uᶜ : Set V) + U.ncard = Nat.card V :=
    (congrArg (· + U.ncard) (Nat.card_coe_set_eq _)).trans U.ncard_compl_add_ncard
  have h₄ : Nat.card (V ⊕ D) = Nat.card V + Nat.card D := Nat.card_sum
  show _ by omega

theorem pad_right (G : SimpleGraph V) (d : D) (x : V ⊕ D) (h : inr d ≠ x) :
    (pad G D).Adj (inr d) x :=
  match x with
  | inl _ => trivial
  | inr _ => fun e ↦ h (congrArg inr e)

/-- A graph on an even number of vertices cannot violate the odd-component test by one. -/
theorem gap_two [Finite V] {X : Set V} (h : G.IsTutteViolator X) (he : Even (Nat.card V)) :
    X.ncard + 2 ≤ ((⊤ : G.Subgraph).deleteVerts X).coe.oddComponents.ncard :=
  let F := ((⊤ : G.Subgraph).deleteVerts X).coe
  have h₁ : X.ncard < F.oddComponents.ncard := h
  have h₂ : Odd F.oddComponents.ncard ↔ Odd (Nat.card (LeftOver G X)) :=
    odd_ncard_oddComponents F
  have h₃ := Nat.odd_iff.symm.trans (h₂.trans Nat.odd_iff)
  have h₄ := Nat.even_iff.mp he
  have h₅ := card_left G X
  show X.ncard + 2 ≤ F.oddComponents.ncard by omega

theorem at_most_one [Finite V] (x : V) (h : ∀ y, x ≠ y → G.Adj x y) :
    G.oddComponents.ncard ≤ 1 :=
  have eq (c : G.ConnectedComponent) : G.connectedComponentMk x = c :=
    c.ind fun y ↦ Classical.byCases
      (fun e : x = y ↦ congrArg G.connectedComponentMk e)
      (fun e ↦ ConnectedComponent.eq.mpr (h y e).reachable)
  (Set.ncard_le_one_iff (s := G.oddComponents)).mpr fun {a b} _ _ ↦ (eq a).symm.trans (eq b)

theorem must_delete [Finite V] [Finite D] {X : Set (V ⊕ D)}
    (h : (pad G D).IsTutteViolator X) (he : Even (Nat.card (V ⊕ D))) :
    ∀ d, inr d ∈ X :=
  fun d ↦ Classical.byContradiction fun hn ↦
    let F := ((⊤ : (pad G D).Subgraph).deleteVerts X).coe
    let x : LeftOver (pad G D) X := ⟨inr d, trivial, hn⟩
    have hU (y : LeftOver (pad G D) X) (hxy : x ≠ y) : F.Adj x y :=
      Subgraph.deleteVerts_adj.mpr ⟨trivial, hn, trivial, y.prop.2,
        Subgraph.top_adj.mpr (pad_right G d y.val (fun e ↦ hxy (Subtype.ext e)))⟩
    have h₁ : X.ncard + 2 ≤ F.oddComponents.ncard := gap_two h he
    have h₂ : F.oddComponents.ncard ≤ 1 := at_most_one x hU
    show False by omega

theorem cut_count [Finite V] [Finite D] (G : SimpleGraph V) (U : Set V) :
    (pad G D).IsTutteViolator (cut D U) ↔ U.ncard + Nat.card D < oddCount G U :=
  iff_of_eq (congrArg₂ (· < ·) (card_cut (D := D) G U) (odd_iso (restIso G D U)).symm)

end Proof37
