import Proof37.Berge
import Proof37.Components

/-! # From one extremal deletion set to a blue pendant triangle -/

set_option autoImplicit false

namespace Proof37.Painting

open SimpleGraph Set Function Colour

variable {V W : Type*} {t m : ℕ} {P : Painting V}

/-- Red neighbours in the current vertex set only. -/
abbrev reds (P : Painting V) (x : V) := (P.graph red).neighborSet x

theorem red_bound [Finite V] (h : ¬P.Star t) (x : V) : (P.reds x).ncard < t :=
  lt_of_not_ge fun hn ↦
    let e : Fin t ↪ P.reds x := takeFin (hn.trans_eq (Nat.card_coe_set_eq _).symm)
    h ⟨x,Subtype.val ∘ e,Subtype.val_injective.comp e.injective,fun i ↦ (e i).prop⟩

theorem cross_blue {a : (P.graph green).ConnectedComponent} {x y : V}
    (hx : x ∈ a.supp) (hy : y ∉ a.supp) (hr : y ∉ P.reds x) :
    (P.graph blue).Adj x y :=
  have hne : x ≠ y := fun he ↦ hy (he ▸ hx)
  match hcol : P.col x y with
  | red => False.elim (hr ⟨hne,hcol⟩)
  | green => False.elim (hy ((a.mem_supp_congr_adj ⟨hne,hcol⟩).mp hx))
  | blue => ⟨hne,hcol⟩

variable [Finite V]

/-- A triangle is useful here only with a distinct fourth vertex. -/
theorem finish_paw (ht : 4 ≤ t) (h : ¬P.Star t)
    {a b : (P.graph green).ConnectedComponent} {x y : V}
    (hx : x ∈ a.supp) (hy : y ∈ b.supp) (he : (P.graph blue).Adj x y)
    (hT : 2 * t ≤ (outside a b).ncard + 1) : P.Paw :=
  have h₁ := red_bound h x
  have h₂ := red_bound h y
  have hu := ncard_union_le (P.reds x) (P.reds y)
  have huv : (P.reds x ∪ P.reds y).ncard < (outside a b).ncard := by omega
  match exists_mem_notMem_of_ncard_lt_ncard huv with
  | ⟨z,hz,hr⟩ =>
    have hxz := cross_blue hx (fun hz' ↦ hz (.inl hz')) (fun h' ↦ hr (.inl h'))
    have hyz := cross_blue hy (fun hz' ↦ hz (.inr hz')) (fun h' ↦ hr (.inr h'))
    have hi := ncard_insert_le z (P.reds x)
    have hi' : (insert z (P.reds x)).ncard < (outside a b).ncard := by omega
    match exists_mem_notMem_of_ncard_lt_ncard hi' with
    | ⟨w,hw,hwr⟩ =>
      have hxw := cross_blue hx (fun hw' ↦ hw (.inl hw')) (fun h' ↦ hwr (.inr h'))
      ⟨x,y,z,w,he,hxz,hyz,hxw,fun e ↦ hw (.inr (e.symm ▸ hy)),fun e ↦ hwr (.inl e)⟩

/-- All vertices outside A and C are eligible. Failure to find a blue edge there gives
the forbidden red star, regardless of what happens inside the components. -/
theorem structural (ht : 4 ≤ t) (h : ¬P.Star t)
    (hk : t + 2 ≤ Nat.card (P.graph green).ConnectedComponent)
    (hn : 4 * t + 2 ≤ Nat.card V + Nat.card (P.graph green).ConnectedComponent) : P.Paw :=
  match choose_components (P.graph green) ht hk hn with
  | ⟨a,c,_,hfirst,hsecond⟩ =>
    match a.nonempty_supp with
    | ⟨x,hx⟩ =>
      match exists_mem_notMem_of_ncard_lt_ncard ((red_bound h x).trans_le hfirst) with
      | ⟨y,hy,hr⟩ =>
        have he := cross_blue hx (fun h' ↦ hy (.inl h')) hr
        let b := (P.graph green).connectedComponentMk y
        have hba : b ≠ a := fun h' ↦ hy (.inl h')
        have hbc : b ≠ c := fun h' ↦ hy (.inr h')
        finish_paw ht h hx (show y ∈ b.supp from rfl) he (hsecond b hba hbc)

/-- Restrict colours along any vertex map. To lift copies we require injectivity. -/
def pull (P : Painting V) (f : W → V) : Painting W where
  col x y := P.col (f x) (f y)
  symm x y := P.symm (f x) (f y)

omit [Finite V] in
theorem lift_adj {f : W → V} (hf : Injective f) {c : Colour} {x y : W}
    (h : ((P.pull f).graph c).Adj x y) : (P.graph c).Adj (f x) (f y) :=
  ⟨hf.ne h.1,h.2⟩

omit [Finite V] in
theorem lift_star {f : W → V} (hf : Injective f) (h : (P.pull f).Star t) : P.Star t :=
  match h with
  | ⟨x,a,ha,he⟩ => ⟨f x, f ∘ a, hf.comp ha, fun i ↦ lift_adj hf (he i)⟩

omit [Finite V] in
theorem lift_paw {f : W → V} (hf : Injective f) (h : (P.pull f).Paw) : P.Paw :=
  match h with
  | ⟨x,y,z,w,hxy,hxz,hyz,hxw,hwy,hwz⟩ =>
    ⟨f x,f y,f z,f w,lift_adj hf hxy,lift_adj hf hxz,lift_adj hf hyz,lift_adj hf hxw,
      hf.ne hwy,hf.ne hwz⟩

omit [Finite V] in
theorem lift_match {f : W → V} (hf : Injective f)
    (h : Matching ((P.pull f).graph green) m) : Matching (P.graph green) m :=
  match h with
  | ⟨a,b,ha,hb,hd,he⟩ =>
    ⟨f ∘ a,f ∘ b,hf.comp ha,hf.comp hb,fun i j ↦ hf.ne (hd i j),fun i ↦ lift_adj hf (he i)⟩

omit [Finite V] in
theorem lift_hit {f : W → V} (hf : Injective f) (h : (P.pull f).Hit t m) : P.Hit t m :=
  h.imp (lift_star hf) (Or.imp (lift_match hf) (lift_paw hf))

omit [Finite V] in
theorem rest_graph (P : Painting V) (c : Colour) (U : Set V) :
    (P.pull (Subtype.val : ↥(Uᶜ : Set V) → V)).graph c = Rest (P.graph c) U :=
  SimpleGraph.ext (funext fun _ ↦ funext fun _ ↦ propext
    ⟨lift_adj Subtype.val_injective,fun h ↦ ⟨fun e ↦ h.1 (congrArg Subtype.val e),h.2⟩⟩)

omit [Finite V] in
theorem truncate {G : SimpleGraph V} {r : ℕ} (h : Matching G r) (hle : m ≤ r) :
    Matching G m :=
  let i := Fin.castLEEmb hle
  match h with
  | ⟨a,b,ha,hb,hd,he⟩ =>
    ⟨a ∘ i,b ∘ i,ha.comp i.injective,hb.comp i.injective,fun u v ↦ hd (i u) (i v),
      fun u ↦ he (i u)⟩

theorem same_witness (h : ¬Matching (P.graph green) m) :
    ∃ U : Set V, Nat.card V + U.ncard + 2 ≤ oddCount (P.graph green) U + 2 * m :=
  match tutte_berge (P.graph green) with
  | ⟨ν,hν,⟨U,hU⟩,_⟩ =>
    have hlt : ν < m := lt_of_not_ge fun he ↦ h (truncate hν.1 he)
    ⟨U,by omega⟩

/-- Uniform upper bound. The same equality witness is used for both inequalities.
Edges incident with the deletion set are simply not used during the structural step. -/
theorem upper (P : Painting V) (ht : 4 ≤ t) (hN : bound t m ≤ Nat.card V) : P.Hit t m :=
  Classical.byContradiction fun h ↦
    have hs : ¬P.Star t := fun h' ↦ h (.inl h')
    have hm : ¬Matching (P.graph green) m := fun h' ↦ h (.inr (.inl h'))
    have h₁ := (le_max_left (2*m+t) (2*t+m)).trans hN
    have h₂ := (le_max_right (2*m+t) (2*t+m)).trans hN
    match same_witness hm with
    | ⟨U,hU⟩ =>
      let f := (Subtype.val : ↥(Uᶜ : Set V) → V)
      let Q := P.pull f
      have hno : ¬Q.Star t := fun hz ↦ hs (lift_star Subtype.val_injective hz)
      have hq : oddCount (P.graph green) U ≤ Nat.card (Q.graph green).ConnectedComponent :=
        (ncard_le_card _).trans_eq
          (congrArg (fun F ↦ Nat.card (SimpleGraph.ConnectedComponent F))
            (rest_graph P green U).symm)
      have hc : Nat.card (Uᶜ : Set V) + U.ncard = Nat.card V :=
        (congrArg (· + U.ncard) (Nat.card_coe_set_eq _)).trans U.ncard_compl_add_ncard
      have hk : t + 2 ≤ Nat.card (Q.graph green).ConnectedComponent := by omega
      have hn : 4 * t + 2 ≤ Nat.card (Uᶜ : Set V) + Nat.card (Q.graph green).ConnectedComponent :=
        by omega
      h (.inr (.inr (lift_paw Subtype.val_injective (structural ht hno hk hn))))

end Proof37.Painting
