import Proof37.Definitions

/-! # Four components suffice

All components are counted here, including even components. For a smallest component A and
a largest remaining component C, excluding A and C leaves at least k−2 vertices. If B is any
other component, using a fourth component D gives the required lower bound outside A and B.
-/

set_option autoImplicit false

namespace Proof37

open SimpleGraph Set Function

variable {I V : Type*} [Finite I] [Finite V] {G : SimpleGraph V}

theorem exists_outside {S : Set I} (h : S.ncard < Nat.card I) : ∃ i, i ∉ S :=
  match exists_mem_notMem_of_ncard_lt_ncard (h.trans_eq (ncard_univ I).symm) with
  | ⟨i,_,hi⟩ => ⟨i,hi⟩

theorem min_object (f : I → ℕ) (h : 0 < Nat.card I) : ∃ a, ∀ i, f a ≤ f i :=
  let s := (univ : Set I).toFinite
  have hn : (univ : Set I).Nonempty :=
    (Nat.card_pos_iff.mp h).1.elim fun i ↦ ⟨i,trivial⟩
  match s.toFinset.exists_min_image f (s.toFinset_nonempty.mpr hn) with
  | ⟨a,_,ha⟩ => ⟨a,fun i ↦ ha i (s.mem_toFinset.mpr trivial)⟩

theorem max_other (f : I → ℕ) (a : I) (h : 1 < Nat.card I) :
    ∃ c, c ≠ a ∧ ∀ i, i ≠ a → f i ≤ f c :=
  let s := ({a}ᶜ : Set I).toFinite
  have hn : ({a}ᶜ : Set I).Nonempty :=
    exists_outside ((ncard_singleton a).trans_lt h)
  match s.toFinset.exists_max_image f (s.toFinset_nonempty.mpr hn) with
  | ⟨c,hc,hmax⟩ => ⟨c,s.mem_toFinset.mp hc,fun i hi ↦ hmax i (s.mem_toFinset.mpr hi)⟩

theorem fourth {a b c : I} (h : 4 ≤ Nat.card I) : ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  have h₁ := ncard_singleton c
  have h₂ := ncard_insert_le b {c}
  have h₃ := ncard_insert_le a {b,c}
  have h₄ : ({a,b,c} : Set I).ncard < Nat.card I := by omega
  match exists_outside h₄ with
  | ⟨d,hd⟩ => ⟨d,fun e ↦ hd (.inl e),fun e ↦ hd (.inr (.inl e)),
      fun e ↦ hd (.inr (.inr e))⟩

/-- A family of blocks consumes its own vertices and leaves at least one vertex
for every other component. -/
theorem count_complement (G : SimpleGraph V) (T : Set V) (S : Set G.ConnectedComponent)
    (h : ∀ x ∈ T, G.connectedComponentMk x ∈ S) :
    Nat.card G.ConnectedComponent ≤ Tᶜ.ncard + S.ncard :=
  have cover : (univ : Set G.ConnectedComponent) ⊆ G.connectedComponentMk '' Tᶜ ∪ S :=
    fun c _ ↦
      match c.nonempty_supp with
      | ⟨x,hx⟩ => Classical.byCases (p := x ∈ T)
          (fun he ↦ .inr ((c.mem_supp_iff x).mp hx ▸ h x he))
          (fun he ↦ .inl ⟨x,he,hx⟩)
  (ncard_univ _).symm.le.trans ((ncard_le_ncard cover).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add (ncard_image_le (s := Tᶜ)) (le_refl _))))

/-- Vertices in neither of two specified components. -/
def outside (a b : G.ConnectedComponent) := (a.supp ∪ b.supp)ᶜ

theorem first_bound (a c : G.ConnectedComponent) :
    Nat.card G.ConnectedComponent ≤ (outside a c).ncard + 2 :=
  have h := count_complement G (a.supp ∪ c.supp) {a,c} (fun _ hx ↦ hx)
  have h₁ := ncard_insert_le a {c}
  have h₂ := ncard_singleton c
  show Nat.card G.ConnectedComponent ≤ (a.supp ∪ c.supp)ᶜ.ncard + 2 by omega

theorem four_bound {a b c d : G.ConnectedComponent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Nat.card G.ConnectedComponent + a.supp.ncard + b.supp.ncard +
      c.supp.ncard + d.supp.ncard ≤ Nat.card V + 4 :=
  let T := (a.supp ∪ b.supp) ∪ (c.supp ∪ d.supp)
  let S : Set G.ConnectedComponent := {a,b} ∪ {c,d}
  have h := count_complement G T S (fun _ hx ↦ hx)
  have h₁ : S.ncard ≤ ({a,b} : Set _).ncard + ({c,d} : Set _).ncard :=
    ncard_union_le _ _
  have h₂ := ncard_insert_le a {b}
  have h₃ := ncard_insert_le c {d}
  have h₄ := ncard_singleton b
  have h₅ := ncard_singleton d
  have dis := G.pairwise_disjoint_supp_connectedComponent
  have left := ncard_union_eq (dis hab)
  have right := ncard_union_eq (dis hcd)
  have both : T.ncard = (a.supp ∪ b.supp).ncard + (c.supp ∪ d.supp).ncard :=
    ncard_union_eq (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dis hac,dis had⟩,disjoint_union_right.mpr ⟨dis hbc,dis hbd⟩⟩)
  have ht := T.ncard_compl_add_ncard
  show _ by omega

/-- The same A,C can be used for every candidate second endpoint in a third component. -/
theorem choose_components (G : SimpleGraph V) {t : ℕ} (ht : 4 ≤ t)
    (hk : t + 2 ≤ Nat.card G.ConnectedComponent)
    (hn : 4 * t + 2 ≤ Nat.card V + Nat.card G.ConnectedComponent) :
    ∃ a c : G.ConnectedComponent, a ≠ c ∧ t ≤ (outside a c).ncard ∧
      ∀ b, b ≠ a → b ≠ c → 2 * t ≤ (outside a b).ncard + 1 :=
  let size := fun a : G.ConnectedComponent ↦ a.supp.ncard
  have h4 : 4 ≤ Nat.card G.ConnectedComponent := by omega
  match min_object size (by omega) with
  | ⟨a,ha⟩ =>
    match max_other size a (by omega) with
    | ⟨c,hca,hc⟩ =>
      have hf := first_bound a c
      ⟨a,c,hca.symm,by omega,fun b hba hbc ↦
        match fourth (a := a) (b := b) (c := c) h4 with
        | ⟨d,hda,hdb,hdc⟩ =>
          have h := four_bound hba.symm hca.symm hda.symm hbc hdb.symm hdc.symm
          have hmin : a.supp.ncard ≤ d.supp.ncard := ha d
          have hmax : b.supp.ncard ≤ c.supp.ncard := hc b hba
          have hpair := ncard_union_eq (G.pairwise_disjoint_supp_connectedComponent hba.symm)
          have hall : (outside a b).ncard + (a.supp ∪ b.supp).ncard = Nat.card V :=
            ncard_compl_add_ncard _
          show _ by omega⟩

end Proof37
