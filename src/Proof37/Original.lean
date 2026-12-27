import Proof37.Exact

/-! # Literal version on the unordered edges of the complete graph

This second formulation has no diagonal entries and no symmetry hypothesis on the input.
It uses one embedding of m disjoint pairs, and six distinctness tests for the four blue
vertices. Colours of the other two pairs among those vertices are unrestricted.
-/

set_option autoImplicit false

namespace Proof37.Original

open SimpleGraph Function Colour
open scoped Sym2

variable {V : Type*} {t m : ℕ}

/-- The domain consists precisely of unordered edges of the complete simple graph. -/
abbrev Edges (V : Type*) := (⊤ : SimpleGraph V).edgeSet

/-- The two vertices form an edge of colour k. -/
def Has (c : Edges V → Colour) (k : Colour) (x y : V) : Prop :=
  ∃ h : s(x,y) ∈ (⊤ : SimpleGraph V).edgeSet, c ⟨s(x,y),h⟩ = k

/-- Original subgraph conditions, stated without the auxiliary Painting structure. -/
def Wins (c : Edges V → Colour) (t m : ℕ) : Prop :=
  (∃ x : V, ∃ l : Fin t ↪ V, ∀ i, Has c red x (l i)) ∨
  (∃ e : (Fin m × Bool) ↪ V, ∀ i, Has c green (e (i,false)) (e (i,true))) ∨
  (∃ x y z w : V, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
    Has c blue x y ∧ Has c blue x z ∧ Has c blue y z ∧ Has c blue x w)

open scoped Classical in
/-- Arbitrary values on the non-edges are used only to build a symmetric total function. -/
noncomputable def extend (c : Edges V → Colour) (e : Sym2 V) : Colour :=
  if h : e ∈ (⊤ : SimpleGraph V).edgeSet then c ⟨e,h⟩ else red

noncomputable def paint (c : Edges V → Colour) : Painting V where
  col x y := extend c s(x,y)
  symm _ _ := congrArg (extend c) Sym2.eq_swap

def restrict (P : Painting V) (e : Edges V) : Colour := Sym2.lift ⟨P.col,P.symm⟩ e.val

theorem is_edge (x y : V) : s(x,y) ∈ (⊤ : SimpleGraph V).edgeSet ↔ x ≠ y :=
  ((⊤ : SimpleGraph V).mem_edgeSet).trans (top_adj x y)

theorem has_restrict (P : Painting V) (k : Colour) (x y : V) :
    Has (restrict P) k x y ↔ (P.graph k).Adj x y :=
  ⟨fun ⟨h,he⟩ ↦ ⟨(is_edge x y).mp h,he⟩,
    fun he ↦ ⟨(is_edge x y).mpr he.1,he.2⟩⟩

open scoped Classical in
theorem has_paint (c : Edges V → Colour) (k : Colour) (x y : V) :
    Has c k x y ↔ ((paint c).graph k).Adj x y :=
  have val (h : s(x,y) ∈ (⊤ : SimpleGraph V).edgeSet) :
      (paint c).col x y = c ⟨s(x,y),h⟩ := dif_pos h
  ⟨fun ⟨h,he⟩ ↦ ⟨(is_edge x y).mp h,(val h).trans he⟩,
    fun he ↦
      let h := (is_edge x y).mpr he.1
      ⟨h,(val h).symm.trans he.2⟩⟩

/-- Combining two lists requires cross-disjointness as well as injectivity in each list. -/
def pairs {a b : Fin m → V} (ha : Injective a) (hb : Injective b) (hd : ∀ i j, a i ≠ b j) :
    (Fin m × Bool) ↪ V where
  toFun
    | (i,false) => a i
    | (i,true) => b i
  inj'
    | (_,false), (_,false), h => Prod.ext (ha h) rfl
    | (_,true), (_,true), h => Prod.ext (hb h) rfl
    | (i,false), (j,true), h => False.elim (hd i j h)
    | (i,true), (j,false), h => False.elim (hd j i h.symm)

variable {c : Edges V → Colour} {P : Painting V}

theorem match_iff (h : ∀ k x y, Has c k x y ↔ (P.graph k).Adj x y) :
    (∃ e : (Fin m × Bool) ↪ V, ∀ i, Has c green (e (i,false)) (e (i,true))) ↔
      Matching (P.graph green) m :=
  ⟨fun ⟨e,he⟩ ↦
    ⟨fun i ↦ e (i,false),fun i ↦ e (i,true),
      fun _ _ hu ↦ congrArg Prod.fst (e.injective hu),
      fun _ _ hu ↦ congrArg Prod.fst (e.injective hu),
      fun _ _ hu ↦ Bool.noConfusion (congrArg Prod.snd (e.injective hu)),
      fun i ↦ (h _ _ _).mp (he i)⟩,
    fun ⟨_,_,ha,hb,hd,he⟩ ↦ ⟨pairs ha hb hd,fun i ↦ (h _ _ _).mpr (he i)⟩⟩

theorem wins_iff (h : ∀ k x y, Has c k x y ↔ (P.graph k).Adj x y) :
    Wins c t m ↔ P.Hit t m :=
  or_congr
    ⟨fun ⟨x,l,he⟩ ↦ ⟨x,l,l.injective,fun i ↦ (h _ _ _).mp (he i)⟩,
      fun ⟨x,f,hf,he⟩ ↦ ⟨x,⟨f,hf⟩,fun i ↦ (h _ _ _).mpr (he i)⟩⟩
    (or_congr (match_iff h)
      ⟨fun ⟨x,y,z,w,_,_,_,_,hyw,hzw,hxy,hxz,hyz,hxw⟩ ↦
        ⟨x,y,z,w,(h _ _ _).mp hxy,(h _ _ _).mp hxz,(h _ _ _).mp hyz,(h _ _ _).mp hxw,
          hyw.symm,hzw.symm⟩,
        fun ⟨x,y,z,w,hxy,hxz,hyz,hxw,hwy,hwz⟩ ↦
        ⟨x,y,z,w,hxy.1,hxz.1,hxw.1,hyz.1,hwy.symm,hwz.symm,(h _ _ _).mpr hxy,
          (h _ _ _).mpr hxz,(h _ _ _).mpr hyz,(h _ _ _).mpr hxw⟩⟩)

theorem forces_iff (t m N : ℕ) :
    (0 < N ∧ ∀ c : Edges (Fin N) → Colour, Wins c t m) ↔ Forces t m N :=
  ⟨fun ⟨hN,h⟩ ↦ ⟨hN,fun P ↦ (wins_iff (has_restrict P)).mp (h (restrict P))⟩,
    fun ⟨hN,h⟩ ↦ ⟨hN,fun c ↦ (wins_iff (has_paint c)).mpr (h (paint c))⟩⟩

/-- The result for arbitrary maps on unordered edges of K_N. -/
theorem ramsey (t m : ℕ) (ht : 4 ≤ t) (hm : 3 ≤ m) :
    IsLeast {N : ℕ | 0 < N ∧ ∀ c : Edges (Fin N) → Colour, Wins c t m}
      (max (2 * m + t) (2 * t + m)) :=
  let h := exact_ramsey t m ht hm
  ⟨(forces_iff t m _).mpr h.1,fun {N} hN ↦ h.2 ((forces_iff t m N).mp hN)⟩

end Proof37.Original
