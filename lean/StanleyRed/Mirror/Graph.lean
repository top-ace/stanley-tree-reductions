module
public import StanleyRed.Mirror.Bridge

@[expose] public section
noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

namespace Graph
open SimpleGraph Cuts
variable {U X Y Z : Type} {K : SimpleGraph U} {A : SimpleGraph X} {D : SimpleGraph Y}
  {B : SimpleGraph Z} {u t : U} {x : X} {y : Y} {z : Z}

/-- The two bridges attach distinct copies of the tails. The ports in K
may coincide. No ordering of the incident branches is used. -/
def glueTails (K : SimpleGraph U) (u t : U) (A : SimpleGraph X) (x : X)
    (D : SimpleGraph Y) (y : Y) : SimpleGraph ((U ⊕ Y) ⊕ X) :=
  bridge (bridge K D t y) A (.inl u) x

def flip (e : K ≃g K) (eu : e u = t) (et : e t = u)
    (A : SimpleGraph X) (x : X) (D : SimpleGraph Y) (y : Y) :
    glueTails K u t A x D y ≃g glueTails K u t D y A x :=
  let d : bridge K D t y ≃g bridge K D u y := bridgeIso e Iso.refl et rfl
  let d' : bridge (bridge K D t y) A (.inl u) x ≃g
      bridge (bridge K D u y) A (.inl t) x := bridgeIso d Iso.refl (congrArg Sum.inl eu) rfl
  RelIso.trans d' (bridgeSwap K D A u t y x)

variable [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]

theorem Along.value {L : List RTree} (hk : Along K u t L) {a d : RTree}
    (ha : Represents A x a) (hd : Represents D y d) :
    (glueTails K u t A x D y).IsTree ∧
    cutU (glueTails K u t A x D y) = (wholeTree L a d).U := by
  have h := (rep_bridge (hk hd) ha).agrees
  exact ⟨h.1,h.2.2.2.trans (edge_symm _ _)⟩

theorem tree_glue (hk : K.IsTree) (ha : A.IsTree) (hd : D.IsTree) :
    (glueTails K u t A x D y).IsTree := by
  obtain ⟨L,hL⟩ := along_tree hk u t
  obtain ⟨a,ha'⟩ := from_graph A x ha
  obtain ⟨d,hd'⟩ := from_graph D y hd
  exact (hL.value ha' hd').1

theorem tree_bridge (ha : A.IsTree) (hd : D.IsTree) : (bridge A D x y).IsTree := by
  obtain ⟨a,ha'⟩ := from_graph A x ha
  obtain ⟨d,hd'⟩ := from_graph D y hd
  exact (rep_bridge ha' hd').agrees.1

/-- No hypothesis about an automorphism of the kernel is needed when
both orientations are included in the cut identity. -/
theorem two_orientations (hk : K.IsTree) (ha : A.IsTree) (hd : D.IsTree) (hb : B.IsTree)
    (hx : Fintype.card X = Fintype.card Z) (hy : Fintype.card Y = Fintype.card Z)
    (he : cutU (glueTails K u t A x D y) + cutU (glueTails K u t D y A x) =
          cutU (glueTails K u t B z B z) + cutU (glueTails K u t B z B z)) :
    (∃ f : A ≃g B, f x = z) ∧ (∃ f : D ≃g B, f y = z) := by
  obtain ⟨L,hL⟩ := along_tree hk u t
  obtain ⟨a,ha'⟩ := from_graph A x ha
  obtain ⟨d,hd'⟩ := from_graph D y hd
  obtain ⟨b,hb'⟩ := from_graph B z hb
  rw [(hL.value ha' hd').2,(hL.value hd' ha').2,(hL.value hb' hb').2] at he
  rw [ha'.agrees.2.1,hb'.agrees.2.1] at hx
  rw [hd'.agrees.2.1,hb'.agrees.2.1] at hy
  obtain ⟨rfl,rfl⟩ := combined hx hy he
  exact ⟨ha'.iso hb',hd'.iso hb'⟩

/-- A fixed, arbitrarily large tree kernel whose two ports are exchanged
by an automorphism. The automorphism need not be an involution. -/
theorem rigid (hk : K.IsTree) (swap : ∃ e : K ≃g K, e u = t ∧ e t = u)
    (ha : A.IsTree) (hd : D.IsTree) (hb : B.IsTree)
    (hx : Fintype.card X = Fintype.card Z) (hy : Fintype.card Y = Fintype.card Z)
    (he : cutU (glueTails K u t A x D y) = cutU (glueTails K u t B z B z)) :
    (∃ f : A ≃g B, f x = z) ∧ (∃ f : D ≃g B, f y = z) := by
  obtain ⟨e,eu,et⟩ := swap
  apply two_orientations (K:=K) (u:=u) (t:=t) hk ha hd hb hx hy
  rw [← iso_U (flip e eu et A x D y) (.inr x),he]

theorem same_port (hk : K.IsTree) (ha : A.IsTree) (hd : D.IsTree) (hb : B.IsTree)
    (hx : Fintype.card X = Fintype.card Z) (hy : Fintype.card Y = Fintype.card Z)
    (he : cutU (glueTails K u u A x D y) = cutU (glueTails K u u B z B z)) :
    (∃ f : A ≃g B, f x = z) ∧ (∃ f : D ≃g B, f y = z) :=
  rigid hk ⟨Iso.refl,rfl,rfl⟩ ha hd hb hx hy he

/-- Direct bridge between the tail roots, including the two-vertex case. -/
theorem direct_edge (ha : A.IsTree) (hd : D.IsTree) (hb : B.IsTree)
    (hx : Fintype.card X = Fintype.card Z) (hy : Fintype.card Y = Fintype.card Z)
    (he : cutU (bridge A D x y) = cutU (bridge B B z z)) :
    (∃ f : A ≃g B, f x = z) ∧ (∃ f : D ≃g B, f y = z) := by
  obtain ⟨a,ha'⟩ := from_graph A x ha
  obtain ⟨d,hd'⟩ := from_graph D y hd
  obtain ⟨b,hb'⟩ := from_graph B z hb
  rw [(rep_bridge ha' hd').agrees.2.2.2,(rep_bridge hb' hb').agrees.2.2.2] at he
  rw [ha'.agrees.2.1,hb'.agrees.2.1] at hx
  rw [hd'.agrees.2.1,hb'.agrees.2.1] at hy
  obtain ⟨rfl,rfl⟩ := Mirror.direct_edge hx hy he
  exact ⟨ha'.iso hb',hd'.iso hb'⟩

end Graph
end StanleyRed.Mirror
