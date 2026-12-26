module
public import StanleyRed.Triple.Rigidity
public import StanleyRed.Mirror.Graph

@[expose] public section
noncomputable section
namespace StanleyRed.Triple
open Polynomial RTree

namespace Graph
open Cuts SimpleGraph Mirror.Graph
variable {U X Y Z : Type} [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
  {C : SimpleGraph U} {A : SimpleGraph X} {D : SimpleGraph Y} {B : SimpleGraph Z}
  {u : U} {x : X} {y : Y} {z : Z}

/-- At the middle vertex the two attachment ports coincide. Unlike the
fixed-kernel statement, here the middle tree may also be unknown. -/
theorem rigid (ha : A.IsTree) (hc : C.IsTree) (hd : D.IsTree) (hb : B.IsTree)
    (hx : Fintype.card X = Fintype.card Z) (hu : Fintype.card U = Fintype.card Z)
    (hy : Fintype.card Y = Fintype.card Z)
    (he : cutU (glueTails C u u A x D y) = cutU (glueTails B z z B z B z)) :
    (∃ f : A ≃g B, f x = z) ∧ (∃ f : C ≃g B, f u = z) ∧ (∃ f : D ≃g B, f y = z) := by
  obtain ⟨a,ha'⟩ := from_graph A x ha
  obtain ⟨c,hc'⟩ := from_graph C u hc
  obtain ⟨d,hd'⟩ := from_graph D y hd
  obtain ⟨b,hb'⟩ := from_graph B z hb
  rw [ha'.agrees.2.1,hb'.agrees.2.1] at hx
  rw [hc'.agrees.2.1,hb'.agrees.2.1] at hu
  rw [hd'.agrees.2.1,hb'.agrees.2.1] at hy
  rw [glueTails,glueTails,(rep_bridge (rep_bridge hc' hd') ha').agrees.2.2.2,
    (rep_bridge (rep_bridge hb' hb') hb').agrees.2.2.2] at he
  obtain ⟨rfl,rfl,rfl⟩ := Triple.rigid hy hu hx he
  exact ⟨ha'.iso hb',hc'.iso hb',hd'.iso hb'⟩

end Graph
end StanleyRed.Triple
