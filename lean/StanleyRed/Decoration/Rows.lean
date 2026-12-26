module
public import StanleyRed.Decoration.Marks

/-! Products and first-order windows at the macro leaves. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree

def tips (P : Pack) := P.links.filter (fun z => z.2.card = 1)

def whole (P : Pack) (ρ : RTree → RTree) := body ρ P.labels

def leaves (P : Pack) (ρ : RTree → RTree) := over P.tips (fun z => body ρ z.1)

def outer (P : Pack) (ρ : RTree → RTree) := P.whole ρ +
  over P.tips (fun z => C (closeP (body ρ z.2)) * body ρ z.1)

theorem tip_spec {P : Pack} {z : Bag × Bag} (hz : z ∈ P.tips) :
    z.1 + z.2 = P.labels ∧ z.2.card = 1 := by
  obtain ⟨hl,hc⟩ := Multiset.mem_filter.mp hz
  exact ⟨(link_spec hl).1,hc⟩

theorem leaves_eq (P : Pack) (ρ : RTree → RTree) :
    P.leaves ρ = over (P.sides 1) (body ρ) := by
  rw [sides,over_map]
  rfl

end StanleyRed.Decoration.Pack
