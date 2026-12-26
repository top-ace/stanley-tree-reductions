module
public import StanleyRed.Cards.BoundarySets
public import StanleyRed.Cards.Hosts
public import StanleyRed.Sharpness.Threshold

/-! Complete joint allocation from the single specialization of the marked
polynomial and the pool product. No equality of the full U is required. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial SimpleGraph Cuts Subsets
open scoped Classical

namespace Frame
variable {v w : Frame}

theorem allocate_from_mark (hv : v.Balanced) (hw : w.Balanced)
    (obs : hosts.mark v.tree.U = hosts.mark w.tree.U) (p : v.G = w.G) :
    v.SameAllocation w := by
  have pool : v.pool = w.pool := hosts.bag_injective p
  rw [mark_tree, mark_tree, pool, p] at obs
  have eq := liftQ_inj (add_left_cancel obs)
  exact joint_unique v w hv hw p
    (mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (by decide)) X_ne_zero)
      (add_left_cancel eq))

end Frame

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {r : V} {s : W} {v w : Frame} {m : ℕ}

/-- The two inputs are the ordinary polynomials in X given by C(X,3) and G(X). -/
theorem three_hosts_two_inputs (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    (hv : v.Balanced) (hw' : w.Balanced)
    (obs : connectedC (3 : ℚ) G = connectedC (3 : ℚ) H) (p : v.G = w.G) :
    v.SameAllocation w ∧ ∃ e : G ≃g H, e r = s := by
  rw [connectedC_three hG,connectedC_three hH,
    ← rooted_U hG r,← rooted_U hH s,gv,hw] at obs
  have eq := Frame.allocate_from_mark hv hw' obs p
  exact ⟨eq,(rooted_iso_iff hG hH r s).mp (gv.trans (eq.tree_eq.trans hw.symm))⟩

/-- With only the common-mass assumption and two largest arms, the shifted
rows and the univariate boundary polynomial already suffice. -/
theorem two_largest_reduced (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    (hv : v.Twin m) (hw' : w.Twin m)
    (rows : Sharpness.SameRows m (cutU G) (cutU H))
    (obs : connectedC (3 : ℚ) G = connectedC (3 : ℚ) H)
    (mass : m-4 ≤ total (v.pool ∩ w.pool)) :
    v.pool = w.pool ∧ v.SameAllocation w ∧ ∃ e : G ≃g H, e r = s := by
  rw [← rooted_U hG r,← rooted_U hH s,gv,hw] at rows
  have p := Sharpness.recovery_four m v w hv hw' mass rows
  exact ⟨p, three_hosts_two_inputs hG hH gv hw hv.balanced hw'.balanced obs
    (congrArg hosts.bag p)⟩

end StanleyRed.Cards
