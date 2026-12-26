module
public import StanleyRed.Cards.High
public import StanleyRed.Cards.View

@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

/-- The root-free summands split across bags at the specialization (3,1). -/
theorem hosts_avoid_add (s u : Multiset RTree) :
    hosts.avoid (s + u) = hosts.avoid s + hosts.avoid u := by
  rw [Params.avoid_add]
  simp [hosts]

theorem hosts_avoid_cons (s u : Multiset RTree) :
    hosts.avoid (node s ::ₘ u) = hosts.avoid s +
      C 3 * (X * liftQ (hosts.bag s)) + hosts.avoid u := by
  rw [← Multiset.singleton_add, hosts_avoid_add, Params.avoid_singleton]
  simp [hosts]

theorem hosts_branch (s : Multiset RTree) :
    hosts.branch (node s) = X * hosts.bag s + C 3 := by
  rw [Params.branch_node]
  simp [hosts]

namespace Frame
variable (v : Frame)

/-- The marked block either avoids all three hosts, contains all three, or
contributes to the four remaining types encoded in K. -/
theorem mark_tree :
    hosts.mark v.tree.U = hosts.avoid v.pool + liftQ (X ^ 3 * v.G + C 3 * X * v.K) := by
  rw [tree, Params.mark_node, Params.bag_cons, Params.bag_cons,
    hosts_branch, hosts_branch, hosts_avoid_cons, hosts_avoid_cons,
    pool, hosts_avoid_add, hosts_avoid_add, product, K, a, f, g]
  simp only [map_mul, map_add, map_pow, map_one, liftQ_X, liftQ_C, Int.cast_ofNat]
  ring

variable {v w : Frame}

theorem mark_K_eq (e : v.tree.U = w.tree.U) (p : v.pool = w.pool) : v.K = w.K := by
  have h := congrArg hosts.mark e
  rw [mark_tree,mark_tree,p,G,G,p] at h
  have eq := liftQ_inj (add_left_cancel h)
  exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (by decide)) X_ne_zero)
    (add_left_cancel eq)

theorem allocation_of_pool (hv : v.Balanced) (hw : w.Balanced)
    (e : v.tree.U = w.tree.U) (p : v.pool = w.pool) : v.SameAllocation w :=
  joint_unique v w hv hw (congrArg hosts.bag p) (mark_K_eq e p)

theorem allocation_of_product (hv : v.Balanced) (hw : w.Balanced)
    (e : v.tree.U = w.tree.U) (p : v.G = w.G) : v.SameAllocation w :=
  allocation_of_pool hv hw e (hosts.bag_injective p)

theorem allocation_of_overlap {m : ℕ} (hv : v.Twin m) (hw : w.Twin m)
    (e : v.tree.U = w.tree.U) (mass : m - 2 ≤ total (v.pool ∩ w.pool)) :
    v.SameAllocation w :=
  allocation_of_pool hv.balanced hw.balanced e (hv.pool_of_inter hw e mass)

end Frame

open SimpleGraph Cuts
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable {r : V} {s : W} {v w : Frame}

/-- With the complete pool, the two end branches need only be of equal size
within each realization. The central bag can have any mass. -/
theorem three_hosts (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    (hv : v.Balanced) (hw' : w.Balanced)
    (u : cutU G = cutU H) (p : v.pool = w.pool) :
    v.SameAllocation w ∧ ∃ e : G ≃g H, e r = s := by
  have e : v.tree.U = w.tree.U := by rw [← gv,← hw,rooted_U,rooted_U,u]
  have eq := Frame.allocation_of_pool hv hw' e p
  exact ⟨eq,(rooted_iso_iff hG hH r s).mp (gv.trans (eq.tree_eq.trans hw.symm))⟩

/-- Two largest arms. The intersection counts true rooted types with multiplicity. -/
theorem two_largest (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    {m : ℕ} (hv : v.Twin m) (hw' : w.Twin m)
    (u : cutU G = cutU H) (mass : m - 2 ≤ total (v.pool ∩ w.pool)) :
    v.pool = w.pool ∧ v.SameAllocation w ∧ ∃ e : G ≃g H, e r = s := by
  have e : v.tree.U = w.tree.U := by rw [← gv,← hw,rooted_U,rooted_U,u]
  have p := hv.pool_of_inter hw' e mass
  exact ⟨p,three_hosts hG hH gv hw hv.balanced hw'.balanced u p⟩

end StanleyRed.Cards
