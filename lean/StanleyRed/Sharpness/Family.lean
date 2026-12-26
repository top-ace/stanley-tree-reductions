module
public import StanleyRed.Cards.Endpoint

@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness
open Cards Cards.Frame RTree Polynomial
open scoped Classical

def o : RTree := node 0
def leaves (k : ℕ) : Multiset RTree := Multiset.replicate k o
def d : RTree := node (leaves 2)
def e : RTree := node (leaves 3)
def r (h : ℕ) : RTree := node (e ::ₘ leaves h)
def s (h : ℕ) : RTree := node (d ::ₘ leaves (h+1))

/-- The two pairs of end bags have a common size and no central branches. -/
def v (h : ℕ) : Frame := ⟨0,d ::ₘ leaves (h+2),r h ::ₘ 0⟩
def w (h : ℕ) : Frame := ⟨0,e ::ₘ leaves (h+1),s h ::ₘ 0⟩

@[simp] theorem leaves_zero : leaves 0 = 0 := by simp [leaves]
@[simp] theorem leaves_succ (h : ℕ) : leaves (h+1) = o ::ₘ leaves h :=
  Multiset.replicate_succ _ _

@[simp] theorem o_order : o.order = 1 := by simp [o]
@[simp] theorem leaves_mass (h : ℕ) : total (leaves h) = h := by
  induction h with
  | zero => simp
  | succ h ih => rw [leaves_succ,total_cons,o_order,ih,Nat.add_comm]

@[simp] theorem d_order : d.order = 3 := by rw [d,order_node,leaves_mass]
@[simp] theorem e_order : e.order = 4 := by rw [e,order_node,leaves_mass]
@[simp] theorem r_order (h : ℕ) : (r h).order = h+5 := by
  rw [r,order_node,total_cons,e_order,leaves_mass]
  omega
@[simp] theorem s_order (h : ℕ) : (s h).order = h+5 := by
  rw [s,order_node,total_cons,d_order,leaves_mass]
  omega

theorem twin_v (h : ℕ) : (v h).Twin (h+6) := by
  change (node (d ::ₘ leaves (h+2))).order = _ ∧ (node (r h ::ₘ 0)).order = _ ∧ ∀ a ∈ (0 : Multiset RTree), a.order < h+6
  rw [order_node,order_node,total_cons,total_cons,total_zero,d_order,leaves_mass,r_order]
  refine ⟨by omega,by omega,?_⟩
  simp

theorem twin_w (h : ℕ) : (w h).Twin (h+6) := by
  change (node (e ::ₘ leaves (h+1))).order = _ ∧ (node (s h ::ₘ 0)).order = _ ∧ ∀ a ∈ (0 : Multiset RTree), a.order < h+6
  rw [order_node,order_node,total_cons,total_cons,total_zero,e_order,leaves_mass,s_order]
  refine ⟨by omega,by omega,?_⟩
  simp

theorem order_v (h : ℕ) : (v h).tree.order = 2*(h+6)+1 := by
  rw [tree,order_node,total_cons,total_cons,(twin_v h).1,(twin_v h).2.1]
  change h+6+(h+6+total 0)+1 = _
  rw [total_zero]; omega

theorem order_w (h : ℕ) : (w h).tree.order = 2*(h+6)+1 := by
  rw [tree,order_node,total_cons,total_cons,(twin_w h).1,(twin_w h).2.1]
  change h+6+(h+6+total 0)+1 = _
  rw [total_zero]; omega

theorem r_ne_s (h : ℕ) : r h ≠ s h := by
  intro he
  have hc := congrArg (fun t : RTree => t.children.card) he
  simp only [r,s,children_node,Multiset.card_cons,leaves,Multiset.card_replicate] at hc
  omega

theorem pool_v (h : ℕ) : (v h).pool = (r h ::ₘ d ::ₘ o ::ₘ 0) + leaves (h+1) := by
  change (0 : Multiset RTree) + (d ::ₘ leaves (h+2)) + (r h ::ₘ 0) = _
  rw [zero_add,Multiset.add_cons,add_zero,leaves_succ (h+1)]
  simp only [Multiset.cons_add,zero_add]

theorem pool_w (h : ℕ) : (w h).pool = (s h ::ₘ e ::ₘ 0) + leaves (h+1) := by
  change (0 : Multiset RTree) + (e ::ₘ leaves (h+1)) + (s h ::ₘ 0) = _
  rw [zero_add,Multiset.add_cons,add_zero]
  simp only [Multiset.cons_add,zero_add]

theorem overlap (h : ℕ) : (v h).pool ∩ (w h).pool = leaves (h+1) := by
  rw [pool_v,pool_w,← Multiset.inter_add_distrib]
  suffices (r h ::ₘ d ::ₘ o ::ₘ 0) ∩ (s h ::ₘ e ::ₘ 0) = 0 by rw [this,zero_add]
  apply Multiset.eq_zero_of_forall_notMem
  intro a ha
  simp only [Multiset.mem_inter,Multiset.mem_cons,Multiset.notMem_zero,or_false] at ha
  rcases ha with ⟨(rfl|rfl|rfl),h'|h'⟩
  · exact r_ne_s h h'
  all_goals
    have ho := congrArg RTree.order h'
    simp only [r_order,s_order,d_order,e_order,o_order] at ho
    omega

theorem overlap_mass (h : ℕ) : total ((v h).pool ∩ (w h).pool) = h+1 := by
  rw [overlap,leaves_mass]

end StanleyRed.Sharpness
