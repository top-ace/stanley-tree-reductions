module
public import StanleyRed.Sharpness.Family
public import StanleyRed.Residual.Graph

/-! A switch of two equally heavy bags. One sits directly at the left
host next to a leaf. The other sits one edge beyond the right host. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness.Switch
open Cards Cards.Frame Cards.Residual RTree Polynomial
open scoped Classical

abbrev Forest := Multiset RTree

def plant (x y : Forest) : Frame := ⟨0, o ::ₘ x, node y ::ₘ 0⟩

theorem pool_plant (x y : Forest) :
    (plant x y).pool = (node y ::ₘ x) + {o} := by
  rw [pool,plant]
  simp only [zero_add,Multiset.add_cons,add_zero,Multiset.cons_add]
  rw [add_comm x ({o} : Forest),Multiset.singleton_add]

theorem mass_plant (x y : Forest) :
    total (plant x y).pool = total x + total y + 2 := by
  rw [pool_plant,total_add,total_cons,order_node]
  have h := leaves_mass 1
  have he : total {o} = 1 := by simpa [leaves] using h
  omega

theorem twin_plant {x y : Forest} (e : total x = total y) :
    (plant x y).Twin (total x+2) := by
  simp only [plant,Twin,order_node,total_cons,o_order,total_zero,Multiset.notMem_zero]
  exact ⟨by omega,by omega,by simp⟩

theorem order_plant {x y : Forest} (e : total x = total y) :
    (plant x y).tree.order = 2*(total x+2)+1 := by
  have a := pool_size (plant x y)
  rw [mass_plant] at a
  omega

/-- beta is the number of extra degrees forced by the count gap. -/
def gain (h : ℕ) : ℕ := if h=0 then 2 else h

def chain : RTree := node (leaves 1)
def fork : RTree := node (chain ::ₘ leaves 1)

def left (h : ℕ) : Forest :=
  if h=0 then chain ::ₘ d ::ₘ 0 else d ::ₘ leaves h

def right (h : ℕ) : Forest :=
  if h=0 then o ::ₘ fork ::ₘ 0 else node (leaves (h+2)) ::ₘ 0

@[simp] theorem chain_size : chain.order = 2 := by rw [chain,order_node,leaves_mass]
@[simp] theorem fork_size : fork.order = 4 := by
  rw [fork,order_node,total_cons,chain_size,leaves_mass]

theorem masses (h : ℕ) : total (left h) = gain h + 3 ∧ total (right h) = gain h + 3 := by
  unfold left right gain
  split_ifs <;> simp only [total_cons,chain_size,fork_size,d_order,o_order,total_zero,order_node,
    leaves_mass] <;> constructor <;> first | trivial | omega

theorem card_left (h : ℕ) : (left h).card = (right h).card+h := by
  unfold left right
  split <;> simp only [Multiset.card_cons,Multiset.card_zero,leaves,Multiset.card_replicate] <;> omega

theorem separate (h : ℕ) (a : RTree) (hx : a ∈ left h) (hy : a ∈ right h) : False := by
  by_cases hz : h=0
  · simp only [left,right,ite_eq_left hz,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with e|e <;>
      have he := congrArg RTree.order e <;>
      simp only [o_order,chain_size,fork_size,d_order] at he <;> omega
  simp only [left,right,ite_eq_right hz,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hx hy
  have he := congrArg RTree.order hy
  rw [order_node,leaves_mass] at he
  rcases hx with rfl|ha
  · rw [d_order] at he; omega
  obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp ha
  rw [o_order] at he
  omega

theorem distinct (h : ℕ) : left h ≠ right h := by
  intro he
  have hh := congrArg total (show left h = 0 from Multiset.eq_zero_of_forall_notMem
    (fun a ha => separate h a ha (he ▸ ha)))
  rw [total_zero,(masses h).1] at hh
  omega

def x (h k : ℕ) : Forest := left h + leaves k
def y (h k : ℕ) : Forest := right h + leaves k
def first (h k : ℕ) := plant (x h k) (y h k)
def second (h k : ℕ) := plant (y h k) (x h k)

theorem x_mass (h k : ℕ) : total (x h k) = k + gain h + 3 := by
  rw [x,total_add,leaves_mass,(masses h).1]
  omega

theorem y_mass (h k : ℕ) : total (y h k) = k + gain h + 3 := by
  rw [y,total_add,leaves_mass,(masses h).2]
  omega

theorem xy_mass (h k : ℕ) : total (x h k) = total (y h k) :=
  (x_mass h k).trans (y_mass h k).symm

theorem x_ne_y (h k : ℕ) : x h k ≠ y h k :=
  fun e => distinct h (add_right_cancel e)

theorem twin_first (h k : ℕ) : (first h k).Twin (k + gain h + 5) := by
  have h₁ := twin_plant (xy_mass h k)
  rw [x_mass] at h₁
  exact h₁

theorem twin_second (h k : ℕ) : (second h k).Twin (k + gain h + 5) := by
  have h₁ := twin_plant (xy_mass h k).symm
  rw [y_mass] at h₁
  exact h₁

theorem size_first (h k : ℕ) : (first h k).tree.order = 2*(k + gain h + 5)+1 := by
  have h₁ := order_plant (xy_mass h k)
  rw [x_mass] at h₁
  exact h₁

theorem size_second (h k : ℕ) : (second h k).tree.order = 2*(k + gain h + 5)+1 := by
  have h₁ := order_plant (xy_mass h k).symm
  rw [y_mass] at h₁
  exact h₁

theorem pool_count (h k : ℕ) : (first h k).pool.card = (second h k).pool.card + h := by
  simp only [first,second,pool_plant,Multiset.card_add,Multiset.card_cons,x,y,card_left h]
  omega

theorem overlap_exact (h k : ℕ) :
    (first h k).pool ∩ (second h k).pool = leaves k + {o} := by
  let a := node (y h k) ::ₘ left h
  let b := node (x h k) ::ₘ right h
  have ha : (first h k).pool = (a + leaves k) + {o} := by
    simp only [first,pool_plant,a,x,Multiset.cons_add]
  have hb : (second h k).pool = (b + leaves k) + {o} := by
    simp only [second,pool_plant,b,y,Multiset.cons_add]
  have hi : a ∩ b = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro t ht
    simp only [a,b,Multiset.mem_inter,Multiset.mem_cons] at ht
    rcases ht with ⟨(rfl|ht),he|hy⟩
    · have e : y h k = x h k := by simpa using congrArg children he
      exact x_ne_y h k e.symm
    · have hle := order_le_total hy
      rw [order_node,y_mass,(masses h).2] at hle
      omega
    · have hle := order_le_total ht
      rw [he,order_node,x_mass,(masses h).1] at hle
      omega
    exact separate h _ ht hy
  rw [ha,hb,← Multiset.inter_add_distrib,← Multiset.inter_add_distrib,hi,zero_add]

theorem common_mass (h k : ℕ) :
    total ((first h k).pool ∩ (second h k).pool) = k+1 := by
  rw [overlap_exact,total_add,leaves_mass]
  simp [total]

theorem pool_distinct (h k : ℕ) : (first h k).pool ≠ (second h k).pool := by
  intro eq
  have hm := common_mass h k
  rw [eq,show (second h k).pool ∩ (second h k).pool = (second h k).pool from inf_idem (second h k).pool,
    second,mass_plant,y_mass,x_mass] at hm
  omega

end StanleyRed.Sharpness.Switch
