module
public import StanleyRed.Cards.Hosts
public import StanleyRed.Decoration.Barrier
public import StanleyRed.Counterexample
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

namespace Detect
open Decoration
variable {x : RTree} {m : ℕ}

/-- Keep every block of size at least m and attach weight two to each.
The evaluation is nonnegative even when a cut has equal-sized sides. -/
def cutoff (m : ℕ) : R →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval (fun i => if i < m then 0 else 2)

theorem cutoff_p (m i : ℕ) : cutoff m (p i) = if i < m then 0 else 2 :=
  MvPolynomial.aeval_X _ _

theorem nonneg (m i : ℕ) : 0 ≤ cutoff m (p i) := by
  rw [cutoff_p]
  split <;> norm_num

theorem branch_map (hx : x.order ≤ m) :
    x.D.map (cutoff m).toRingHom = X ^ x.order + C (if x.order = m then 2 else 0) := by
  have hL : x.L.map (cutoff m).toRingHom = X ^ x.order := by
    apply isolated_L
    intro i _ hi
    change cutoff m (p i) = 0
    rw [cutoff_p,ite_eq_left (hi.trans_le hx)]
  rw [D_eq,Polynomial.map_add,hL,map_C,← closeP_L,closeP_power _ hL]
  change X ^ x.order + C (cutoff m (p x.order)) = _
  rw [cutoff_p]
  split_ifs <;> first | rfl | omega

theorem low_prod (s : Multiset RTree) (h : ∀ y ∈ s, y.order < m) :
    (s.map D).prod.map (cutoff m).toRingHom = X ^ total s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    have hy := h y (by simp)
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,branch_map hy.le,
      ite_eq_right hy.ne,C_0,add_zero,ih (fun z hz => h z (by simp [hz])),total_cons,pow_add]

theorem atom_only (hn : m < x.order) (h : ∀ y ∈ x.children, y.order ≤ m) :
    cutoff (m+1) x.U = 2 := by
  have he : x.L.map (cutoff (m+1)).toRingHom = X ^ x.order := by
    rw [L_eq, Polynomial.map_mul, map_X,low_prod x.children (fun y hy => Nat.lt_succ_of_le (h y hy)),
      ← x.total_children,pow_succ']
  change (cutoff (m+1)).toRingHom x.U = _
  rw [← closeP_L,closeP_power _ he]
  change cutoff (m+1) (p x.order) = _
  rw [cutoff_p,ite_eq_right (by omega)]

theorem bound (hb : Balanced x) (h : cutoff (m+1) x.U = 2) : ∀ y ∈ x.children, y.order ≤ m := by
  intro y hy
  by_contra! hbig
  have he := hb y hy
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hy
  have eq : x = graftR (node s) y := by rw [graftR, children_node, ← hs, node_children]
  rw [eq,order_graftR] at he
  have hu := U_ge_cut (nonneg (m+1)) (node s) y
  rw [← eq,h,cutoff_p,cutoff_p,ite_eq_right (by omega),ite_eq_right (by omega)] at hu
  norm_num at hu

theorem prod_top (m : ℕ) (s : Multiset RTree) :
    ((s.map D).prod.map (cutoff m).toRingHom).coeff (total s) = 1 := by
  have he := (node s).L_monic.coeff_natDegree
  rw [L_degree,order_node,L_eq,children_node,coeff_X_mul] at he
  rw [coeff_map,he,map_one]

def big (m : ℕ) (s : Multiset RTree) := s.filter (fun y => y.order = m)

theorem count_aux (s : Multiset RTree) (hm : 0 < m) (hs : ∀ y ∈ s, y.order ≤ m) :
    ((s.map D).prod.map (cutoff m).toRingHom * X ^ m).coeff (total s) =
      2 * ((big m s).card : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [big,coeff_X_pow,hm.ne]
  | @cons y s ih =>
    have hy := hs y (by simp)
    rw [Multiset.map_cons, Multiset.prod_cons,Polynomial.map_mul,branch_map hy,
      total_cons, Nat.add_comm y.order,add_mul,add_mul,coeff_add]
    have hmul (f : ℚ[X]) :
        (X ^ y.order * f * X ^ m).coeff (total s + y.order) = (f * X ^ m).coeff (total s) := by
      rw [mul_assoc,mul_comm,coeff_mul_X_pow]
    rw [hmul,ih (fun z hz => hs z (by simp [hz]))]
    unfold big
    by_cases he : y.order = m
    · rw [ite_eq_left he,he,coeff_mul_X_pow,coeff_C_mul,prod_top,
        Multiset.filter_cons_of_pos (p:=fun a : RTree => a.order = m) s he,Multiset.card_cons, Nat.cast_add,Nat.cast_one]
      ring
    rw [ite_eq_right he,C_0,zero_mul,zero_mul,coeff_zero,add_zero,
      Multiset.filter_cons_of_neg (p:=fun a : RTree => a.order = m) s he]

theorem number (hm : 0 < m) (hn : m + m < x.order)
    (hx : ∀ y ∈ x.children, y.order ≤ m) :
    cutoff m (MvPolynomial.pderiv (x.order - m) x.U) = 2 * ((big m x.children).card : ℚ) := by
  rw [x.pderiv_U_high (fun y hy => lt_of_le_of_lt (hx y hy) (by omega))]
  change (cutoff m).toRingHom (x.L.coeff _) = _
  have ht := x.total_children
  rw [← coeff_map, L_eq, Polynomial.map_mul,map_X,
    show x.order - m = (total x.children - m) + 1 by omega, coeff_X_mul,
    ← count_aux _ hm hx,coeff_mul_X_pow',ite_eq_left (by omega)]

def Certified (n m : ℕ) (u : R) : Prop :=
  0 < m ∧ m+m < n ∧ cutoff (m+1) u = 2 ∧ cutoff m (MvPolynomial.pderiv (n-m) u) = 4

theorem witness_of_certified (hb : Balanced x) (h : Certified x.order m x.U) :
    ∃ v : Frame, x = v.tree ∧ v.Twin m := by
  obtain ⟨hm,hn,ha,ht⟩ := h
  have hall := bound hb ha
  rw [number hm hn hall] at ht
  have he : (big m x.children).card = 2 := by
    have hh : ((big m x.children).card : ℚ) = 2 :=
      mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) (ht.trans (by norm_num))
    exact_mod_cast hh
  obtain ⟨l,r,he⟩ := Multiset.card_eq_two.mp he
  have hl := Multiset.mem_filter.mp (show l ∈ big m x.children by rw [he];simp)
  have hr := Multiset.mem_filter.mp (show r ∈ big m x.children by rw [he];simp)
  let c := x.children.filter fun a => ¬ a.order = m
  have eq : {l,r} + c = x.children := by
    rw [← he]
    exact Multiset.filter_add_not _ _
  refine ⟨⟨c,l.children,r.children⟩,?_,?_,?_,?_⟩
  · have h : l ::ₘ r ::ₘ c = x.children := by simpa using eq
    simp only [Frame.tree,node_children,h]
  · exact (congrArg order (node_children l)).trans hl.2
  · exact (congrArg order (node_children r)).trans hr.2
  intro d hd
  obtain ⟨hy,hne⟩ := Multiset.mem_filter.mp hd
  exact lt_of_le_of_ne (hall _ hy) hne

theorem certified_of_twin {v : Frame} (h : v.Twin m) :
    Certified v.tree.order m v.tree.U := by
  obtain ⟨hl,hr,hc⟩ := h
  have hm := (node v.left).order_pos.trans_eq hl
  have hn : m + m < v.tree.order := by
    rw [Frame.tree,order_node,total_cons,total_cons,hl,hr]
    omega
  have hb : ∀ y ∈ v.tree.children, y.order ≤ m := by
    intro y hy
    rw [Frame.tree,children_node,Multiset.mem_cons,Multiset.mem_cons] at hy
    rcases hy with rfl|rfl|hy
    · exact hl.le
    · exact hr.le
    exact (hc y hy).le
  have hz : big m v.central = 0 :=
    Multiset.filter_eq_nil.mpr (fun y hy => (hc y hy).ne)
  refine ⟨hm,hn,atom_only (by omega) hb,?_⟩
  rw [number hm hn hb,Frame.tree,children_node,big,
    Multiset.filter_cons_of_pos (p:=fun y : RTree => y.order = m) _ hl,
    Multiset.filter_cons_of_pos (p:=fun y : RTree => y.order = m) _ hr]
  unfold big at hz
  rw [hz]
  norm_num

open SimpleGraph Cuts
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- An intrinsic test on ordinary U for the two-largest-arm domain. -/
theorem certified_iff (h : G.IsTree) :
    Certified (Fintype.card V) m (cutU G) ↔
    ∃ (r : V) (v : Frame), rooted h r = v.tree ∧ v.Twin m := by
  constructor
  · intro hu
    obtain ⟨r⟩ := h.connected.nonempty
    obtain ⟨x,hx⟩ := from_graph G r h
    obtain ⟨y,hr,hb⟩ := balance x
    obtain ⟨r',hy⟩ := hx.changeRoot hr
    rw [hy.agrees.2.1,hy.agrees.2.2.2] at hu
    obtain ⟨v,hv,ht⟩ := witness_of_certified hb hu
    exact ⟨r',v,(rooted_eq h hy).trans hv,ht⟩
  rintro ⟨r,v,hv,ht⟩
  rw [← rooted_size h r,← rooted_U h r,hv]
  exact certified_of_twin ht

theorem transfer (h : G.IsTree) (k : H.IsTree) (u : cutU G = cutU H)
    {r : V} {v : Frame} (hv : rooted h r = v.tree) (ht : v.Twin m) :
    ∃ (s : W) (w : Frame), rooted k s = w.tree ∧ w.Twin m := by
  have hc : Certified (Fintype.card V) m (cutU G) := (certified_iff h).mpr ⟨r,v,hv,ht⟩
  rw [equal_order h k u,u] at hc
  exact (certified_iff k).mp hc

/-- In a putative counterexample, the rival has the same domain, and every
rival realization has common mass at most m−3. -/
theorem necessary_gap (h : G.IsTree) (k : H.IsTree) (u : cutU G = cutU H)
    (bad : ¬ Nonempty (G ≃g H))
    {r : V} {v : Frame} (hv : rooted h r = v.tree) (ht : v.Twin m) :
    (∃ (s : W) (w : Frame), rooted k s = w.tree ∧ w.Twin m) ∧
      ∀ (s : W) (w : Frame), rooted k s = w.tree → w.Twin m →
        total (v.pool ∩ w.pool) + 2 < m := by
  refine ⟨transfer h k u hv ht,?_⟩
  intro s w hw hw'
  by_contra! hh
  obtain ⟨_,_,e,_⟩ := two_largest h k hv hw ht hw' u (by omega)
  exact bad ⟨e⟩

end Detect
end StanleyRed.Cards
