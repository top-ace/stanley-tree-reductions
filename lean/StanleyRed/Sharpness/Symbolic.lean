module
public import StanleyRed.Sharpness.Switch

/-! Sharpness holds even if the shifted observations are retained as
polynomials in the cut weight. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness.Switch
open Cards Cards.Frame Cards.Residual RTree Polynomial
open scoped Classical

def line : Bi := X + C Y

def defect (h : ℕ) : Bi :=
  if h = 0 then X * (line - C (1+Y)) else line^h - C ((1+Y)^h)

theorem bag_o : bag {o} = line := by
  rw [o,bag_single,children_node,total_zero,pow_zero,mul_one,bag_zero,mul_one,line]

theorem bag_many (k : ℕ) : bag (leaves k) = line ^ k := by
  induction k with
  | zero => rw [leaves_zero,bag_zero,pow_zero]
  | succ k ih => rw [leaves_succ,bag_cons,bag_o,ih,pow_succ']

theorem bag_star (k : ℕ) :
    bag {node (leaves k)} = X * line^k + C (Y*(1+Y)^k) := by
  rw [bag_single,children_node,leaves_mass,bag_many]

theorem diff_zero :
    bag (left 0) - bag (right 0) = C (Y*(1+Y)^2) * (X * (line - C (1+Y))) := by
  rw [left,right,ite_eq_left rfl,ite_eq_left rfl,bag_cons,bag_cons,bag_cons,bag_cons,
    bag_zero,mul_one,mul_one,bag_o,fork,bag_single (node (chain ::ₘ leaves 1)),children_node,total_cons,chain_size,
    leaves_mass,bag_cons,bag_many,chain,d,bag_star,bag_star]
  simp only [map_mul,map_pow,map_add,map_one,line]
  ring

theorem diff_pos {h : ℕ} (hh : h ≠ 0) :
    bag (left h) - bag (right h) = C (Y*(1+Y)^2) * (line^h - C ((1+Y)^h)) := by
  rw [left,right,ite_eq_right hh,ite_eq_right hh,bag_cons,bag_cons,bag_zero,mul_one,
    bag_many,d,bag_star,bag_star,pow_add,pow_add (1+Y)]
  simp only [map_mul,map_pow]
  ring

theorem core_diff (h : ℕ) :
    bag (left h) - bag (right h) = C (Y*(1+Y)^2) * defect h := by
  by_cases hz : h = 0
  · subst h
    exact diff_zero
  rw [defect,ite_eq_right hz]
  exact diff_pos hz

theorem diff_plants {u v : Forest} (hm : total u = total v) :
    bag (plant u v).pool - bag (plant v u).pool =
      C (Y*(1+Y)^total u) * (bag u - bag v) * line := by
  rw [pool_plant,pool_plant,bag_add,bag_add,bag_cons,bag_cons,bag_o,bag_single,
    bag_single,children_node,children_node,hm]
  ring

theorem full_diff (h k : ℕ) :
    X^3 * bag (first h k).pool - X^3 * bag (second h k).pool =
      C (Y*(1+Y)^(k+gain h+3)) * (C (Y*(1+Y)^2) *
        (X^3 * (line^(k+1) * defect h))) := by
  rw [← mul_sub,first,second,diff_plants (xy_mass h k),x_mass,x,y,bag_add,bag_add,
    ← sub_mul,core_diff,bag_many,pow_succ]
  ring

theorem line_monic : line.Monic := monic_X_add_C _
theorem line_degree : line.natDegree = 1 := natDegree_X_add_C _

theorem defect_degree (h : ℕ) : (defect h).natDegree = gain h := by
  unfold defect gain
  split_ifs
  · have h₁ : line - C (1+Y) ≠ 0 := by
      intro e
      have ht := @natDegree_sub_C Coef _ line (1+Y)
      rw [e,line_degree,natDegree_zero] at ht
      contradiction
    rw [natDegree_mul X_ne_zero h₁,natDegree_X,natDegree_sub_C,line_degree]
  rw [natDegree_sub_C,natDegree_pow,line_degree,mul_one]

theorem gain_pos (h : ℕ) : 0 < gain h := by unfold gain; split <;> omega

theorem defect_ne (h : ℕ) : defect h ≠ 0 := by
  intro he
  have a := defect_degree h
  rw [he,natDegree_zero] at a
  exact (gain_pos h).ne a

theorem gap_degree (h k : ℕ) :
    (X^3 * bag (first h k).pool - X^3 * bag (second h k).pool).natDegree = k+gain h+4 := by
  have hn (i : ℕ) : Y*(1+Y)^i ≠ 0 := correction_ne (i+1)
  rw [full_diff,natDegree_C_mul (hn _),natDegree_C_mul (hn _),
    natDegree_mul (pow_ne_zero 3 X_ne_zero)
      (mul_ne_zero (pow_ne_zero _ line_monic.ne_zero) (defect_ne _)),
    natDegree_mul (pow_ne_zero _ line_monic.ne_zero) (defect_ne _),natDegree_X_pow,
    natDegree_pow,line_degree,defect_degree]
  omega

theorem symbolic_rows (h k : ℕ) :
    Same (k+gain h+5) (first h k).tree.U (second h k).tree.U := by
  refine same_of_high (twin_first h k) (twin_second h k) ?_ ?_
  · rw [first,second,mass_plant,mass_plant,xy_mass]
  intro j hj
  apply sub_eq_zero.mp
  rw [← coeff_sub]
  exact coeff_eq_zero_of_natDegree_lt ((gap_degree h k).trans_lt (by omega))

end StanleyRed.Sharpness.Switch
