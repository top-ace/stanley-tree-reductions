module
public import StanleyRed.Sharpness.Rows

@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness
open Cards Cards.Frame RTree Polynomial
open scoped Classical

def atom (t : RTree) : ℚ[X] := hosts.avoid {t}

theorem avoid_cons (t : RTree) (u : Multiset RTree) :
    hosts.avoid (t ::ₘ u) = atom t + hosts.avoid u := by
  rw [← Multiset.singleton_add,hosts_avoid_add,atom]

/-- The residual summands cancel in pairs: both frames include d, e, and
exactly the same number of leaves after removing the right-bag root. -/
theorem avoid_difference (h : ℕ) :
    hosts.avoid (v h).pool - hosts.avoid (w h).pool =
      liftQ ((-9) * X * (L-1) * L^h) := by
  rw [pool_v,pool_w,hosts_avoid_add,hosts_avoid_add,add_sub_add_right_eq_sub,
    r,s,hosts_avoid_cons,hosts_avoid_cons]
  calc
    _ = C 3 * X * (liftQ (Rbag h) - liftQ (Sbag h)) := by
      simp only [Rbag,Sbag,leaves_succ,avoid_cons,Params.avoid_zero]
      ring
    _ = _ := by
      rw [← map_sub,show Rbag h-Sbag h = -(3*(L-1)*L^h) by
        rw [← middle_difference,neg_sub]]
      simp only [map_neg,map_mul,map_ofNat,liftQ_X]
      ring

/-- Exact difference of the complete marked polynomials. -/
def full_gap (h : ℕ) : ℤ[X] := 9 * X * (X+2)^2 * (X^2 + X + 1) * L^h

theorem mark_gap (h : ℕ) :
    hosts.mark (v h).tree.U - hosts.mark (w h).tree.U = liftQ (full_gap h) := by
  rw [mark_tree,mark_tree,add_sub_add_comm,avoid_difference,← map_sub,← map_add]
  apply congrArg liftQ
  rw [add_sub_add_comm,← mul_sub,← mul_sub,G_difference,K_difference,
    full_gap,pow_succ L h,map_ofNat,L]
  ring

theorem mark_eval_gap (h : ℕ) :
    (hosts.mark (v h).tree.U).eval 1 - (hosts.mark (w h).tree.U).eval 1 =
      243 * (4:ℚ)^h := by
  rw [← eval_sub,mark_gap,full_gap,L]
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat,liftQ_X,eval_mul,eval_add,
    eval_pow,eval_X,eval_ofNat,eval_one]
  norm_num

theorem mark_first_gap (h : ℕ) :
    (hosts.mark (v h).tree.U).coeff 1 - (hosts.mark (w h).tree.U).coeff 1 =
      4 * (3:ℚ)^(h+2) := by
  rw [← coeff_sub,mark_gap,
    show full_gap h = X * (9 * (X+2)^2 * (X^2+X+1) * L^h) by unfold full_gap; ring,
    map_mul,liftQ_X,coeff_X_mul _ 0,coeff_zero_eq_eval_zero,L]
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat,liftQ_X,eval_mul,eval_add,
    eval_pow,eval_X,eval_ofNat,eval_one]
  ring

theorem first_row_gap (h : ℕ) :
    hosts.ev (MvPolynomial.pderiv 1 (v h).tree.U) -
      hosts.ev (MvPolynomial.pderiv 1 (w h).tree.U) = 4 * (3:ℚ)^(h+2) := by
  simpa only [Params.mark_coeff] using mark_first_gap h

theorem U_ne (h : ℕ) : (v h).tree.U ≠ (w h).tree.U := by
  intro he
  have hh := mark_eval_gap h
  rw [he,sub_self] at hh
  exact (mul_ne_zero (by norm_num : (243:ℚ) ≠ 0) (pow_ne_zero _ (by norm_num))) hh.symm

end StanleyRed.Sharpness
