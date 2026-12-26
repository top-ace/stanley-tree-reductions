module
public import StanleyRed.Sharpness.Polynomials

@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness
open Cards Cards.Frame RTree Polynomial
open scoped Classical

theorem matching_tail (h j : ℕ) (hj : h+6 ≤ j) :
    (X^3 * (v h).G).coeff j = (X^3 * (w h).G).coeff j := by
  have hb := coeff_eq_zero_of_natDegree_lt ((degree_gap h).trans_lt (by omega : h+5 < j))
  rwa [coeff_sub,sub_eq_zero] at hb

/-- Every open row retained by the high-marker method agrees. -/
theorem high_equal (h j : ℕ) (hj : h+6 < j) :
    shift (h+6) (MvPolynomial.pderiv j (v h).tree.U) =
      shift (h+6) (MvPolynomial.pderiv j (w h).tree.U) := by
  rw [(twin_v h).high hj,(twin_w h).high hj,← coeff_map,← coeff_map,
    (twin_v h).shift_L,(twin_w h).shift_L]
  have coeff (f : ℤ[X]) : (liftQ f).coeff j = (f.coeff j : ℚ) :=
    Polynomial.coeff_map (Int.castRingHom ℚ) j
  rw [coeff,coeff,matching_tail h j hj.le]

/-- The additional shifted endpoint statistic also agrees. -/
theorem endpoint_equal (h : ℕ) :
    shift (h+6) (v h).tree.U = shift (h+6) (w h).tree.U := by
  rw [(twin_v h).endpoint,(twin_w h).endpoint,matching_tail h _ le_rfl]

/-- The very next degree below the retained range is the first mismatch
when one reads downwards. -/
theorem boundary_gap (h : ℕ) :
    (X^3 * (v h).G).coeff (h+5) - (X^3 * (w h).G).coeff (h+5) = 9 := by
  have hl : L.Monic := by
    rw [show L = X + C (3:ℤ) by rw [L,map_ofNat]]
    exact monic_X_add_C _
  have hp : (L-1).Monic := by
    rw [show L-1 = X + C (2:ℤ) by rw [L,map_ofNat]; ring]
    exact monic_X_add_C _
  have hm := (monic_X_pow (R:=ℤ) 3).mul (hp.mul (hl.pow (h+1)))
  have hn : (X^3 * ((L-1)*L^(h+1))).natDegree = h+5 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero hp.ne_zero (pow_ne_zero _ hl.ne_zero)),
      natDegree_mul hp.ne_zero (pow_ne_zero _ hl.ne_zero),natDegree_X_pow,natDegree_pow,
      degree_L,degree_pred]
    omega
  rw [← coeff_sub,← mul_sub,G_difference,
    show X^3 * (9 * (L-1) * L^(h+1)) = C (9:ℤ) * (X^3 * ((L-1) * L^(h+1))) by
      rw [map_ofNat]; ring,
    coeff_C_mul,← hn,hm.coeff_natDegree,mul_one]

theorem pool_ne (h : ℕ) : (v h).pool ≠ (w h).pool := by
  intro he
  have hg : (v h).G = (w h).G := congrArg hosts.bag he
  have hh := boundary_gap h
  rw [hg,sub_self] at hh
  norm_num at hh

end StanleyRed.Sharpness
