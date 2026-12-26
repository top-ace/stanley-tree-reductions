module
public import StanleyRed.Residual.Support
public import StanleyRed.Residual.Closed

/-! What common high rows imply about two residual bags. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards.Residual
open Polynomial RTree
open scoped Classical
variable {s t u : Multiset RTree} {v w : Frame} {d k m : ℕ}

theorem sum_low (h : total t = total u) (hd : (bag t - bag u).natDegree ≤ d) :
    (∑ i ∈ Finset.range (d+1), (bag t).coeff i) =
    ∑ i ∈ Finset.range (d+1), (bag u).coeff i := by
  have e : (bag t - bag u).eval 1 = 0 := by
    rw [eval_sub,eval_bag,eval_bag,h,sub_self]
  rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le hd), eval_finsetSum] at e
  simp only [eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,coeff_sub,
    Finset.sum_sub_distrib,sub_eq_zero] at e
  exact e

theorem equal_low (h : total t = total u) (hd : (bag t - bag u).natDegree ≤ d) (k : ℕ) :
    leftMass t k ≤ d ↔ leftMass u k ≤ d := by
  rw [trim_low,trim_low,sum_low h hd]

theorem leftMass_bound (h : total t = total u) (k : ℕ)
    (hne : leftMass t k ≠ leftMass u k) :
    max (leftMass t k) (leftMass u k) ≤ (bag t - bag u).natDegree := by
  let r := (bag t - bag u).natDegree
  have hl := equal_low h (d:=max r (leftMass u k)) (le_max_left _ _) k
  have hr := equal_low h (d:=max r (leftMass t k)) (le_max_left _ _) k
  have a := hl.mpr (le_max_right ..)
  have b := hr.mp (le_max_right ..)
  change max _ _ ≤ r
  omega

theorem degree_low (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U)
    (hs : v.pool = s+t) (hu : w.pool = s+u) (ne : v.pool ≠ w.pool) :
    total s + 3 + (bag t - bag u).natDegree < m := by
  have hn : bag t - bag u ≠ 0 := by
    intro he
    exact ne (by rw [hs, hu, injective (sub_eq_zero.mp he)])
  let P := X^3 * bag s * (bag t - bag u)
  have hp : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 X_ne_zero) (bag_shape s).1.ne_zero) hn
  have he : P = X^3 * bag v.pool - X^3 * bag w.pool := by
    rw [hs,hu,bag_add,bag_add]
    unfold P
    ring
  have hdeg : P.natDegree = total s + 3 + (bag t - bag u).natDegree := by
    unfold P
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero 3 X_ne_zero) (bag_shape s).1.ne_zero) hn,
        natDegree_mul (pow_ne_zero 3 X_ne_zero) (bag_shape s).1.ne_zero,
        natDegree_X_pow,(bag_shape s).2, Nat.add_comm 3]
  rw [← hdeg]
  by_contra! h
  have he' := high hv hw e h
  apply leadingCoeff_ne_zero.mpr hp
  change P.coeff P.natDegree = 0
  conv_lhs => arg 1; rw [he]
  rw [coeff_sub,he',sub_self]

theorem mass_eq (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U) (hs : v.pool = s+t) (hu : w.pool = s+u) :
    total t = total u := by
  have ht := same_size hv hw e
  rwa [hs,hu,total_add,total_add,add_right_inj] at ht

/-- If the two sorted lists first differ at a large residual mass,
then the full cut polynomials could not have agreed. -/
theorem residual_bound (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U)
    (hs : v.pool = s+t) (hu : w.pool = s+u)
    (hne : leftMass t k ≠ leftMass u k) :
    total s + 3 + max (leftMass t k) (leftMass u k) < m := by
  have ne : v.pool ≠ w.pool := by
    intro he
    have h : t = u := add_left_cancel (hs.symm.trans (he.trans hu))
    exact hne (by rw [h])
  exact lt_of_le_of_lt (Nat.add_le_add_left (leftMass_bound (mass_eq hv hw e hs hu) k hne) _)
    (degree_low hv hw e hs hu ne)

theorem empty_row (s : Multiset RTree) :
    (bag s).coeff 0 = Y ^ s.card * (1+Y) ^ (total s - s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h : s.card ≤ total s := by
      clear ih
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z t ht =>
        have := z.order_pos
        rw [Multiset.card_cons,total_cons]
        omega
    have ha := a.total_children
    have ht : total (a ::ₘ s) - (a ::ₘ s).card = total a.children + (total s-s.card) := by
      rw [total_cons,Multiset.card_cons]
      omega
    rw [bag_cons,mul_coeff_zero,ih,bag_single,coeff_add,coeff_X_mul_zero,zero_add,
      coeff_C_zero,ht,Multiset.card_cons,pow_succ,pow_add]
    ring

theorem equal_count (h : total t = total u) (hc : t.card = u.card)
    (hd : (bag t - bag u).natDegree ≤ 1) : t = u := by
  have hl := sum_low h hd
  have he : (bag t).coeff 0 = (bag u).coeff 0 := by rw [empty_row,empty_row,h,hc]
  rw [Finset.sum_range_succ,Finset.sum_range_one,Finset.sum_range_succ,
    Finset.sum_range_one,he] at hl
  have h₁ := add_left_cancel hl
  apply injective
  ext j : 2
  rcases j with _|_|j
  · exact he
  · exact h₁
  exact sub_eq_zero.mp (by rw [← coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega)])

theorem pool_of_equal_count (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U)
    (hc : v.pool.card = w.pool.card) (sv : s ≤ v.pool) (sw : s ≤ w.pool)
    (mass : m-5 ≤ total s) : v.pool = w.pool := by
  obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp sv
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp sw
  by_contra ne
  have hd := degree_low hv hw e ht hu ne
  rw [ht,hu,Multiset.card_add,Multiset.card_add] at hc
  exact ne (by rw [ht,hu,equal_count (mass_eq hv hw e ht hu) (Nat.add_left_cancel hc) (by omega)])

end StanleyRed.Cards.Residual
