module
public import StanleyRed.Cards.Detect

/-! Use the shifted value of U itself to recover the boundary coefficient
of the pool product. Evaluation at -2 then saves one more unit of mass. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open Polynomial RTree
open scoped Classical
namespace Frame

theorem eval_bag_neg_two (s : Multiset RTree) : (hosts.bag s).eval (-2) = 1 := by
  have hm (u : Multiset RTree) (h : ∀ d ∈ u, (hosts.branch d).eval (-2) = 1) :
      (hosts.bag u).eval (-2) = 1 := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons d u ih =>
      rw [Params.bag_cons,eval_mul,h d (by simp),ih (fun a ha => h a (by simp [ha])),one_mul]
  apply hm
  intro d hd
  clear hd
  induction d using RTree.induction with
  | h u ih =>
    rw [Params.branch_node,eval_add,eval_mul,eval_X,hm u ih,eval_C]
    norm_num [hosts]

theorem shift_succ (m i : ℕ) :
    shift m (p (i+1)) = 3*(-2 : ℚ)^i - if m=i+1 then 3 else 0 := by
  have he : hosts.ev (p (i+1)) = 3*(-2 : ℚ)^i := by
    rw [Params.ev_p]
    norm_num [hosts]
  change hosts.ev (subst m _ _) = _
  by_cases h : m=i+1
  · subst m
    rw [subst_at,map_sub,he,map_ofNat,ite_eq_left rfl]
  rw [subst_ne _ (Ne.symm h),he,ite_eq_right h,sub_zero]

theorem shift_close_X (m : ℕ) (f : R[X]) :
    shift m (closeP (X*f)) =
      3 * (f.map (shift m)).eval (-2) - 3 * ((X*f).map (shift m)).coeff m := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, hf, hg, Polynomial.map_add, Polynomial.map_add,
      coeff_add,eval_add]
    ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', closeP_C_mul_X_pow,
      map_mul,shift_succ,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_pow,map_X,map_C,eval_mul,eval_C,eval_pow,eval_X,
      coeff_C_mul_X_pow]
    split <;> ring

theorem shift_close_L (m : ℕ) (x : RTree) :
    (-2 : ℚ) * shift m x.U =
      3 * (x.L.map (shift m)).eval (-2) + 6 * (x.L.map (shift m)).coeff m := by
  rw [← closeP_L,L_eq,shift_close_X,Polynomial.map_mul,map_X,eval_mul,eval_X]
  ring

theorem lift_eval_neg_two (f : ℤ[X]) :
    (liftQ f).eval (-2) = ((f.eval (-2) : ℤ) : ℚ) := by
  let φ := Int.castRingHom ℚ
  change (f.map φ).eval (-2) = φ _
  rw [eval_map, ← eval₂_at_apply]
  simp [φ]

variable {v w : Frame} {m : ℕ}

theorem Twin.endpoint (h : v.Twin m) :
    shift m v.tree.U = 12 - 3 * (((X ^ 3 * v.G).coeff m : ℤ) : ℚ) := by
  have he := shift_close_L m v.tree
  rw [h.shift_L, lift_eval_neg_two, eval_mul, eval_pow, eval_X, G, eval_bag_neg_two,
    show (liftQ (X ^ 3 * hosts.bag v.pool)).coeff m = _ from
      Polynomial.coeff_map (Int.castRingHom ℚ) m] at he
  change (-2 : ℚ) * shift m v.tree.U =
    3 * (((-2:ℤ)^3*1 : ℤ) : ℚ) + 6 * (((X ^ 3 * v.G).coeff m : ℤ) : ℚ) at he
  norm_num at he
  linarith

theorem Twin.closed_tail (hv : v.Twin m) (hw : w.Twin m) (e : v.tree.U = w.tree.U)
    {j : ℕ} (hj : m ≤ j) : (X ^ 3 * v.G).coeff j = (X ^ 3 * w.G).coeff j := by
  rcases eq_or_lt_of_le hj with rfl|hlt
  · have he := congrArg (shift m) e
    rw [hv.endpoint,hw.endpoint] at he
    have hm := mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) (sub_right_injective he)
    exact Int.cast_injective hm
  exact hv.high_tail hw e hlt

theorem pool_of_rows
    (rows : ∀ j, m ≤ j → (X ^ 3 * v.G).coeff j = (X ^ 3 * w.G).coeff j)
    {s : Multiset RTree} (sv : s ≤ v.pool) (sw : s ≤ w.pool)
    (mass : m - 4 ≤ total s) : v.pool = w.pool := by
  obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp sv
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp sw
  let D := hosts.bag t - hosts.bag u
  have hz : D.eval (-2) = 0 := by rw [show D = _ - _ from rfl,eval_sub,eval_bag_neg_two,
    eval_bag_neg_two,sub_self]
  have hd : D = 0 := by
    by_contra hne
    have pos : 0 < D.natDegree := by
      by_contra! hn
      have hk := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
      rw [hk,eval_C] at hz
      exact hne (hk.trans (by rw [hz,C_0]))
    let p := X ^ 3 * hosts.bag s * D
    have hp : p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 X_ne_zero) (hosts.bag_ne_zero _)) hne
    have he : p = X ^ 3 * v.G - X ^ 3 * w.G := by
      rw [G,G,ht,hu,Params.bag_add,Params.bag_add]
      unfold p D
      ring
    have hm : m ≤ p.natDegree := by
      unfold p
      rw [natDegree_mul (mul_ne_zero (pow_ne_zero 3 X_ne_zero) (hosts.bag_ne_zero _)) hne,
        natDegree_mul (pow_ne_zero 3 X_ne_zero) (hosts.bag_ne_zero _),
        natDegree_X_pow,Params.bag_degree]
      omega
    have hl := rows _ hm
    exact (leadingCoeff_ne_zero.mpr hp)
      (show p.coeff p.natDegree = 0 by
        conv_lhs => arg 1; rw [he]
        rw [coeff_sub,hl,sub_self])
  exact ht.trans ((congrArg (s+·) (hosts.bag_injective (sub_eq_zero.mp hd))).trans hu.symm)

theorem Twin.pool_of_common_four (hv : v.Twin m) (hw : w.Twin m)
    (e : v.tree.U = w.tree.U) {s : Multiset RTree} (sv : s ≤ v.pool) (sw : s ≤ w.pool)
    (mass : m - 4 ≤ total s) : v.pool = w.pool :=
  pool_of_rows (fun _ h => hv.closed_tail hw e h) sv sw mass

theorem Twin.pool_of_inter_four (hv : v.Twin m) (hw : w.Twin m)
    (e : v.tree.U = w.tree.U) (mass : m - 4 ≤ total (v.pool ∩ w.pool)) : v.pool = w.pool :=
  hv.pool_of_common_four hw e Multiset.inter_le_left Multiset.inter_le_right mass

end Frame
open SimpleGraph Cuts

variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W} {v w : Frame} {m : ℕ}

/-- The fourth theorem with two fewer units of common mass. -/
theorem two_largest_four (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    (hv : v.Twin m) (hw' : w.Twin m)
    (u : cutU G = cutU H) (mass : m - 4 ≤ total (v.pool ∩ w.pool)) :
    v.pool = w.pool ∧ v.SameAllocation w ∧ ∃ e : G ≃g H, e r = s := by
  have e : v.tree.U = w.tree.U := by rw [← gv,← hw,rooted_U,rooted_U,u]
  have p := hv.pool_of_inter_four hw' e mass
  exact ⟨p,three_hosts hG hH gv hw hv.balanced hw'.balanced u p⟩

theorem necessary_gap_four (h : G.IsTree) (k : H.IsTree) (u : cutU G = cutU H)
    (bad : ¬ Nonempty (G ≃g H)) (gv : rooted h r = v.tree) (hv : v.Twin m) :
    (∃ (s : W) (w : Frame), rooted k s = w.tree ∧ w.Twin m) ∧
      ∀ (s : W) (w : Frame), rooted k s = w.tree → w.Twin m →
        total (v.pool ∩ w.pool) + 4 < m := by
  refine ⟨Detect.transfer h k u gv hv,?_⟩
  intro s w hw hw'
  by_contra! hh
  obtain ⟨_,_,e,_⟩ := two_largest_four h k gv hw hv hw' u (by omega)
  exact bad ⟨e⟩

end StanleyRed.Cards
