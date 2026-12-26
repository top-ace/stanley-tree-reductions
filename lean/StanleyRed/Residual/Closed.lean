module
public import StanleyRed.Residual.Variable

/-! Equality of the full cut polynomial determines the last high coefficient
for every value of the auxiliary variable, even before specialization. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards.Residual
open Polynomial RTree
open scoped Classical

def correction (m : ℕ) : Coef := Y * (1+Y)^(m-1)

def alter (m : ℕ) : R →+* Coef :=
  base.comp (subst m (p m - p 1 * (1+p 1)^(m-1))).toRingHom

theorem correction_ne (m : ℕ) : correction m ≠ 0 := by
  have h : (1+Y) ≠ 0 := by
    intro h
    have e := congrArg (fun f : Coef => f.coeff 0) h
    simp [Y] at e
  exact mul_ne_zero X_ne_zero (pow_ne_zero _ h)

theorem alter_p (m i : ℕ) : alter m (p i) = Y - if m=i then correction m else 0 := by
  change base (subst m _ (p i)) = _
  by_cases h : m=i
  · subst i
    rw [subst_at,ite_eq_left rfl,correction,map_sub,map_mul,map_pow,map_add,map_one,
      base_p,base_p]
  rw [subst_ne _ (Ne.symm h),base_p,ite_eq_right h,sub_zero]

theorem alter_close (m : ℕ) (f : R[X]) :
    alter m (closeP f) =
      Y * (f.map (alter m)).eval 1 - correction m * (f.map (alter m)).coeff m := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg,Polynomial.map_add,coeff_add,eval_add]
    ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, closeP_C_mul_X_pow, map_mul, alter_p,
      Polynomial.map_mul, Polynomial.map_pow,map_X,map_C,eval_mul,eval_pow,eval_C,eval_X,
      coeff_C_mul_X_pow]
    split <;> ring

variable {v w : Frame} {m : ℕ}

theorem alter_below {f : R} (h : Below m f) : alter m f = base f := by
  change base (subst m _ f) = _
  rw [h.subst_eq]

theorem alter_kill {A : RTree} (ha : A.order=m) : alter m A.U = 0 := by
  have h : base A.U = correction m := by
    rw [base_U,correction,← ha,← total_children A,Nat.add_sub_cancel]
  obtain ⟨f,hf,hu⟩ := A.U_top
  rw [ha] at hf hu
  rw [hu,map_add,base_p] at h
  rw [hu,map_add,alter_below hf,alter_p,ite_eq_left rfl,← h]
  ring

theorem alter_low {A : RTree} (ha : A.order < m) : A.D.map (alter m) = A.D.map base := by
  ext i : 2
  rw [coeff_map,coeff_map]
  apply alter_below
  by_cases h : i ≤ A.order
  · rw [D_coeff _ h]
    exact layer_below _ (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by rw [D_degree];omega)]
  exact fun φ _ => map_zero φ

theorem alter_prod {s : Multiset RTree} (h : ∀ A ∈ s, A.order<m) :
    (s.map D).prod.map (alter m) = bag s := by
  rw [bag,Polynomial.map_multiset_prod,Polynomial.map_multiset_prod,
    Multiset.map_map,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun A hA => alter_low (h A hA))

theorem alter_top {s : Multiset RTree} (h : (node s).order = m) :
    (node s).D.map (alter m) = X * bag s := by
  have hc : ∀ d ∈ s, d.order < m :=
    fun d hd => (child_lt (x:=node s) (by simpa using hd)).trans_eq h
  rw [D_eq,L_eq,children_node,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
    alter_kill h,C_0,add_zero,alter_prod hc]

theorem packed (hv : v.Twin m) : v.tree.L.map (alter m) = X^3 * bag v.pool := by
  rw [L_eq,Frame.tree,children_node,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.prod_cons, Polynomial.map_mul, map_X, Polynomial.map_mul, Polynomial.map_mul,
    alter_top hv.1, alter_top hv.2.1,alter_prod hv.2.2,Frame.pool,bag_add,bag_add]
  ring

theorem pool_size (v : Frame) : total v.pool + 3 = v.tree.order := by
  rw [Frame.pool,Frame.tree,total_add,total_add,order_node,total_cons,total_cons,
    order_node,order_node]
  omega

/-- All marked rows strictly above m, and the unmarked shifted value.
The cut weight is an indeterminate, not a numerical sample. -/
def Same (m : ℕ) (f g : R) : Prop :=
  (∀ j, m < j → alter m (MvPolynomial.pderiv j f) = alter m (MvPolynomial.pderiv j g)) ∧
    alter m f = alter m g

theorem Same.of_eq {f g : R} (h : f = g) : Same m f g := by
  subst g
  exact ⟨fun _ _ => rfl,rfl⟩

theorem Same.symm {f g : R} (h : Same m f g) : Same m g f :=
  ⟨fun j hj => (h.1 j hj).symm, h.2.symm⟩

theorem order_le (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U) :
    v.tree.order ≤ w.tree.order := by
  by_contra! he
  have lt : m < v.tree.order := hv.1 ▸ child_lt (x:=v.tree) (y:=node v.left)
    (by simp [Frame.tree])
  have h := e.1 _ lt
  have hl := v.tree.L_monic.coeff_natDegree
  rw [L_degree] at hl
  rw [hv.high lt, hw.high lt, hl,coeff_eq_zero_of_natDegree_lt (by rw [L_degree]; exact he),
    map_one,map_zero] at h
  exact one_ne_zero h

theorem same_size (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U) :
    total v.pool = total w.pool := by
  have h₁ := order_le hv hw e
  have h₂ := order_le hw hv e.symm
  have h₃ := pool_size v
  have h₄ := pool_size w
  omega

theorem endpoint (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U) :
    (X^3 * bag v.pool).coeff m = (X^3 * bag w.pool).coeff m := by
  have h := e.2
  rw [← closeP_L,← closeP_L,alter_close,alter_close,packed hv,packed hw,eval_mul,
    eval_mul,eval_bag,eval_bag,same_size hv hw e] at h
  exact mul_left_cancel₀ (correction_ne m) (sub_right_injective h)

theorem high (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U)
    {j : ℕ} (hj : m ≤ j) :
    (X^3 * bag v.pool).coeff j = (X^3 * bag w.pool).coeff j := by
  rcases eq_or_lt_of_le hj with rfl|hlt
  · exact endpoint hv hw e
  have h := e.1 j hlt
  rw [hv.high hlt, hw.high hlt, ← coeff_map, ← coeff_map, packed hv,packed hw] at h
  exact h

theorem same_of_high (hv : v.Twin m) (hw : w.Twin m) (h : total v.pool = total w.pool)
    (e : ∀ j, m ≤ j → (X^3 * bag v.pool).coeff j = (X^3 * bag w.pool).coeff j) :
    Same m v.tree.U w.tree.U := by
  constructor
  · intro j hj
    rw [hv.high hj, hw.high hj, ← coeff_map, ← coeff_map, packed hv,packed hw,e j hj.le]
  rw [← closeP_L,← closeP_L,alter_close,alter_close,packed hv,packed hw,
    eval_mul,eval_mul,eval_bag,eval_bag,h,e _ le_rfl]

end StanleyRed.Cards.Residual
