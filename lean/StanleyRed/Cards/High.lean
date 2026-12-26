module
public import StanleyRed.Cards.Eval
public import StanleyRed.Cards.Joint
public import Mathlib.Data.Multiset.UnionInter

@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

namespace Frame

/-- Shift the largest branch variable only after differentiating. -/
def shift (m : ℕ) : R →+* ℚ := hosts.ev.comp (subst m (p m - 3)).toRingHom

theorem shift_low {m : ℕ} {r : R} (h : Below m r) : shift m r = hosts.ev r := by
  change hosts.ev (subst m (p m - 3) r) = _
  rw [h.subst_eq]

theorem shift_U {x : RTree} {m : ℕ} (h : x.order = m) : shift m x.U = 0 := by
  subst m
  have val : hosts.ev x.U = 3 := by
    rw [hosts.ev_U]
    simp [hosts]
  obtain ⟨b,hb,e⟩ := x.U_top
  rw [e, map_add, shift_low hb]
  rw [e, map_add] at val
  change hosts.ev (subst x.order (p x.order - 3) (p x.order)) + _ = 0
  rw [subst_at, map_sub, map_ofNat]
  calc
    _ = hosts.ev (p x.order) + hosts.ev b - 3 := by ring
    _ = 0 := by rw [val, sub_self]

theorem shift_D_low {x : RTree} {m : ℕ} (h : x.order < m) :
    x.D.map (shift m) = liftQ (hosts.branch x) := by
  rw [← hosts.ev_D]
  ext i : 2
  rw [coeff_map, coeff_map]
  apply shift_low
  by_cases hi : i ≤ x.order
  · rw [D_coeff _ hi]
    exact layer_below _ (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by rw [D_degree]; omega)]
  exact fun φ _ => map_zero φ

theorem shift_prod {m : ℕ} {s : Multiset RTree} (h : ∀ d ∈ s, d.order < m) :
    (s.map D).prod.map (shift m) = liftQ (hosts.bag s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons d s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul,
      shift_D_low (h d (by simp)), ih (fun y hy => h y (by simp [hy])),
      Params.bag_cons, map_mul]

theorem shift_D_top {s : Multiset RTree} {m : ℕ} (h : (node s).order = m) :
    (node s).D.map (shift m) = X * liftQ (hosts.bag s) := by
  have hc : ∀ d ∈ s, d.order < m :=
    fun d hd => (child_lt (x := node s) (by simpa using hd)).trans_eq h
  rw [D_eq, L_eq, children_node, Polynomial.map_add, Polynomial.map_mul, map_X,
    map_C, shift_U h, C_0, add_zero, shift_prod hc]

variable {v w : Frame} {m : ℕ}

theorem Twin.high (h : v.Twin m) {j : ℕ} (hj : m < j) :
    MvPolynomial.pderiv j v.tree.U = v.tree.L.coeff j := by
  apply RTree.pderiv_U_high
  intro d hd
  rw [tree,children_node,Multiset.mem_cons,Multiset.mem_cons] at hd
  rcases hd with rfl|rfl|h'
  · exact h.1.trans_lt hj
  · exact h.2.1.trans_lt hj
  exact (h.2.2 _ h').trans hj

theorem Twin.shift_L (h : v.Twin m) :
    v.tree.L.map (shift m) = liftQ (X ^ 3 * v.G) := by
  rw [L_eq,tree,children_node,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.prod_cons, Polynomial.map_mul, map_X, Polynomial.map_mul, Polynomial.map_mul,
    shift_D_top h.1, shift_D_top h.2.1, shift_prod h.2.2, product,a,f,g]
  simp only [map_mul, map_pow, liftQ_X]
  ring

theorem Twin.high_tail (hv : v.Twin m) (hw : w.Twin m) (e : v.tree.U = w.tree.U)
    {j : ℕ} (hj : m < j) : (X ^ 3 * v.G).coeff j = (X ^ 3 * w.G).coeff j := by
  have h := congrArg (fun f => shift m (MvPolynomial.pderiv j f)) e
  rw [hv.high hj, hw.high hj, ← coeff_map, ← coeff_map, hv.shift_L, hw.shift_L] at h
  have coeff (f : ℤ[X]) : (liftQ f).coeff j = (f.coeff j : ℚ) :=
    Polynomial.coeff_map (Int.castRingHom ℚ) j
  rw [coeff,coeff] at h
  exact Int.cast_injective h

theorem pool_dvd (v : Frame) {s : Multiset RTree} (h : s ≤ v.pool) :
    X ^ 3 * hosts.bag s ∣ X ^ 3 * v.G := by
  obtain ⟨r,he⟩ := Multiset.le_iff_exists_add.mp h
  exact ⟨hosts.bag r, by rw [G,he,Params.bag_add,mul_assoc]⟩

/-- A common subbag may be given with multiplicity. It need not respect the host labels. -/
theorem Twin.pool_of_common (hv : v.Twin m) (hw : w.Twin m) (e : v.tree.U = w.tree.U)
    {s : Multiset RTree} (sv : s ≤ v.pool) (sw : s ≤ w.pool) (mass : m - 2 ≤ total s) :
    v.pool = w.pool := by
  let D := X ^ 3 * v.G - X ^ 3 * w.G
  have low : ∀ i : ℕ, m < i → D.coeff i = 0 := by
    intro i hi
    unfold D
    rw [coeff_sub, hv.high_tail hw e hi, sub_self]
  have dvd : X ^ 3 * hosts.bag s ∣ D := dvd_sub (v.pool_dvd sv) (w.pool_dvd sw)
  have zero : D = 0 := by
    by_contra h
    have deg := natDegree_le_of_dvd dvd h
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (hosts.bag_ne_zero _), natDegree_X_pow,
      hosts.bag_degree] at deg
    exact (leadingCoeff_ne_zero.mpr h) (low D.natDegree (by omega))
  exact hosts.bag_injective (mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) (sub_eq_zero.mp zero))

theorem Twin.pool_of_inter (hv : v.Twin m) (hw : w.Twin m) (e : v.tree.U = w.tree.U)
    (mass : m - 2 ≤ total (v.pool ∩ w.pool)) : v.pool = w.pool :=
  hv.pool_of_common hw e Multiset.inter_le_left Multiset.inter_le_right mass

end Frame
end StanleyRed.Cards
