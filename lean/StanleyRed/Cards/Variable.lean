module
public import StanleyRed.Cards.Joint
public import StanleyRed.Mark

@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

/-! Work over an arbitrary rational algebra, so the boundary value can itself
be a free polynomial variable. No division by Y occurs in these identities. -/
namespace Boundary
variable {S : Type} [CommRing S] [Algebra ℚ S] (Y : S)

def ev : R →+* S :=
  (MvPolynomial.aeval (fun i : ℕ => Y * (1 - Y) ^ (i - 1))).toRingHom

def val (f : R[X]) : S := (f.map (ev Y)).eval (1-Y)

theorem close_X (f : R[X]) : ev Y (closeP (X * f)) = Y * val Y f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, hf, hg]
    simp [val,mul_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', closeP_C_mul_X_pow,map_mul]
    have hp : ev Y (p (i+1)) = Y * (1 - Y)^i := by simp [ev,p]
    rw [hp]
    simp only [val, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      eval_mul, eval_C, eval_pow, eval_X]
    ring

theorem val_prod (s : Multiset RTree) : val Y (s.map D).prod = 1 := by
  have hm (u : Multiset RTree) (h : ∀ d ∈ u, val Y d.D = 1) : val Y (u.map D).prod = 1 := by
    induction u using Multiset.induction_on with
    | empty => simp [val]
    | @cons d u ih =>
      have hd := h d (by simp)
      have hu := ih (fun x hx => h x (by simp [hx]))
      rw [Multiset.map_cons, Multiset.prod_cons]
      simp only [val, Polynomial.map_mul, eval_mul] at hd hu ⊢
      rw [hd,hu,one_mul]
  apply hm
  intro x hx
  clear hx
  induction x using RTree.induction with
  | h u ih =>
    have h := hm u ih
    rw [D_eq, ← closeP_L, L_eq, children_node]
    simp only [val, Polynomial.map_add, Polynomial.map_mul, map_X,map_C,
      eval_mul, eval_X, eval_add,eval_C]
    change (1 - Y) * val Y (u.map D).prod + ev Y (closeP (X * (u.map D).prod)) = 1
    rw [close_X,h,mul_one,mul_one,sub_add_cancel]

theorem ev_U (x : RTree) : ev Y x.U = Y := by
  rw [← closeP_L, L_eq, close_X, val_prod, mul_one]

def bag (s : Multiset RTree) : S[X] := (s.map D).prod.map (ev Y)

theorem bag_add (s u : Multiset RTree) : bag Y (s+u) = bag Y s * bag Y u := by
  rw [bag, Multiset.map_add, Multiset.prod_add, Polynomial.map_mul]
  rfl

theorem bag_cons (s u : Multiset RTree) :
    bag Y (node s ::ₘ u) = (C Y + X * bag Y s) * bag Y u := by
  rw [bag, Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul,
    D_eq, L_eq, children_node, Polynomial.map_add, Polynomial.map_mul, map_X,
    map_C, ev_U,add_comm]
  rfl

def mark (u : R) : S[X] := ∑ i ∈ u.vars, C (ev Y (MvPolynomial.pderiv i u)) * X ^ i

theorem mark_coeff (u : R) (j : ℕ) :
    (mark Y u).coeff j = ev Y (MvPolynomial.pderiv j u) := by
  rw [mark,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j ∈ u.vars
  · simp [h]
  simp [h,MvPolynomial.pderiv_eq_zero_of_notMem_vars h]

def away (s : Multiset RTree) := mark Y (node s).U - X * bag Y s

theorem mark_node (s : Multiset RTree) :
    mark Y (node s).U = X * bag Y s + away Y s := by
  unfold away
  ring

theorem away_coeff (s : Multiset RTree) (j : ℕ) :
    (away Y s).coeff j = Y * val Y (dcoeff j (s.map D).prod) := by
  have h : (node s).L.map (ev Y) = X * bag Y s := by
    rw [L_eq, children_node, Polynomial.map_mul,map_X]
    rfl
  rw [away, coeff_sub, mark_coeff, ← h, coeff_map, ← closeP_L, pderiv_closeP,
    map_add, add_sub_cancel_left, L_eq, children_node, dcoeff_mul,
    dcoeff_X, zero_mul, zero_add, close_X]

theorem away_add (s u : Multiset RTree) : away Y (s+u) = away Y s + away Y u := by
  ext j
  rw [coeff_add, away_coeff, away_coeff, away_coeff,
    Multiset.map_add, Multiset.prod_add, dcoeff_mul]
  have hs := val_prod Y s
  have hu := val_prod Y u
  simp only [val, Polynomial.map_mul,Polynomial.map_add, eval_add,eval_mul] at hs hu ⊢
  rw [hs,hu,mul_one,one_mul,mul_add]

theorem away_cons (s u : Multiset RTree) :
    away Y (node s ::ₘ u) = away Y s + C Y * (X * bag Y s) + away Y u := by
  rw [← Multiset.singleton_add, away_add]
  congr 1
  ext i
  rw [coeff_add, coeff_C_mul, away_coeff, Multiset.map_singleton,
    Multiset.prod_singleton, D_eq, map_add, dcoeff_C]
  simp only [val, Polynomial.map_add, eval_add, map_C, eval_C]
  rw [← mark_coeff,mark_node,coeff_add,L_eq, children_node, dcoeff_mul,
    dcoeff_X,zero_mul,zero_add,away_coeff]
  simp only [val,Polynomial.map_mul,map_X,eval_mul,eval_X]
  ring

/-- The marked part containing a host, divided by the initial X. -/
def H (a f g : S[X]) := C Y ^ 2 * a + C Y * (f+g) +
  X * C Y * a * (f+g) + X ^ 2 * a * f * g

def K (a f g : S[X]) := C Y * a + (1+X*a)*(f+g)

theorem four_terms (v : Frame) :
    mark Y v.tree.U = away Y v.pool +
      X * H Y (bag Y v.central) (bag Y v.left) (bag Y v.right) := by
  rw [Frame.tree,mark_node,bag_cons,bag_cons,away_cons,away_cons,
    Frame.pool,away_add,away_add,H]
  ring

omit [Algebra ℚ S] in
theorem remove_full (a f g : S[X]) :
    H Y a f g - X^2 * (a*f*g) = C Y * K Y a f g := by
  unfold H K
  ring

omit [Algebra ℚ S] in
theorem joint_identity (a f g : S[X]) :
    X * K Y a f g + C Y = (1 + X * a) * (C Y + X * (f+g)) := by
  unfold K
  ring

end Boundary
end StanleyRed.Cards
