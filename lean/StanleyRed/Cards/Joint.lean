module
public import StanleyRed.Cards.Factors

@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

/-- Actual child bags at the central vertex and the two adjacent hosts. -/
structure Frame where
  central : Multiset RTree
  left : Multiset RTree
  right : Multiset RTree

namespace Frame
variable (v w : Frame)

def tree := node (node v.left ::ₘ node v.right ::ₘ v.central)

def pool := v.central + v.left + v.right

def Balanced := total v.left = total v.right

/-- A is the common order of the two maximal branches, roots included. -/
def Twin (A : ℕ) : Prop :=
  (node v.left).order = A ∧ (node v.right).order = A ∧ ∀ d ∈ v.central, d.order < A

theorem Twin.balanced {v : Frame} {A : ℕ} (h : v.Twin A) : v.Balanced := by
  obtain ⟨l,r,_⟩ := h
  rw [order_node] at l r
  exact Nat.add_right_cancel (l.trans r.symm)

/-- The only permitted freedom in distributing the complete true pool. -/
def SameAllocation : Prop :=
  v.central = w.central ∧
    ((v.left = w.left ∧ v.right = w.right) ∨ (v.left = w.right ∧ v.right = w.left))

theorem SameAllocation.tree_eq {v w : Frame} (h : v.SameAllocation w) : v.tree = w.tree := by
  rcases h with ⟨c, ⟨l,r⟩|⟨l,r⟩⟩
  · rw [tree, tree, c, l, r]
  rw [tree, tree, c, l, r, Multiset.cons_swap]

def a : ℤ[X] := hosts.bag v.central
def f : ℤ[X] := hosts.bag v.left
def g : ℤ[X] := hosts.bag v.right
def G : ℤ[X] := hosts.bag v.pool

theorem product : v.G = v.a * v.f * v.g := by simp [G,pool,a,f,g]

def legs : ℤ[X] := X * (v.f + v.g) + C 3

def K : ℤ[X] := C 3 * v.a + (1 + X * v.a) * (v.f + v.g)

/-- The joint factorization at Y = 3. -/
theorem joint_identity : X * v.K + C 3 = (1 + X * v.a) * (C 3 + X * (v.f + v.g)) := by
  unfold K
  ring

theorem legs_identity : X * v.K + C 3 = (1 + X * v.a) * v.legs := by
  rw [joint_identity,legs,add_comm (C 3)]

@[simp] theorem legs_const : v.legs.coeff 0 = 3 := by simp [legs]

theorem legs_data (h : v.Balanced) :
    v.legs.leadingCoeff = 2 ∧ v.legs.natDegree = total v.left + 1 := by
  have h₁ : v.f.Monic := hosts.bag_monic _
  have h₂ : v.g.Monic := hosts.bag_monic _
  have hd : v.f.degree = v.g.degree := by
    rw [degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree h₂.ne_zero, f,g,
      hosts.bag_degree, hosts.bag_degree, show total v.left = total v.right from h]
  have hn : v.f.leadingCoeff + v.g.leadingCoeff ≠ 0 := by
    rw [h₁.leadingCoeff,h₂.leadingCoeff]
    decide
  have hc : (v.f + v.g).leadingCoeff = 2 := by
    rw [leadingCoeff_add_of_degree_eq hd hn, h₁.leadingCoeff, h₂.leadingCoeff]
    decide
  have hz : v.f + v.g ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hc]; decide)
  have de : (X * (v.f + v.g)).natDegree = total v.left + 1 := by
    rw [natDegree_X_mul hz, natDegree_eq_of_degree_eq
      ((degree_add_eq_of_leadingCoeff_add_ne_zero hn).trans (max_eq_left hd.ge)), f,
      hosts.bag_degree]
  have lt : (C 3 : ℤ[X]).degree < (X * (v.f + v.g)).degree :=
    degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by rw [de]; omega))
  unfold legs
  rw [leadingCoeff_add_of_degree_lt' lt, leadingCoeff_mul, leadingCoeff_X, one_mul, hc,
    natDegree_add_C, de]
  exact ⟨rfl,rfl⟩

theorem legs_prime (h : v.Balanced) : Prime v.legs := by
  obtain ⟨lc,deg⟩ := v.legs_data h
  have prim : v.legs.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have coeff := (C_dvd_iff_dvd_coeff _ _).mp hr
    have h₁ : r ∣ 3 := by rw [← v.legs_const]; apply coeff
    have h₂ : r ∣ 2 := by rw [← lc]; apply coeff
    exact isUnit_iff_dvd_one.mpr (show r ∣ (3 : ℤ) - 2 from dvd_sub h₁ h₂)
  refine hosts.eisenstein prim (by rw [deg]; omega) (by rw [lc]; decide) ?_
    (by rw [v.legs_const]; decide)
  rw [lc, deg, legs, Polynomial.map_add, Polynomial.map_mul, map_X, Polynomial.map_add, map_C,
    f, g, (hosts.bag_shape _).2.2, (hosts.bag_shape _).2.2,
    ← show total v.left = total v.right from h]
  have he : hosts.reduce 3 = 0 := hosts.reduce_a
  rw [he, C_0, add_zero, pow_succ', show (2 : ℤ) = 1 + 1 by decide, map_add, map_one,
    map_add, C_1]
  ring

theorem legs_not_dvd (u : ℤ[X]) : ¬ v.legs ∣ 1 + X * u := by
  rintro ⟨k,e⟩
  have h := congrArg (fun p : ℤ[X] => p.eval 0) e
  simp [legs] at h
  exact Int.prime_three.not_dvd_one ⟨_,h⟩

theorem recover (h : v.Balanced) (h' : w.Balanced) (eq : v.K = w.K) :
    v.a = w.a ∧ v.f + v.g = w.f + w.g := by
  have e := v.legs_identity.symm.trans (by rw [eq, w.legs_identity])
  have hv := v.legs_prime h
  have hw := w.legs_prime h'
  have d := (hv.dvd_or_dvd (dvd_of_mul_left_eq _ e)).resolve_left (v.legs_not_dvd w.a)
  have ass := hv.associated_of_dvd hw d
  have he := eq_of_dvd_of_natDegree_le_of_leadingCoeff d
    (natDegree_le_of_dvd ass.symm.dvd hv.ne_zero)
    ((v.legs_data h).1.trans (w.legs_data h').1.symm)
  rw [he] at e
  refine ⟨mul_left_cancel₀ X_ne_zero (add_left_cancel (mul_right_cancel₀ hw.ne_zero e)),?_⟩
  exact mul_left_cancel₀ X_ne_zero (add_right_cancel he)

theorem sum_product {p q r s : ℤ[X]} (hs : p + q = r + s) (hp : p * q = r * s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have e : (p - r) * (p - s) = 0 := by
    calc
      _ = p * p - p * (r + s) + r * s := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp e with e | e
  · rw [sub_eq_zero.mp e] at hs
    exact .inl ⟨sub_eq_zero.mp e, add_left_cancel hs⟩
  rw [sub_eq_zero.mp e,add_comm s] at hs
  exact .inr ⟨sub_eq_zero.mp e, add_right_cancel hs⟩

theorem joint_unique (h : v.Balanced) (h' : w.Balanced) (pool : v.G = w.G)
    (k : v.K = w.K) : v.SameAllocation w := by
  obtain ⟨ha,hs⟩ := v.recover w h h' k
  rw [product, product, ha, mul_assoc, mul_assoc] at pool
  have hp := mul_left_cancel₀ (show w.a ≠ 0 from hosts.bag_ne_zero _) pool
  refine ⟨hosts.bag_injective ha, ?_⟩
  rcases sum_product hs hp with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨hosts.bag_injective l, hosts.bag_injective r⟩
  exact .inr ⟨hosts.bag_injective l, hosts.bag_injective r⟩

end Frame
end StanleyRed.Cards
