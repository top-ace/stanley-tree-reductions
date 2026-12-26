module
public import StanleyRed.Sharpness.Marked

@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness
open Cards Cards.Frame RTree Polynomial
open scoped Classical

/-- Exactly the data retained by the high-row and endpoint argument. -/
def SameRows (m : ℕ) (u z : R) : Prop :=
  (∀ j, m < j → shift m (MvPolynomial.pderiv j u) = shift m (MvPolynomial.pderiv j z)) ∧
  shift m u = shift m z

theorem rows_witness (h : ℕ) : SameRows (h+6) (v h).tree.U (w h).tree.U :=
  ⟨high_equal h,endpoint_equal h⟩

variable {m : ℕ} {a b : Frame}

/-- The two pieces of observed data determine all coefficients in the
closed tail, including the boundary degree m. -/
theorem closed_tail (ha : a.Twin m) (hb : b.Twin m)
    (he : SameRows m a.tree.U b.tree.U) {j : ℕ} (hj : m ≤ j) :
    (X^3 * a.G).coeff j = (X^3 * b.G).coeff j := by
  rcases eq_or_lt_of_le hj with rfl|hj
  · have h := he.2
    rw [ha.endpoint,hb.endpoint] at h
    exact Int.cast_injective (mul_left_cancel₀ (by norm_num : (3:ℚ) ≠ 0) (sub_right_injective h))
  have h := he.1 j hj
  rw [ha.high hj,hb.high hj,← coeff_map,← coeff_map,ha.shift_L,hb.shift_L] at h
  have hc (f : ℤ[X]) : (liftQ f).coeff j = (f.coeff j : ℚ) := Polynomial.coeff_map _ _
  rw [hc,hc] at h
  exact Int.cast_injective h

theorem reduced_gap (ha : a.Twin m) (hb : b.Twin m)
    (he : SameRows m a.tree.U b.tree.U) (hne : a.pool ≠ b.pool)
    {z : Multiset RTree} (za : z ≤ a.pool) (zb : z ≤ b.pool) :
    total z + 4 < m := by
  by_contra! h
  exact hne (pool_of_rows (fun _ hj => closed_tail ha hb he hj) za zb (by omega))

/-- Uniform recovery of the true rooted pool using *only* the retained
rows, with a specified lower bound on the common mass. -/
def Recover (m t : ℕ) : Prop :=
  ∀ (a b : Frame), a.Twin m → b.Twin m → t ≤ total (a.pool ∩ b.pool) →
    SameRows m a.tree.U b.tree.U → a.pool = b.pool

theorem recovery_four (m : ℕ) : Recover m (m-4) := by
  intro a b ha hb hmass he
  by_contra hne
  have h := reduced_gap ha hb he hne Multiset.inter_le_left Multiset.inter_le_right
  omega

/-- This threshold is exact for these statistics. The full U is strictly
stronger on every witness below. -/
theorem threshold (m t : ℕ) (hm : 6 ≤ m) : Recover m t ↔ m-4 ≤ t := by
  constructor
  · intro hr
    by_contra! ht
    obtain ⟨h,hm'⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm] at hm'
    subst m
    exact pool_ne h (hr _ _ (twin_v h) (twin_w h) (by rw [overlap_mass]; omega) (rows_witness h))
  intro ht a b ha hb hmass he
  exact recovery_four m _ _ ha hb (ht.trans hmass) he

end StanleyRed.Sharpness
