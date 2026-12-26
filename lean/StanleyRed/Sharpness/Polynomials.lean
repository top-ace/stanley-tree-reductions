module
public import StanleyRed.Sharpness.Family

@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness
open Cards Cards.Frame RTree Polynomial
open scoped Classical


/-- The host polynomial of a single leaf. -/
def L : ℤ[X] := X+3

def Rbag (h : ℕ) : ℤ[X] := hosts.bag (e ::ₘ leaves h)
def Sbag (h : ℕ) : ℤ[X] := hosts.bag (d ::ₘ leaves (h+1))

theorem branch_o : hosts.branch o = L := by
  rw [o,hosts_branch,Params.bag_zero,mul_one,L,map_ofNat]

theorem bag_leaves (n : ℕ) : hosts.bag (leaves n) = L^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [leaves_succ,Params.bag_cons,ih,branch_o,pow_succ']

theorem branch_d : hosts.branch d = X * L^2 + 3 := by
  rw [d,hosts_branch,bag_leaves,map_ofNat]

theorem branch_e : hosts.branch e = X * L^3 + 3 := by
  rw [e,hosts_branch,bag_leaves,map_ofNat]

theorem middle_difference (h : ℕ) :
    Sbag h - Rbag h = 3 * (L-1) * L^h := by
  rw [Rbag,Sbag,Params.bag_cons,Params.bag_cons,branch_d,branch_e,
    bag_leaves,bag_leaves,pow_succ]
  ring

theorem f_v (h : ℕ) : (v h).f = L * Sbag h := by
  change hosts.bag (d ::ₘ leaves (h+2)) = _
  rw [Sbag,Params.bag_cons,Params.bag_cons,bag_leaves,bag_leaves,pow_succ L (h+1)]
  ring

theorem f_w (h : ℕ) : (w h).f = L * Rbag h := by
  change hosts.bag (e ::ₘ leaves (h+1)) = _
  rw [Rbag,Params.bag_cons,Params.bag_cons,bag_leaves,bag_leaves,pow_succ L h]
  ring

theorem g_v (h : ℕ) : (v h).g = X * Rbag h + 3 := by
  change hosts.bag (r h ::ₘ 0) = _
  rw [Params.bag_cons,Params.bag_zero,mul_one,r,hosts_branch,map_ofNat,Rbag]

theorem g_w (h : ℕ) : (w h).g = X * Sbag h + 3 := by
  change hosts.bag (s h ::ₘ 0) = _
  rw [Params.bag_cons,Params.bag_zero,mul_one,s,hosts_branch,map_ofNat,Sbag]

theorem a_v (h : ℕ) : (v h).a = 1 := Params.bag_zero hosts
theorem a_w (h : ℕ) : (w h).a = 1 := Params.bag_zero hosts

theorem G_difference (h : ℕ) : (v h).G - (w h).G = 9 * (L-1) * L^(h+1) := by
  rw [Frame.product,Frame.product,f_v,f_w,g_v,g_w,a_v,a_w]
  calc
    _ = 3 * L * (Sbag h - Rbag h) := by ring
    _ = _ := by rw [middle_difference,pow_succ]; ring

theorem K_difference (h : ℕ) :
    (v h).K - (w h).K = 9 * (1+X) * (L-1) * L^h := by
  rw [K,K,f_v,f_w,g_v,g_w,a_v,a_w]
  calc
    _ = 3 * (1+X) * (Sbag h - Rbag h) := by rw [L]; ring
    _ = _ := by rw [middle_difference]; ring

theorem degree_L : L.natDegree = 1 := by
  rw [show L = X + C (3:ℤ) by rw [L,map_ofNat],natDegree_X_add_C]

theorem degree_pred : (L-1).natDegree = 1 := by
  rw [show L-1 = X + C (2:ℤ) by rw [L,map_ofNat]; ring,natDegree_X_add_C]

theorem degree_gap (h : ℕ) :
    (X^3 * (v h).G - X^3 * (w h).G).natDegree = h+5 := by
  have hl : L ≠ 0 := by intro hz; have := degree_L; simp [hz] at this
  have hp : L-1 ≠ 0 := by intro hz; have := degree_pred; simp [hz] at this
  have h9 : (9 : ℤ[X]) ≠ 0 := by norm_num
  rw [← mul_sub,G_difference,
    natDegree_mul (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero (mul_ne_zero h9 hp) (pow_ne_zero _ hl)),
    natDegree_mul (mul_ne_zero h9 hp) (pow_ne_zero _ hl),natDegree_mul h9 hp,
    natDegree_X_pow,natDegree_pow,degree_L,degree_pred]
  norm_num
  omega

end StanleyRed.Sharpness
