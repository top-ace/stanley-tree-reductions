module
public import StanleyRed.Residual.Recovery

/-! The common mass obstruction refined by branch counts and residual orders. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree SimpleGraph Cuts
open scoped Classical
namespace Residual

variable {s t u : Multiset RTree} {v w : Frame} {k m : ℕ}

theorem leftMass_zero (s : Multiset RTree) : leftMass s s.card = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact leftMass_le.mpr ⟨s,0,by simp,le_rfl,by simp⟩

theorem leftMass_ge (s : Multiset RTree) (k : ℕ) : s.card - k ≤ leftMass s k := by
  have he : Trims s k (leftMass s k) := leftMass_le.mp le_rfl
  obtain ⟨a,z,h,h₁,h₂⟩ := he
  have hh : z.card ≤ total z := by
    clear h h₂
    induction z using Multiset.induction_on with
    | empty => simp
    | cons x t ih =>
      have := x.order_pos
      rw [Multiset.card_cons,total_cons]
      omega
  have h₃ := congrArg Multiset.card h
  rw [Multiset.card_add] at h₃
  omega

theorem cardinal_bound (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U)
    (hs : v.pool = s+t) (hu : w.pool = s+u) (h : t.card < u.card) :
    total s + 3 + leftMass u t.card < m := by
  have h₁ := leftMass_zero t
  have h₂ := leftMass_ge u t.card
  have hd := residual_bound hv hw e hs hu (k:=t.card) (by omega)
  omega

def bonus (i j : ℕ) : ℕ := if i = j then 2 else (i-j)+(j-i)

theorem bonus_pos (i j : ℕ) : 0 < bonus i j := by
  unfold bonus
  split <;> omega

theorem cardinal_rigidity (hv : v.Twin m) (hw : w.Twin m) (e : Same m v.tree.U w.tree.U)
    (sv : s ≤ v.pool) (sw : s ≤ w.pool)
    (h : m ≤ total s + 3 + bonus v.pool.card w.pool.card) : v.pool = w.pool := by
  obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp sv
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp sw
  by_cases he : v.pool.card = w.pool.card
  · rw [bonus,ite_eq_left he] at h
    exact pool_of_equal_count hv hw e he sv sw (by omega)
  rw [bonus,ite_eq_right he,ht,hu,Multiset.card_add,Multiset.card_add] at h
  rw [ht,hu,Multiset.card_add,Multiset.card_add] at he
  rcases lt_or_gt_of_ne (by omega : t.card ≠ u.card) with lt|gt
  · have hb := cardinal_bound hv hw e ht hu lt
    have hg := leftMass_ge u t.card
    omega
  have hb := cardinal_bound hw hv e.symm hu ht gt
  have hg := leftMass_ge t u.card
  omega

end Residual

open Residual
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {r : V} {s : W} {v w : Frame} {m : ℕ}

theorem two_largest_count (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    (hv : v.Twin m) (hw' : w.Twin m) (u : cutU G = cutU H)
    (mass : m ≤ total (v.pool ∩ w.pool) + 3 + bonus v.pool.card w.pool.card) :
    v.pool = w.pool ∧ v.SameAllocation w ∧ ∃ e : G ≃g H, e r = s := by
  have he : Same m v.tree.U w.tree.U := Same.of_eq (by rw [← gv,← hw,rooted_U,rooted_U,u])
  have eq := cardinal_rigidity hv hw' he Multiset.inter_le_left Multiset.inter_le_right mass
  exact ⟨eq,three_hosts hG hH gv hw hv.balanced hw'.balanced u eq⟩

theorem two_largest_equal_count (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    (hv : v.Twin m) (hw' : w.Twin m) (u : cutU G = cutU H)
    (he : v.pool.card = w.pool.card) (mass : m-5 ≤ total (v.pool ∩ w.pool)) :
    v.pool = w.pool ∧ v.SameAllocation w ∧ ∃ e : G ≃g H, e r = s :=
  two_largest_count hG hH gv hw hv hw' u (by rw [bonus,ite_eq_left he];omega)

theorem two_largest_residues (hG : G.IsTree) (hH : H.IsTree)
    (gv : rooted hG r = v.tree) (hw : rooted hH s = w.tree)
    (hv : v.Twin m) (hw' : w.Twin m) (u : cutU G = cutU H)
    {p t t' : Multiset RTree} (hp : v.pool = p+t) (hp' : w.pool = p+t') (k : ℕ)
    (hne : leftMass t k ≠ leftMass t' k) :
    total p + 3 + max (leftMass t k) (leftMass t' k) < m :=
  residual_bound hv hw' (Same.of_eq (by rw [← gv,← hw,rooted_U,rooted_U,u])) hp hp' hne

end StanleyRed.Cards
