module
public import StanleyRed.Residual.Variable

/-! At a given cut budget the least possible retained order is the mass
left after removing the heaviest branches. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards.Residual
open Polynomial RTree
open scoped Classical

def Positive (p : Coef) := ∀ i, 0 ≤ p.coeff i

def Positive₂ (p : Bi) := ∀ i, Positive (p.coeff i)

variable {p q : Coef} {f g : Bi} {i j k l : ℕ}

theorem Positive.one : Positive 1 := by
  intro i
  rw [coeff_one]; split <;> simp

theorem Positive.zero : Positive 0 := by intro i; simp

theorem Positive.Y : Positive Y := by
  intro i
  rw [coeff_X]; split <;> simp

theorem Positive.add (hp : Positive p) (hq : Positive q) : Positive (p+q) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hp _) (hq _)

theorem Positive.mul (hp : Positive p) (hq : Positive q) : Positive (p*q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp _) (hq _)

theorem Positive.pow (hp : Positive p) (n : ℕ) : Positive (p^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem Positive₂.one : Positive₂ 1 := by
  intro i
  rw [coeff_one]; split
  · exact .one
  exact .zero

theorem Positive₂.X : Positive₂ Polynomial.X := by
  intro i
  rw [coeff_X]; split
  · exact .one
  exact .zero

theorem Positive₂.const (hp : Positive p) : Positive₂ (C p) := by
  intro i
  rw [coeff_C]; split
  · exact hp
  exact .zero

theorem Positive₂.add (hf : Positive₂ f) (hg : Positive₂ g) : Positive₂ (f+g) := by
  intro i
  rw [coeff_add]
  exact (hf _).add (hg _)

theorem Positive₂.mul (hf : Positive₂ f) (hg : Positive₂ g) : Positive₂ (f*g) := by
  intro i j
  rw [coeff_mul,finsetSum_coeff]
  exact Finset.sum_nonneg fun a _ => ((hf _).mul (hg _)) j

theorem bag_positive (s : Multiset RTree) : Positive₂ (bag s) := by
  have hm (t : Multiset RTree) (h : ∀ x ∈ t, Positive₂ (bag {x})) : Positive₂ (bag t) := by
    induction t using Multiset.induction_on with
    | empty => rw [bag_zero]; exact .one
    | cons x t ih =>
      rw [bag_cons]
      exact (h x (by simp)).mul (ih fun z hz => h z (by simp [hz]))
  apply hm
  intro x hx
  clear hx
  induction x using RTree.induction with
  | h s ih =>
    rw [bag_single,children_node]
    exact (.add (.mul .X (hm s ih)) (.const (.mul .Y (.pow (.add .one .Y) _))))

theorem pos_mul (hf : Positive₂ f) (hg : Positive₂ g)
    (ha : 0 < (f.coeff i).coeff j) (hb : 0 < (g.coeff k).coeff l) :
    0 < ((f*g).coeff (i+k)).coeff (j+l) := by
  rw [coeff_mul,finsetSum_coeff]
  refine Finset.sum_pos' (fun a _ => ((hf _).mul (hg _)) _) ⟨(i,k), ?_, ?_⟩
  · exact Finset.mem_antidiagonal.mpr rfl
  simp only [coeff_mul]
  refine Finset.sum_pos' (fun a _ => mul_nonneg (hf _ _) (hg _ _)) ⟨(j,l),?_,mul_pos ha hb⟩
  exact Finset.mem_antidiagonal.mpr rfl

theorem split_nonzero (he : ((f*g).coeff i).coeff j ≠ 0) :
    ∃ a b c d, a+c=i ∧ b+d=j ∧ (f.coeff a).coeff b ≠ 0 ∧ (g.coeff c).coeff d ≠ 0 := by
  rw [coeff_mul,finsetSum_coeff] at he
  obtain ⟨⟨a,c⟩,hac,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [coeff_mul] at h
  obtain ⟨⟨b,d⟩,hbd,h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,b,c,d,Finset.mem_antidiagonal.mp hac,Finset.mem_antidiagonal.mp hbd,
    left_ne_zero_of_mul h',right_ne_zero_of_mul h'⟩

theorem bag_top (s : Multiset RTree) : (bag s).coeff (total s) = 1 := by
  have h := bag_shape s
  rw [← h.2,h.1.coeff_natDegree]

theorem bag_without_cuts (s : Multiset RTree) :
    (bag s).map (evalRingHom (0:ℚ)) = X ^ total s := by
  have hm (t : Multiset RTree) (h : ∀ x ∈ t,
      (bag {x}).map (evalRingHom (0:ℚ)) = X^x.order) :
      (bag t).map (evalRingHom (0:ℚ)) = X^total t := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih =>
      rw [bag_cons,Polynomial.map_mul,h x (by simp),ih (fun a ha => h a (by simp [ha])),
        total_cons,pow_add]
  apply hm
  intro x hx
  clear hx
  induction x using RTree.induction with
  | h s ih =>
    rw [bag_single,children_node,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,
      hm s ih,order_node,pow_succ']
    simp [Y]

theorem no_cut {s : Multiset RTree} (h : ((bag s).coeff i).coeff 0 ≠ 0) : i = total s := by
  have he := congrArg (fun p : ℚ[X] => p.coeff i) (bag_without_cuts s)
  rw [coeff_map,coeff_X_pow] at he
  rw [coeff_zero_eq_eval_zero] at h
  change (evalRingHom (0:ℚ)) _ ≠ 0 at h
  by_contra hn
  exact h (he.trans (ite_eq_right hn))

def Trims (s : Multiset RTree) (k d : ℕ) :=
  ∃ a t, s = a + t ∧ a.card ≤ k ∧ total t ≤ d

theorem trim_exists (s : Multiset RTree) (k : ℕ) : ∃ d, Trims s k d :=
  ⟨total s,0,s,zero_add _ |>.symm, by simp,le_rfl⟩

/-- The least residual mass after taking away at most k entire branches. -/
def leftMass (s : Multiset RTree) (k : ℕ) := Nat.find (trim_exists s k)

theorem leftMass_le {s : Multiset RTree} {k d : ℕ} : leftMass s k ≤ d ↔ Trims s k d := by
  constructor
  · intro h
    obtain ⟨a,t,h₁,h₂,h₃⟩ := Nat.find_spec (trim_exists s k)
    exact ⟨a,t,h₁,h₂,h₃.trans h⟩
  exact Nat.find_min' (trim_exists s k)

theorem nonzero_trim {s : Multiset RTree} (h : ((bag s).coeff i).coeff j ≠ 0) :
    Trims s j i := by
  induction s using Multiset.induction_on generalizing i j with
  | empty => exact ⟨0,0,by simp,by simp,by simp⟩
  | cons x s ih =>
    rw [bag_cons] at h
    obtain ⟨a,b,c,d,h₁,h₂,ha,hc⟩ := split_nonzero h
    obtain ⟨u,v,he,hk,ht⟩ := ih hc
    by_cases hb : b=0
    · subst b
      have he' : a = x.order := by simpa [total] using no_cut ha
      refine ⟨u,x ::ₘ v,?_,by omega,?_⟩
      · rw [he,Multiset.add_cons]
      rw [total_cons]
      omega
    exact ⟨x ::ₘ u,v,by rw [he, Multiset.cons_add],by rw [Multiset.card_cons]; omega,
      by omega⟩

theorem cut_all (s : Multiset RTree) : 0 < ((bag s).coeff 0).coeff s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : 0 < ((bag {x}).coeff 0).coeff 1 := by
      rw [bag_single,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero,
        show Y = X from rfl, coeff_X_mul, coeff_zero_eq_eval_zero, eval_pow,
        eval_add, eval_one, eval_X, add_zero, one_pow]
      exact zero_lt_one
    rw [bag_cons,Multiset.card_cons,Nat.add_comm]
    have hp := pos_mul (bag_positive {x}) (bag_positive s) hx ih
    rw [Nat.add_zero] at hp
    exact hp

theorem witness {s : Multiset RTree} {d : ℕ} :
    Trims s k d ↔ ∃ i ≤ d, ∃ j ≤ k, ((bag s).coeff i).coeff j ≠ 0 := by
  constructor
  · rintro ⟨a,t,rfl,ha,ht⟩
    refine ⟨_,ht,_,ha,?_⟩
    have hp : 0 < ((bag t).coeff (total t)).coeff 0 := by simp [bag_top]
    have h := pos_mul (bag_positive a) (bag_positive t) (cut_all a) hp
    rw [Nat.zero_add,Nat.add_zero,← bag_add] at h
    exact ne_of_gt h
  rintro ⟨i,hi,j,hj,he⟩
  obtain ⟨a,t,h,h₁,h₂⟩ := nonzero_trim he
  exact ⟨a,t,h,h₁.trans hj,h₂.trans hi⟩

theorem trim_low {s : Multiset RTree} {d : ℕ} :
    leftMass s k ≤ d ↔
    ∃ j ≤ k, ((∑ i ∈ Finset.range (d+1), (bag s).coeff i) : Coef).coeff j ≠ 0 := by
  rw [leftMass_le,witness]
  constructor
  · rintro ⟨i,hi,j,hj,he⟩
    refine ⟨j,hj,?_⟩
    rw [finsetSum_coeff]
    have h := Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.range (d+1))
      (f:=fun l => ((bag s).coeff l).coeff j) (fun l _ => bag_positive s l j)
    exact fun hz => he (h.mp hz i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  rintro ⟨j,hj,h⟩
  rw [finsetSum_coeff] at h
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,Nat.lt_succ_iff.mp (Finset.mem_range.mp hi),j,hj,he⟩

end StanleyRed.Cards.Residual
