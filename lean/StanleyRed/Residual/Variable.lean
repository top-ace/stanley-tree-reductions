module
public import StanleyRed.Cards.Endpoint
public import StanleyRed.Cards.Normalize

/-! Retain the cut count as a free second variable. In the outer
variable X we count the vertices remaining attached to the host. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards.Residual
open Polynomial RTree
open scoped Classical

abbrev Coef := Polynomial ℚ
abbrev Bi := Polynomial Coef
abbrev Y : Coef := X

def base : R →+* Coef := (MvPolynomial.aeval (fun _ : ℕ => Y)).toRingHom

@[simp] theorem base_p (i : ℕ) : base (p i) = Y := MvPolynomial.aeval_X _ _

def bag (s : Multiset RTree) : Bi := (s.map D).prod.map base

@[simp] theorem bag_zero : bag 0 = 1 := by simp [bag]
@[simp] theorem bag_add (s t : Multiset RTree) : bag (s+t) = bag s * bag t := by
  rw [bag,Multiset.map_add,Multiset.prod_add,Polynomial.map_mul]
  rfl

theorem base_close (f : R[X]) : base (closeP f) = Y * (f.map base).eval 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg,Polynomial.map_add,eval_add,mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,closeP_C_mul_X_pow,map_mul,base_p,Polynomial.map_mul,
      map_C,Polynomial.map_pow,map_X,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,mul_comm]

theorem base_L (A : RTree) : A.L.map base = X * bag A.children := by
  rw [L_eq,Polynomial.map_mul,map_X,bag]

theorem base_D (A : RTree) :
    A.D.map base = X * bag A.children + C (Y * (bag A.children).eval 1) := by
  rw [D_eq,Polynomial.map_add,map_C,← closeP_L,base_close,base_L,eval_mul,eval_X,one_mul]

theorem eval_bag (s : Multiset RTree) : (bag s).eval 1 = (1+Y) ^ total s := by
  have fold_eval (t : Multiset RTree)
      (h : ∀ A ∈ t, (A.D.map base).eval 1 = (1+Y)^A.order) :
      (bag t).eval 1 = (1+Y)^total t := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [← Multiset.singleton_add,bag_add,eval_mul,
        show bag {a} = a.D.map base by simp [bag],h a (by simp),
        ih (fun x hx => h x (by simp [hx])),Multiset.singleton_add,total_cons,pow_add]
  apply fold_eval
  intro A hA
  clear hA
  induction A using RTree.induction with
  | h s ih =>
    rw [base_D,children_node,eval_add,eval_C,eval_mul,eval_X,fold_eval s ih,
      order_node,pow_succ',add_mul]

theorem base_U (A : RTree) : base A.U = Y * (1+Y) ^ total A.children := by
  rw [← closeP_L,base_close,base_L,eval_mul,eval_X,one_mul,eval_bag]

theorem bag_single (A : RTree) :
    bag {A} = X * bag A.children + C (Y * (1+Y) ^ total A.children) := by
  rw [show bag {A} = A.D.map base by simp [bag],base_D,eval_bag]

theorem bag_cons (A : RTree) (s : Multiset RTree) :
    bag (A ::ₘ s) = bag {A} * bag s := by rw [← Multiset.singleton_add,bag_add]

theorem bag_shape (s : Multiset RTree) : (bag s).Monic ∧ (bag s).natDegree = total s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons A s ih =>
    have e : bag {A} = A.D.map base := by simp [bag]
    have ha := A.D_monic.map base
    rw [bag_cons,e]
    exact ⟨ha.mul ih.1,by
      rw [ha.natDegree_mul ih.1,A.D_monic.natDegree_map,D_degree,ih.2,total_cons]⟩

theorem specialize (s : Multiset RTree) :
    (bag s).map (evalRingHom (2:ℚ)) = liftQ (cards.bag s) := by
  have he : (evalRingHom (2:ℚ)).comp base = cards.ev := by
    ext i
    · simp [base,cards,Params.ev]
    change (base (p i)).eval 2 = cards.ev (p i)
    rw [base_p,Third.cards_eval,eval_X]
  rw [bag,Polynomial.map_map,he,cards.ev_prod]

theorem injective : Function.Injective bag := by
  intro s t h
  exact cards.bag_injective (liftQ_inj (by rw [← specialize,← specialize,h]))

end StanleyRed.Cards.Residual
