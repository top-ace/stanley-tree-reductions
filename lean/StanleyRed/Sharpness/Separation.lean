module
public import StanleyRed.Sharpness.Symbolic
public import StanleyRed.Cards.BoundarySets

/-! The switched frames are separated by a single univariate connected-set
polynomial and therefore also by the complete cut polynomial. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness.Switch
open Cards Cards.Frame Cards.Residual RTree Polynomial
open scoped Classical

def separating : ℤ[X] := 3 * X * (X+2) * (X^2+X+1)

theorem separating_ne : separating ≠ 0 := by
  intro h
  have ht := congrArg (Polynomial.eval 1) h
  norm_num [separating] at ht

theorem avoid_switch (u v : Forest) :
    hosts.avoid (plant u v).pool - hosts.avoid (plant v u).pool =
      liftQ (-3*X*(hosts.bag u - hosts.bag v)) := by
  rw [pool_plant,pool_plant,hosts_avoid_add,hosts_avoid_add,add_sub_add_right_eq_sub,
    hosts_avoid_cons,hosts_avoid_cons]
  simp only [map_mul,map_neg,map_ofNat,map_sub,liftQ_X]
  ring

theorem f_plant (u v : Forest) : (plant u v).f = (X+3)*hosts.bag u := by
  rw [f,plant,Params.bag_cons,o,hosts_branch,Params.bag_zero,mul_one,map_ofNat]

theorem g_plant (u v : Forest) : (plant u v).g = X*hosts.bag v + 3 := by
  rw [g,plant,Params.bag_cons,Params.bag_zero,mul_one,hosts_branch,map_ofNat]

theorem a_plant (u v : Forest) : (plant u v).a = 1 := Params.bag_zero hosts

theorem marked_switch (u v : Forest) :
    hosts.mark (plant u v).tree.U - hosts.mark (plant v u).tree.U =
      liftQ (separating * (hosts.bag u - hosts.bag v)) := by
  rw [mark_tree,mark_tree,add_sub_add_comm,avoid_switch,← map_sub,← map_add]
  apply congrArg liftQ
  rw [Frame.product,Frame.product,K,K,f_plant,g_plant,f_plant,g_plant,a_plant,a_plant,
    map_ofNat,separating]
  ring

theorem marked_ne {u v : Forest} (ne : u ≠ v) :
    hosts.mark (plant u v).tree.U ≠ hosts.mark (plant v u).tree.U := by
  intro he
  have h := marked_switch u v
  rw [he,sub_self,← map_zero liftQ] at h
  have hs := liftQ_inj h.symm
  exact mul_ne_zero separating_ne (sub_ne_zero.mpr (hosts.bag_injective.ne ne)) hs

theorem full_ne (h k : ℕ) : (first h k).tree.U ≠ (second h k).tree.U :=
  fun e => marked_ne (x_ne_y h k) (congrArg hosts.mark e)

end StanleyRed.Sharpness.Switch
