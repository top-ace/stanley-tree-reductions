module
public import StanleyRed.Cards.Connected

@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

namespace Subsets
open SimpleGraph Finset Cuts
variable {V : Type} [Fintype V]
variable {G : SimpleGraph V} {D : Finset (Sym2 V)}

/-- The open polynomial of a cut is indexed by the actual component of r. -/
theorem open_mon (h : G.IsTree) (hd : D ⊆ G.edgeFinset) (r : V) (i : ℕ) :
    cards.ev ((wt (mon (others (G.deleteEdges ↑D) r))).coeff (revAt (Fintype.card V) i)) =
      if i = (block (G.deleteEdges ↑D) r).card then (2 : ℚ)^D.card else 0 := by
  let H := G.deleteEdges ↑D
  let n := ∑ c ∈ others H r, c.card
  have he : (block H r).card + n = Fintype.card V :=
    (add_sum_erase _ _ (block_mem H r)).trans (size_blocks H)
  have hrev : revAt (Fintype.card V) n = (block H r).card := by
    rw [revAt_le (by omega)]
    omega
  have ho : (others H r).card = D.card := by
    rw [others,card_erase_of_mem (block_mem H r),cut_count h hd]
    omega
  rw [← coeff_reflect,mon_pure,reflect_C_mul_X_pow]
  change cards.ev ((C (mon (others H r)) * X ^ revAt (Fintype.card V) n).coeff i) = _
  rw [hrev,coeff_C_mul_X_pow]
  split
  · rw [mon_value,ho]
  rw [map_zero]

theorem root_indicator (H : SimpleGraph V) (r : V) (c : Finset V) :
    block H r = c ↔ r ∈ c ∧ c ∈ blocks H := by
  constructor
  · rintro rfl
    exact ⟨mem_block.mpr .rfl,block_mem H r⟩
  rintro ⟨hr,hc⟩
  obtain ⟨v,rfl⟩ := mem_blocks.mp hc
  exact (eq_block.mpr (mem_block.mp hr)).symm

theorem root_row (h : G.IsTree) (r : V) (i : ℕ) :
    ((reflect (Fintype.card V) (wt (cutP G r))).map cards.ev).coeff i =
      ∑ c ∈ univ.filter (fun c : Finset V => r ∈ c ∧ (G.induce (↑c : Set V)).Connected),
        if i = c.card then 2 ^ (frontier G c).card * 3 ^ (outside G c).card else 0 := by
  rw [coeff_map,coeff_reflect,cutP,map_sum,finsetSum_coeff,map_sum]
  calc
    _ = ∑ D ∈ G.edgeFinset.powerset, ∑ c : Finset V,
        if block (G.deleteEdges ↑D) r = c then
          if i = c.card then (2 : ℚ)^D.card else 0 else 0 := by
      refine sum_congr rfl fun D hd => ?_
      rw [open_mon h (mem_powerset.mp hd)]
      simp
    _ = _ := by
      rw [sum_comm,sum_filter]
      refine sum_congr rfl fun c _ => ?_
      by_cases hr : r ∈ c
      · by_cases hi : i = c.card
        · simp only [root_indicator,hr,true_and,ite_eq_left hi]
          exact cut_column h c
        simp [hi]
      simp [root_indicator,hr]

def connectedF (G : SimpleGraph V) (r : V) : ℚ[X] :=
  ∑ c ∈ univ.filter (fun c : Finset V => r ∈ c ∧ (G.induce (↑c : Set V)).Connected),
    C ((2/3 : ℚ) ^ (frontier G c).card) * X ^ c.card

theorem F_normal (x : RTree) :
    Third.F x.children = Third.normal x.order (x.L.map cards.ev) := by
  rw [Params.ev_L,Third.F,Third.Q]
  have e := order_node x.children
  rw [node_children,Nat.add_comm] at e
  rw [e, Third.normal_mul,Third.normal_X]

theorem connectedF_eq (h : G.IsTree) (r : V) : Third.F (rooted h r).children = connectedF G r := by
  rw [F_normal,L,rooted_size,← (rooted_spec h r).agrees.2.2.1]
  ext i
  rw [Third.normal_coeff,root_row h,connectedF,finsetSum_coeff,mul_sum,mul_sum]
  refine sum_congr rfl (fun c hc => ?_)
  rw [coeff_C_mul_X_pow]
  split
  · rename_i hi
    subst i
    exact scalar _ _ _ _ (card_formula h (mem_filter.mp hc).2.2)
  simp

/-- Equation (1) on the actual induced tree after deleting v. The vertex r is
its former neighbour in G. -/
theorem leaf_identity (h : G.IsTree) {v r : V} (e : G.Adj v r)
    (leaf : ∀ w, G.Adj v w → w = r) :
    (X - C (1 / 3)) * connectedF (G.induce ({v} : Set V)ᶜ) ⟨r,e.ne'⟩ =
      connectedA G - connectedA (G.induce ({v} : Set V)ᶜ) - C (2 / 3) * X := by
  let s := ({v} : Set V)ᶜ
  have hk : (G.induce s).IsTree :=
    ⟨h.connected.induce_compl_singleton_of_degree_eq_one
      (degree_eq_one_iff_existsUnique_adj.mpr ⟨r,e,leaf⟩),h.isAcyclic.induce _⟩
  let r' : s := ⟨r,e.ne'⟩
  let x := rooted hk r'
  have hx : Represents (G.induce s) r' x := rooted_spec hk r'
  have hs : v ∈ sᶜ := by simp [s]
  have h1 : Represents (G.induce sᶜ) ⟨v,hs⟩ (node 0) :=
    isolated (fun a => by apply Subtype.ext; simpa [s] using a.property)
  obtain ⟨M,hm,f,hf⟩ := hx
  obtain ⟨N,hn,g,hg⟩ := h1
  have cross : ∀ a ∈ s, ∀ b ∈ sᶜ, G.Adj a b ↔ a = r ∧ b = v := by
    intro a _ b hb
    have he : b = v := by simpa [s] using hb
    subst b
    exact ⟨fun ha => ⟨leaf a ha.symm,rfl⟩,fun hh => hh.1.symm ▸ e.symm⟩
  obtain ⟨i,hi⟩ := glue f g (congrArg Subtype.val hf) (congrArg Subtype.val hg) cross
  have rep : Represents G r (node (node 0 ::ₘ x.children)) :=
    ⟨_,.attach (by rw [node_children]; exact hm) hn,i,hi⟩
  rw [← connectedF_eq hk,← graphA_eq h,← graphA_eq hk,graphA_rooted h r,
    graphA_rooted hk r',rooted_eq h rep]
  simpa only [node_children] using Third.attach_leaf x.children

variable {W V' : Type} [Fintype W] [Fintype V']
variable {H : SimpleGraph W} {G' : SimpleGraph V'}

/-- Equation (2) with the two genuine graphs and their residual rooted tree. -/
theorem exchange_identity (h : G.IsTree) (k : H.IsTree) (l : G'.IsTree)
    {r : V} {s : W} {r' : V'} {b d : Multiset RTree}
    (hb : (rooted h r).children = (rooted l r').children + b)
    (hd : (rooted k s).children = (rooted l r').children + d) :
    (Third.Q b - Third.Q d) * connectedF G' r' =
      connectedA G - connectedA H - Third.B b + Third.B d := by
  rw [← connectedF_eq l, ← graphA_eq h, ← graphA_eq k, graphA_rooted h r,
    graphA_rooted k s, ← node_children (rooted h r), ← node_children (rooted k s), hb, hd]
  exact Third.exchange _ _ _

end Subsets
end StanleyRed.Cards
