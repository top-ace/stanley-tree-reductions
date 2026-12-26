module
public import StanleyRed.Cards.Rooted

/-! One signed change of a univariate polynomial determines the attachment
site. The two original trees need not be assumed to have equal cut sums. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards
open Polynomial RTree SimpleGraph Cuts
open scoped Classical

namespace Third

theorem change_iff {s t b d : Multiset RTree} (ne : b ≠ d) :
    card (node (s+b)) - card (node (s+d)) =
      card (node (t+b)) - card (node (t+d)) ↔ s = t := by
  constructor
  · intro e
    apply F_inj
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Q_inj.ne ne))
    rw [exchange,exchange,e]
  rintro rfl
  rfl

theorem leaf_change_iff {s t : Multiset RTree} :
    card (node (node 0 ::ₘ s)) - card (node s) =
      card (node (node 0 ::ₘ t)) - card (node t) ↔ s = t := by
  simpa only [Multiset.add_zero, add_comm _ ({node 0} : Multiset RTree),
    Multiset.singleton_add] using
    (change_iff (s:=s) (t:=t) (b:={node 0}) (d:=0) (by simp))

end Third

namespace Subsets
variable {V W V' W' : Type} [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable {G' : SimpleGraph V'} {H' : SimpleGraph W'}

theorem exchange_change_iff (h : G.IsTree) (k : H.IsTree) (h' : G'.IsTree) (k' : H'.IsTree)
    {r : V} {s : W} {r' : V'} {s' : W'} {b d : Multiset RTree} (ne : b ≠ d)
    (p : Replaced h h' r r' b d) (q : Replaced k k' s s' b d) :
    connectedA G - connectedA G' = connectedA H - connectedA H' ↔
      ∃ e : G ≃g H, e r = s := by
  obtain ⟨i,hi,hi'⟩ := p
  obtain ⟨j,hj,hj'⟩ := q
  have l : rooted h r = node (i+b) := by rw [← hi,node_children]
  have t : rooted k s = node (j+b) := by rw [← hj,node_children]
  rw [← graphA_eq h, ← graphA_eq k, ← graphA_eq h', ← graphA_eq k',
    graphA_rooted h r, graphA_rooted k s, graphA_rooted h' r', graphA_rooted k' s',
    ← node_children (rooted h' r'), ← node_children (rooted k' s'), hi',hj',
    ← rooted_iso_iff h k,l,t,Third.change_iff ne]
  constructor
  · rintro rfl
    rfl
  intro he
  exact add_right_cancel (show i + b = j + b by simpa using congrArg children he)

/-- The difference is an invariant of a leaf-pointed graph. -/
def leafChange (G : SimpleGraph V) (v : V) : ℚ[X] :=
  connectedA G - connectedA (G.induce ({v} : Set V)ᶜ)

theorem leaf_change_iff (h : G.IsTree) (k : H.IsTree)
    {v : V} {w : W} (hv : ∃! r, G.Adj v r) (hw : ∃! s, H.Adj w s) :
    leafChange G v = leafChange H w ↔ ∃ e : G ≃g H, e v = w := by
  obtain ⟨i,hi,ci,ui⟩ := leaf_descriptor h hv
  obtain ⟨j,hj,cj,uj⟩ := leaf_descriptor k hw
  have li := Third.card_of_U ((rooted_U h v).trans ui)
  have lj := Third.card_of_U ((rooted_U k w).trans uj)
  rw [leafChange,leafChange,← graphA_eq h,← graphA_eq k,← after_leaf h hv,
    ← after_leaf k hw,ci,cj,graphA_rooted h v,graphA_rooted k w,li,lj,
    Third.leaf_change_iff,← rooted_iso_iff h k,hi,hj]
  constructor
  · rintro rfl
    rfl
  intro he
  have e : node i = node j := by simpa using congrArg children he
  simpa using congrArg children e

theorem one_change_iff (h : G.IsTree) (k : H.IsTree) (n : 1 < Fintype.card V) :
    Nonempty (G ≃g H) ↔ ∃ (v : V) (w : W), (∃! r, G.Adj v r) ∧
      (∃! s, H.Adj w s) ∧ leafChange G v = leafChange H w := by
  constructor
  · rintro ⟨e⟩
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
    obtain ⟨v,d⟩ := h.exists_vert_degree_one_of_nontrivial
    have hv := degree_eq_one_iff_existsUnique_adj.mp d
    have hw : ∃! s, H.Adj (e v) s := by
      obtain ⟨r,hr,hu⟩ := hv
      refine ⟨e r,e.map_adj_iff.mpr hr,?_⟩
      intro b hb
      obtain ⟨a,rfl⟩ := e.toEquiv.surjective b
      exact congrArg e (hu a (e.map_adj_iff.mp hb))
    exact ⟨v,e v,hv,hw,(leaf_change_iff h k hv hw).mpr ⟨e,rfl⟩⟩
  rintro ⟨v,w,hv,hw,c⟩
  obtain ⟨e,_⟩ := (leaf_change_iff h k hv hw).mp c
  exact ⟨e⟩

end Subsets
end StanleyRed.Cards
