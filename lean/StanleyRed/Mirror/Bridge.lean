module
public import StanleyRed.Mirror.Rigidity

@[expose] public section
noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

namespace Graph
open SimpleGraph Cuts
variable {U V W U' V' : Type} {F : SimpleGraph U} {H : SimpleGraph V} {J : SimpleGraph W}
  {F' : SimpleGraph U'} {H' : SimpleGraph V'} {u t : U} {v s : V} {w : W}
  {u' : U'} {v' : V'} {A D B : RTree}

/-- Disjoint union together with one specified bridge. -/
def bridge (F : SimpleGraph U) (H : SimpleGraph V) (u : U) (v : V) :
    SimpleGraph (U ⊕ V) := (F ⊕g H) ⊔ SimpleGraph.edge (.inl u) (.inr v)

@[simp] theorem bridge_ll (x y : U) : (bridge F H u v).Adj (.inl x) (.inl y) ↔ F.Adj x y := by
  simp [bridge,edge_adj]

@[simp] theorem bridge_rr (x y : V) : (bridge F H u v).Adj (.inr x) (.inr y) ↔ H.Adj x y := by
  simp [bridge,edge_adj]

@[simp] theorem bridge_lr (x : U) (y : V) :
    (bridge F H u v).Adj (.inl x) (.inr y) ↔ x = u ∧ y = v := by
  simp [bridge,edge_adj]

@[simp] theorem bridge_rl (x : V) (y : U) :
    (bridge F H u v).Adj (.inr x) (.inl y) ↔ x = v ∧ y = u := by
  simp [bridge,edge_adj]

theorem whole_graft (G L : Model) :
    whole (graft G L) = bridge (whole G) (whole L) G.root L.root := by
  ext (x|x) (y|y)
  · exact (left_adj _ _).trans (bridge_ll _ _).symm
  · exact (bridge_adj _ _).trans (bridge_lr _ _).symm
  · rw [adj_comm,adj_comm (bridge _ _ _ _)]
    exact (bridge_adj _ _).trans (bridge_lr _ _).symm
  exact (right_adj _ _).trans (bridge_rr _ _).symm

def bridgeIso (e : F ≃g F') (d : H ≃g H') (he : e u = u') (hd : d v = v') :
    bridge F H u v ≃g bridge F' H' u' v' where
  toEquiv := Equiv.sumCongr e.toEquiv d.toEquiv
  map_rel_iff' := by
    subst u' v'
    rintro (x|x) (y|y) <;> simp [e.map_adj_iff,d.map_adj_iff]

def rotate (U V W : Type) : ((U ⊕ V) ⊕ W) ≃ ((U ⊕ W) ⊕ V) where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  left_inv := by rintro ((x|x)|x) <;> rfl
  right_inv := by rintro ((x|x)|x) <;> rfl

def bridgeSwap (F : SimpleGraph U) (H : SimpleGraph V) (J : SimpleGraph W)
    (u t : U) (v : V) (w : W) :
    bridge (bridge F H u v) J (.inl t) w ≃g bridge (bridge F J t w) H (.inl u) v where
  toEquiv := rotate U V W
  map_rel_iff' := by
    rintro ((x|x)|x) ((y|y)|y) <;> simp [rotate]

def bridgeAssoc (F : SimpleGraph U) (H : SimpleGraph V) (J : SimpleGraph W)
    (u : U) (v s : V) (w : W) :
    bridge (bridge F H u v) J (.inr s) w ≃g bridge F (bridge H J s w) u (.inl v) where
  toEquiv := Equiv.sumAssoc U V W
  map_rel_iff' := by
    rintro ((x|x)|x) ((y|y)|y) <;> simp

theorem carry (h : Represents F u A) (e : F ≃g H) (he : e u = v) : Represents H v A := by
  obtain ⟨G,hg,d,rfl⟩ := h
  exact ⟨G,hg,RelIso.trans d e,he⟩

theorem rep_bridge (ha : Represents F u A) (hd : Represents H v D) :
    Represents (bridge F H u v) (.inl u) (join A D) := by
  obtain ⟨G,hg,e,rfl⟩ := ha
  obtain ⟨L,hl,d,rfl⟩ := hd
  have hr : Realizes G (node A.children) := by rwa [node_children]
  have hh : Represents (whole (graft G L)) (Sum.inl G.root) (join A D) :=
    ⟨graft G L,.attach hr hl,Iso.refl,rfl⟩
  rw [whole_graft] at hh
  exact carry hh (bridgeIso e d rfl rfl) rfl

/-- Decomposing a two-ported kernel from its left port. Quantification over
all right tails ensures the same kernel decomposition works for both sides
of the eventual equality. -/
def Along (F : SimpleGraph U) (u t : U) (K : List RTree) : Prop :=
  ∀ {W : Type} {J : SimpleGraph W} {w : W} {D : RTree}, Represents J w D →
    Represents (bridge F J t w) (.inl u) (chain K D)

theorem Along.move {K : List RTree} (h : Along F u t K) (e : F ≃g H)
    (hu : e u = v) (ht : e t = s) : Along H v s K := by
  intro W J w D hd
  exact carry (h hd) (bridgeIso e Iso.refl ht rfl) (congrArg Sum.inl hu)

theorem Along.single (h : Represents F u A) : Along F u u [A] :=
  fun {_ _ _ _} hd => rep_bridge h hd

theorem swap_join (A D B : RTree) : join (join A D) B = join (join A B) D := by
  simp only [join,children_node]
  rw [Multiset.cons_swap]

theorem Along.on_left {K : List RTree} (h : Along F u t (A::K)) (hb : Represents H v B) :
    Along (bridge F H u v) (.inl u) (.inl t) (join A B :: K) := by
  intro W J w D hd
  have ht := rep_bridge (h hd) hb
  rw [chain,swap_join,← chain] at ht
  exact carry ht (bridgeSwap F J H t u w v) rfl

theorem Along.on_right {K : List RTree} (ha : Represents F u A) (h : Along H v s K) :
    Along (bridge F H u v) (.inl u) (.inr s) (A::K) := by
  intro W J w D hd
  have ht := rep_bridge ha (h hd)
  exact carry ht (bridgeAssoc F H J u v s w).symm rfl

theorem along_whole {G : Model} {x : RTree} (h : Realizes G x) :
    ∀ t : G.V, ∃ V K, Along (whole G) G.root t (V::K) := by
  induction h with
  | single =>
    rintro ⟨⟩
    exact ⟨_,[],Along.single (show Represents (whole leaf) leaf.root (node 0) from
      ⟨leaf,.single,Iso.refl,rfl⟩)⟩
  | @attach G H s x hg hh ig ih =>
    have ha : Represents (whole G) G.root (node s) := ⟨G,hg,Iso.refl,rfl⟩
    have hb : Represents (whole H) H.root x := ⟨H,hh,Iso.refl,rfl⟩
    rw [whole_graft]
    rintro (t|t)
    · obtain ⟨V,K,h⟩ := ig t
      exact ⟨_,K,h.on_left hb⟩
    obtain ⟨V,K,h⟩ := ih t
    exact ⟨_,_,Along.on_right ha h⟩

theorem along_tree [Fintype U] (h : F.IsTree) (u t : U) :
    ∃ K, Along F u t K := by
  obtain ⟨x,G,hg,e,rfl⟩ := from_graph F u h
  obtain ⟨V,K,hk⟩ := along_whole hg (e.toEquiv.symm t)
  exact ⟨_,hk.move e rfl (e.toEquiv.apply_symm_apply _)⟩

end Graph
end StanleyRed.Mirror
