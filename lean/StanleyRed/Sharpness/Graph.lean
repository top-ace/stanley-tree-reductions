module
public import StanleyRed.Sharpness.Threshold

@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness
open Cards Cards.Frame RTree Polynomial
open scoped Classical

open SimpleGraph Cuts

/-- The family consists of genuine finite simple trees. The ordinary cut
polynomials and therefore the unrooted graph types are different. -/
theorem graph_witness (h : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W)
      (hg : G.IsTree) (hh : H.IsTree),
      Fintype.card V = 2*(h+6)+1 ∧ Fintype.card W = 2*(h+6)+1 ∧
      rooted hg x = (v h).tree ∧ rooted hh y = (w h).tree ∧
      (v h).Twin (h+6) ∧ (w h).Twin (h+6) ∧
      total ((v h).pool ∩ (w h).pool) = h+1 ∧ (v h).pool ≠ (w h).pool ∧
      SameRows (h+6) (cutU G) (cutU H) ∧ cutU G ≠ cutU H ∧ ¬ Nonempty (G ≃g H) := by
  obtain ⟨G,hg⟩ := exists_model (v h).tree
  obtain ⟨H,hh⟩ := exists_model (w h).tree
  have rg : Represents (whole G) G.root (v h).tree := ⟨G,hg,Iso.refl,rfl⟩
  have rh : Represents (whole H) H.root (w h).tree := ⟨H,hh,Iso.refl,rfl⟩
  have ne : cutU (whole G) ≠ cutU (whole H) := by rw [hg.cut_U,hh.cut_U]; exact U_ne h
  refine ⟨G.V,H.V,G.fv,H.fv,whole G,whole H,G.root,H.root,hg.tree,hh.tree,
    hg.sizes.1.trans (order_v h),hh.sizes.1.trans (order_w h),
    rooted_eq hg.tree rg,rooted_eq hh.tree rh,twin_v h,twin_w h,overlap_mass h,pool_ne h,
    ?_,ne,?_⟩
  · rw [hg.cut_U,hh.cut_U]
    exact rows_witness h
  rintro ⟨e⟩
  exact ne (iso_U e G.root)

/-- Graph formulation, with the underlying types varying over all finite
vertex sets and both roots explicitly specified. -/
def GraphRecover (m t : ℕ) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G.IsTree) (k : H.IsTree) (x : V) (y : W) (a b : Frame),
    rooted g x = a.tree → rooted k y = b.tree → a.Twin m → b.Twin m →
    t ≤ total (a.pool ∩ b.pool) → SameRows m (cutU G) (cutU H) → a.pool = b.pool

theorem graph_threshold (m t : ℕ) (hm : 6 ≤ m) : GraphRecover m t ↔ m-4 ≤ t := by
  constructor
  · intro hr
    by_contra! ht
    obtain ⟨h,h'⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm] at h'
    subst m
    obtain ⟨V,W,iv,iw,G,H,x,y,hg,hh,_,_,gx,hy,hv,hw,mass,ne,he,_⟩ := graph_witness h
    exact ne (hr hg hh x y _ _ gx hy hv hw (by omega) he)
  intro ht V W iv iw G H hg hh x y a b gx hy ha hb mass he
  apply (threshold m t hm).mpr ht a b ha hb mass
  rw [← gx,← hy,rooted_U,rooted_U]
  exact he

end StanleyRed.Sharpness
