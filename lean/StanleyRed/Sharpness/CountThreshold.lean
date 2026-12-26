module
public import StanleyRed.Sharpness.Separation
public import StanleyRed.Cards.Reduced

/-! For each prescribed difference of the pool cardinalities, determine
the uniform recovery threshold for symbolic high rows and their endpoint. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Sharpness.Switch
open Cards Cards.Frame Cards.Residual Cards.Subsets RTree SimpleGraph Cuts
open scoped Classical

def gap (a b : Frame) := (a.pool.card - b.pool.card) + (b.pool.card - a.pool.card)

theorem bonus_eq (a b : Frame) :
    bonus a.pool.card b.pool.card = gain (gap a b) := by
  unfold bonus gain gap
  split_ifs <;> omega

theorem gap_exact (h k : ℕ) : gap (first h k) (second h k) = h := by
  unfold gap
  rw [pool_count]
  omega

theorem graph_witness (h k : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W)
      (r : V) (s : W) (hg : G.IsTree) (hh : H.IsTree),
      Fintype.card V = 2*(k+gain h+5)+1 ∧ Fintype.card W = 2*(k+gain h+5)+1 ∧
      rooted hg r = (first h k).tree ∧ rooted hh s = (second h k).tree ∧
      (first h k).Twin (k+gain h+5) ∧ (second h k).Twin (k+gain h+5) ∧
      gap (first h k) (second h k) = h ∧
      total ((first h k).pool ∩ (second h k).pool) = k+1 ∧
      (first h k).pool ≠ (second h k).pool ∧
      Same (k+gain h+5) (cutU G) (cutU H) ∧
      connectedC (3 : ℚ) G ≠ connectedC (3 : ℚ) H ∧
      cutU G ≠ cutU H ∧ ¬ Nonempty (G ≃g H) := by
  obtain ⟨G,hg⟩ := exists_model (first h k).tree
  obtain ⟨H,hh⟩ := exists_model (second h k).tree
  have rg : Represents (whole G) G.root (first h k).tree := ⟨G,hg,Iso.refl,rfl⟩
  have rh : Represents (whole H) H.root (second h k).tree := ⟨H,hh,Iso.refl,rfl⟩
  have ne : cutU (whole G) ≠ cutU (whole H) := by
    rw [hg.cut_U,hh.cut_U]
    exact full_ne h k
  refine ⟨G.V,H.V,G.fv,H.fv,whole G,whole H,G.root,H.root,hg.tree,hh.tree,
    hg.sizes.1.trans (size_first h k),hh.sizes.1.trans (size_second h k),
    rooted_eq hg.tree rg,rooted_eq hh.tree rh,twin_first h k,twin_second h k,
    gap_exact h k,common_mass h k,pool_distinct h k,?_,?_,ne,?_⟩
  · rw [hg.cut_U,hh.cut_U]
    exact symbolic_rows h k
  · rw [connectedC_three hg.tree,connectedC_three hh.tree,hg.cut_U,hh.cut_U]
    exact marked_ne (x_ne_y h k)
  rintro ⟨e⟩
  exact ne (iso_U e G.root)

/-- Universal implication about tree pairs at a fixed cardinality gap h,
arm order m and lower bound t on the common mass. -/
def GraphRecover (m h t : ℕ) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G.IsTree) (k : H.IsTree) (r : V) (s : W) (a b : Frame),
    rooted g r = a.tree → rooted k s = b.tree → a.Twin m → b.Twin m →
    gap a b = h → t ≤ total (a.pool ∩ b.pool) → Same m (cutU G) (cutU H) →
    a.pool = b.pool

theorem recovery (m h t : ℕ) (bound : m ≤ t + 3 + gain h) :
    GraphRecover m h t := by
  intro V W iv iw G H g k r s a b ga kb ha hb hgap ht he
  rw [← rooted_U g r,← rooted_U k s,ga,kb] at he
  apply cardinal_rigidity ha hb he Multiset.inter_le_left Multiset.inter_le_right
  rw [bonus_eq,hgap]
  omega

theorem graph_threshold (m h t : ℕ) (hm : gain h + 5 ≤ m) :
    GraphRecover m h t ↔ m ≤ t + 3 + gain h := by
  refine ⟨?_,recovery m h t⟩
  intro hr
  by_contra! ht
  let n := m-(gain h+5)
  have hn : m = n + gain h + 5 := by unfold n; omega
  obtain ⟨V,W,iv,iw,G,H,r,s,hg,hh,_,_,ga,kb,hv,hw,hgap,hc,ne,he,_⟩ := graph_witness h n
  rw [hn] at hr
  exact ne (hr hg hh r s _ _ ga kb hv hw hgap (by omega) he)

/-- Only the symbolic observations and one numerical boundary weight are
needed for full reconstruction at the stated thresholds. -/
theorem graph_reconstruct {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (g : G.IsTree) (k : H.IsTree)
    {r : V} {s : W} {a b : Frame} {m : ℕ}
    (ga : rooted g r = a.tree) (kb : rooted k s = b.tree)
    (ha : a.Twin m) (hb : b.Twin m)
    (bound : m ≤ total (a.pool ∩ b.pool) + 3 + gain (gap a b))
    (he : Same m (cutU G) (cutU H))
    (obs : connectedC (3 : ℚ) G = connectedC (3 : ℚ) H) :
    a.pool = b.pool ∧ a.SameAllocation b ∧ ∃ e : G ≃g H, e r = s := by
  have p := recovery _ _ _ bound g k r s a b ga kb ha hb rfl le_rfl he
  exact ⟨p,three_hosts_two_inputs g k ga kb ha.balanced hb.balanced obs
    (congrArg hosts.bag p)⟩

end StanleyRed.Sharpness.Switch
