module
public import StanleyRed.Cards.Variable
public import StanleyRed.Cards.Connected

/-! The marked polynomial with an arbitrary boundary weight is a sum
over actual connected induced subgraphs. In particular it can be used
without any assumption on the unmarked U-polynomials. -/
@[expose] public section
noncomputable section
namespace StanleyRed.Cards.Subsets
open Polynomial RTree SimpleGraph Cuts Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {S : Type} [CommRing S] [Algebra ℚ S] (Y : S)
variable {c : Finset V} {D : Finset (Sym2 V)}

omit [Fintype V] in
theorem select_part (s : Finset (Finset V)) (i : ℕ) :
    MvPolynomial.pderiv i (mon s) =
      ∑ c ∈ s, if i = c.card then mon (s.erase c) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [mon]
  | @insert c s hc ih =>
    have he : mon (insert c s) = p c.card * mon s := prod_insert hc
    rw [he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,add_comm,
      sum_insert hc,erase_insert hc,mul_sum]
    congr 1
    · by_cases hi : i = c.card
      · subst i
        simp [p]
      rw [ite_eq_right hi,p,MvPolynomial.pderiv_X_of_ne (Ne.symm hi),mul_zero]
    refine sum_congr rfl fun d hd => ?_
    rw [erase_insert_of_ne (by rintro rfl; contradiction)]
    split
    · rw [mon,mon,prod_insert (show c ∉ s.erase d from fun h => hc (mem_erase.mp h).2)]
    rw [mul_zero]

theorem external_weight (h : G.IsTree) (hd : D ⊆ G.edgeFinset)
    (hc : c ∈ blocks (G.deleteEdges ↑D)) :
    Boundary.ev Y (mon ((blocks (G.deleteEdges ↑D)).erase c)) =
      Y ^ D.card * (1-Y) ^ (Fintype.card V - c.card - D.card) := by
  let s := (blocks (G.deleteEdges ↑D)).erase c
  have hcard : s.card = D.card := by
    unfold s
    rw [card_erase_of_mem hc,cut_count h hd]
    omega
  have hsum : (∑ a ∈ s, (a.card-1)) + s.card = ∑ a ∈ s, a.card := by
    calc
      _ = ∑ a ∈ s, ((a.card-1)+1) := by rw [sum_add_distrib];simp
      _ = _ := by
        refine sum_congr rfl fun a ha => Nat.sub_add_cancel ?_
        obtain ⟨x,rfl⟩ := mem_blocks.mp (mem_erase.mp ha).2
        exact card_pos.mpr ⟨x,mem_block.mpr .rfl⟩
  have hrest : (∑ a ∈ s, a.card) + c.card = Fintype.card V :=
    (sum_erase_add _ _ hc).trans (size_blocks _)
  have hs : ∑ a ∈ s, (a.card-1) = Fintype.card V - c.card - D.card := by omega
  change Boundary.ev Y (mon s) = _
  have hv (a : Finset V) : Boundary.ev Y (p a.card) = Y * (1-Y)^(a.card-1) := by
    simp [Boundary.ev,p]
  rw [mon,map_prod,prod_congr rfl (fun a _ => hv a),prod_mul_distrib,
    prod_const,prod_pow_eq_pow_sum,hcard,hs]

omit [Algebra ℚ S] in
theorem boundary_column (h : G.IsTree) (hc : (G.induce (↑c : Set V)).Connected) :
    (∑ D ∈ G.edgeFinset.powerset.filter (fun D : Finset (Sym2 V) =>
      c ∈ blocks (G.deleteEdges ↑D)),
      Y ^ D.card * (1-Y) ^ (Fintype.card V - c.card - D.card)) =
      Y ^ (frontier G c).card := by
  have hs : (1 : S) = ∑ D ∈ (outside G c).powerset,
      Y ^ D.card * (1-Y) ^ (outside G c \ D).card := by
    simpa only [prod_const, show Y + (1-Y) = 1 by ring,one_pow] using
      (Finset.prod_add (fun _ => Y) (fun _ => 1-Y) (outside G c))
  conv_rhs => rw [← mul_one (Y ^ _),hs, mul_sum]
  symm
  refine Finset.sum_bij' (fun E _ => frontier G c ∪ E) (fun F _ => F \ frontier G c)
    ?_ ?_ ?_ ?_ ?_
  · intro E he
    have hs := mem_powerset.mp he
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,block_of_external hc hs⟩
    intro e he
    exact (mem_union.mp he).elim (fun h => (mem_sdiff.mp h).1)
      (fun h => (mem_inter.mp (hs h)).1)
  · intro F hf
    obtain ⟨hf,hc'⟩ := mem_filter.mp hf
    exact mem_powerset.mpr (outside_free h (mem_powerset.mp hf) hc')
  · intro E he
    exact free_inverse (mem_powerset.mp he)
  · intro F hf
    exact union_sdiff_of_subset (frontier_forced (mem_filter.mp hf).2)
  intro E he
  have hd := (frontier_disjoint G c).mono_right (mem_powerset.mp he)
  rw [card_union_of_disjoint hd,pow_add,card_sdiff_of_subset (mem_powerset.mp he),mul_assoc]
  have ht := card_formula h hc
  rw [show Fintype.card V - c.card - ((frontier G c).card + E.card) =
    (outside G c).card - E.card by omega]

theorem boundary_row (h : G.IsTree) (hd : D ⊆ G.edgeFinset) (i : ℕ) :
    Boundary.ev Y (MvPolynomial.pderiv i (mon (blocks (G.deleteEdges ↑D)))) =
      ∑ c ∈ blocks (G.deleteEdges ↑D), if i = c.card then
        Y ^ D.card * (1-Y) ^ (Fintype.card V - c.card - D.card) else 0 := by
  rw [select_part,map_sum]
  refine sum_congr rfl fun c hc => ?_
  split
  · exact external_weight Y h hd hc
  exact map_zero _

theorem boundary_deriv (h : G.IsTree) (i : ℕ) :
    Boundary.ev Y (MvPolynomial.pderiv i (cutU G)) =
      ∑ c ∈ univ.filter (fun c : Finset V => (G.induce (↑c : Set V)).Connected),
        if i = c.card then Y ^ (frontier G c).card else 0 := by
  rw [cutU,map_sum,map_sum]
  calc
    _ = ∑ D ∈ G.edgeFinset.powerset, ∑ c : Finset V, if c ∈ blocks (G.deleteEdges ↑D)
          then if i = c.card then
            Y ^ D.card * (1-Y) ^ (Fintype.card V - c.card - D.card)
          else 0 else 0 := by
      refine sum_congr rfl (fun D hd => ?_)
      rw [boundary_row Y h (mem_powerset.mp hd),sum_ite_mem,univ_inter]
    _ = _ := by
      rw [sum_comm,sum_filter]
      refine sum_congr rfl fun c _ => ?_
      by_cases hi : i = c.card
      · simp only [ite_eq_left hi]
        rw [← sum_filter]
        split
        · exact boundary_column Y h (by assumption)
        rename_i hc
        exact sum_eq_zero (fun _ hD => (hc (block_connected h (mem_filter.mp hD).2)).elim)
      simp [hi]

/-- This polynomial has X as size variable, with arbitrary boundary weight Y. -/
def connectedC (G : SimpleGraph V) : S[X] :=
  ∑ c ∈ univ.filter (fun c : Finset V => (G.induce (↑c : Set V)).Connected),
    C (Y ^ (frontier G c).card) * X ^ c.card

theorem connectedC_eq (h : G.IsTree) :
    connectedC Y G = Boundary.mark Y (cutU G) := by
  ext i
  rw [connectedC,finsetSum_coeff,Boundary.mark_coeff,boundary_deriv Y h]
  refine sum_congr rfl (fun c _ => ?_)
  rw [coeff_C_mul_X_pow]

theorem connectedC_three (h : G.IsTree) :
    connectedC (3 : ℚ) G = hosts.mark (cutU G) := by
  ext i
  rw [connectedC_eq _ h,Boundary.mark_coeff,Params.mark_coeff]
  have he : Boundary.ev (3 : ℚ) = hosts.ev := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Boundary.ev,Params.ev]
    · intro a
      change Boundary.ev (3 : ℚ) (p a) = hosts.ev (p a)
      rw [Params.ev_p]
      norm_num [Boundary.ev,p,hosts]
  rw [he]

end StanleyRed.Cards.Subsets
