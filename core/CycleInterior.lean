import CycleEuler

/-! Every off-rim vertex of a selected triangle has its entire link
selected. An incomplete link would have a leaf by the angular order,
whereas paired sides supply two distinct neighbors at each vertex of
the selected link. The negative indicator of these interior vertices
satisfies the edge test because any counterexample would supply a
chord. This is the weight argument in Lemma 4.4. -/

namespace ErdosOlerCore.Delaunay
noncomputable section
open Mesh
open scoped Classical
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {k : ℕ} [NeZero k]

namespace Belt
namespace Filling
variable {B : Belt M k} (F : Filling B)

theorem paired (c : T × Fin 3) (hc : F.u c.1 ≠ 0) (he : M.edge c ∉ B.edges) :
    ∃ d, F.u d.1 ≠ 0 ∧ M.src d = M.dst c ∧ M.dst d = M.src c ∧ M.p d ≠ M.p c := by
  have h0 := not_not.mp (mt (F.supported _).mp he)
  obtain ⟨⟨i,b⟩|i,rfl⟩ := M.e.symm.surjective c
  · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl,faceChain,cancel_eq] at h0
    cases b
    · exact ⟨M.left i,fun e => hc (h0.symm.trans e),(M.dst_right i).symm,
        (M.src_right i).symm,M.opposite_ne i⟩
    · exact ⟨M.right i,fun e => hc (h0.trans e),M.src_right i,
        M.dst_right i,(M.opposite_ne i).symm⟩
  · simp only [edge,Equiv.apply_symm_apply,Sum.map_inr,faceChain] at h0
    exact (hc h0).elim

#print axioms paired

variable [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
variable (H : L.Tight)
open HighDefect

def near (v : V) : Finset V := Finset.univ.filter (fun w =>
  ∃ c, M.src c = v ∧ M.dst c = w ∧ F.u c.1 ≠ 0)

omit [Fintype I] [Fintype W] in
theorem mem_near (v w : V) : w ∈ F.near v ↔ ∃ c, M.src c = v ∧ M.dst c = w ∧ F.u c.1 ≠ 0 :=
  by simp [near]

#print axioms mem_near

omit [Fintype I] [Fintype W] in
theorem near_pair {v w : V} (hv : v ∈ F.inner) (hw : w ∈ F.near v) :
    ∃ s ∈ F.near v, ∃ t ∈ F.near v, M.Adj w s ∧ M.Adj w t ∧ s ≠ t := by
  obtain ⟨c,hs,hd,hc⟩ := (F.mem_near v w).mp hw
  have hv0 := ((F.inner_iff _).mp hv).1
  obtain ⟨d,hf,h1,h2,h3⟩ := F.paired c hc fun e => hv0 (hs ▸ (B.edge_rim e).1)
  let b := (c.1,c.2+2)
  have hbs : M.src b = M.p c := (M.rotate_two c).2.1
  have hbd : M.dst b = v := (M.rotate_two c).2.2.trans hs
  obtain ⟨a,ha,has,had,_⟩ := F.paired b hc fun e => hv0 (hbd ▸ (B.edge_rim e).2)
  have hdv : M.dst d = v := h2.trans hs
  have hdw : M.src d = w := h1.trans hd
  refine ⟨M.p c,(F.mem_near _ _).mpr ⟨a,has.trans hbd,had.trans hbs,ha⟩,
    M.p d,(F.mem_near _ _).mpr ⟨(d.1,d.2+1),(M.rotate_one d).2.1.trans hdv,
      (M.rotate_one d).2.2,hf⟩,?_,?_,h3.symm⟩
  · rw [← hd]; exact M.adj_symm (M.adj_dst c)
  · rw [← hdw]; exact M.adj_symm (M.adj_src d)

#print axioms near_pair

include H in
theorem full_star {v : V} (hv : v ∈ F.inner) :
    v ∉ Set.range M.w ∧ F.near v = neighbors M v := by
  obtain ⟨_,c,hc,he⟩ := (F.inner_iff _).mp hv
  have hne : (F.near v).Nonempty :=
    ⟨M.src c,(F.mem_near _ _).mpr ⟨(c.1,c.2+2),(M.rotate_two c).2.1.trans hc,
      (M.rotate_two c).2.2,he⟩⟩
  have hsub : F.near v ⊆ neighbors M v := by
    intro w hw
    obtain ⟨d,hs,hd,_⟩ := (F.mem_near _ _).mp hw
    exact mem_neighbors.mpr ⟨d,.inl ⟨hs,hd⟩⟩
  have hlow : L.defect v + 6 ≤ (F.near v).card := by
    by_contra! h
    obtain ⟨w,hw,hleaf⟩ := link_leaf H hne hsub h
    obtain ⟨s,hs,t,ht,h1,h2,hst⟩ := F.near_pair hv hw
    exact hst (hleaf s hs t ht h1 h2)
  have hle := Finset.card_le_card hsub
  have hwall : v ∉ Set.range M.w := by
    intro h
    have := (link_card H v).1 h
    omega
  have := (link_card H v).2 hwall
  exact ⟨hwall,Finset.eq_of_subset_of_card_le hsub (by omega)⟩

#print axioms full_star

include H in
theorem inner_live {c : T × Fin 3} (h : M.p c ∈ F.inner) : F.u c.1 ≠ 0 := by
  let b := (c.1,c.2+2)
  have he := (F.full_star H h).2
  have hv : M.src c ∈ F.near (M.p c) := he.symm ▸ mem_neighbors.mpr (M.adj_src c)
  obtain ⟨d,hs,hd,hh⟩ := (F.mem_near _ _).mp hv
  have eq : d = b := L.directed_unique H (hs.trans (M.rotate_two c).2.1.symm)
    (hd.trans (M.rotate_two c).2.2.symm)
  rw [eq] at hh
  exact hh

#print axioms inner_live

include H in
theorem chord {i : I} (hs : M.src (M.left i) ∈ B.rim) (hd : M.dst (M.left i) ∈ B.rim) :
    Sum.inl i ∈ B.edges := by
  obtain ⟨a,ha⟩ := (B.mem_rim _).mp hs
  obtain ⟨b,hb⟩ := (B.mem_rim _).mp hd
  have he : M.Adj (B.p a) (B.p b) := by rw [ha,hb]; exact M.adj_side _
  have hh : ∃ j, Connects M (B.c j) (M.src (M.left i)) (M.dst (M.left i)) := by
    rw [← ha,← hb]
    rcases (B.adj a b).mp he with rfl|rfl
    · exact ⟨a,B.sides a⟩
    · exact ⟨b,Or.symm (B.sides b)⟩
  obtain ⟨j,hj⟩ := hh
  apply (B.mem_edges _).mpr
  refine ⟨j,?_⟩
  unfold Belt.e
  rcases hj with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [L.directed_unique H h1 h2]
    simp [edge,left]
  · rw [L.directed_unique H (h1.trans (M.src_right i).symm) (h2.trans (M.dst_right i).symm)]
    simp [edge,right]

#print axioms chord

include H in
theorem no_bad_edge (i : I)
    (hl : M.p (M.left i) ∈ F.inner) (hr : M.p (M.right i) ∈ F.inner)
    (hs : M.src (M.left i) ∉ F.inner) (hd : M.dst (M.left i) ∉ F.inner) : False := by
  have h := F.inner_live H hl
  have hh := F.inner_live H hr
  have hs' : M.src (M.left i) ∈ B.rim := by
    by_contra e
    exact hs ((F.inner_iff _).mpr ⟨e,((M.left i).1, (M.left i).2+1),(M.rotate_one (M.left i)).1,h⟩)
  have hd' : M.dst (M.left i) ∈ B.rim := by
    by_contra e
    exact hd ((F.inner_iff _).mpr ⟨e,((M.left i).1, (M.left i).2+2),(M.rotate_two (M.left i)).1,h⟩)
  have he := (F.supported _).mpr (chord H hs' hd')
  have h0 : ∀ x y : F₂, x ≠ 0 → y ≠ 0 → x+y = 0 := by decide
  exact he (h0 _ _ h hh)

#print axioms no_bad_edge

include H in
theorem interior_weight : -3 ≤ ∑ v ∈ F.inner, L.defect v := by
  let a : V → ℝ := fun v => -mark F.inner v
  have h (v) : -1 ≤ a v ∧ a v ≤ 0 := by
    unfold a
    exact ⟨neg_le_neg (mark_range _ _).2,neg_nonpos.mpr (mark_range _ _).1⟩
  have hf : M.testFace a := by
    intro c
    change a (M.src c) + a (M.dst c) - 2*a (M.p c) ≤ 2
    linarith only [(h (M.src c)).2,(h (M.dst c)).2,(h (M.p c)).1]
  have he : M.testEdge a := by
    intro i
    unfold a mark
    split_ifs <;> first | (solve | norm_num) | exact (F.no_bad_edge H i (by assumption)
      (by assumption) (by assumption) (by assumption)).elim
  have hw : L.testWall a := by
    intro i _
    have h1 (v w : V) : max 0 (a v - a w) ≤ 1 :=
      max_le (by norm_num) (by linarith only [(h v).2,(h w).1])
    linarith only [h1 (M.w i) (M.w (M.s i)),h1 (M.w i) (M.w (M.s.symm i))]
  have hi : -(∑ v ∈ F.inner, (L.defect v:ℝ)) < 10/3 := by
    simpa [a,mark,Finset.sum_filter] using L.eq41 H hf he hw
  have hj : (-4 : ℤ) < ∑ v ∈ F.inner, L.defect v := by
    exact_mod_cast (show (-4 : ℝ) < ∑ v ∈ F.inner, (L.defect v:ℝ) by linarith)
  omega

#print axioms interior_weight

end Filling

end Belt
end
end ErdosOlerCore.Delaunay
