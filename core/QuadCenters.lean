import FiveReduction

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}
/-- The physical square consequence of Lemma 4.4, allowing regular
witness vertices on the square. -/
def QuadCenters (L : Walls M) : Prop := ∀ a b c d,
  0 ≤ L.defect a → 0 ≤ L.defect b → 0 ≤ L.defect c → 0 ≤ L.defect d →
  M.Adj a b → M.Adj b c → M.Adj c d → M.Adj d a → a ≠ c → b ≠ d →
  ¬M.Adj a c → ¬M.Adj b d →
  ∃ v, M.Adj v a ∧ M.Adj v b ∧ M.Adj v c ∧ M.Adj v d

theorem center_degree (H : L.Tight) {a b c d v : V}
    (hab : M.Adj a b) (hbc : M.Adj b c) (hcd : M.Adj c d) (hda : M.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d)
    (ha : M.Adj v a) (hb : M.Adj v b) (hc : M.Adj v c) (hd : M.Adj v d) :
    L.defect v = -2 ∧ neighbors M v = {a,b,c,d} := by
  have hn : ¬(-1 ≤ L.defect v) := fun h => no_square_link H h ha hb hc hd hab hbc hcd hda hac hbd
  have hv := L.defect_lower H v
  refine ⟨by omega,?_⟩
  have hsize : (neighbors M v).card ≤ 4 := by
    by_cases hw : v ∈ Set.range M.w
    · have := (link_card H v).1 hw
      omega
    · have := (link_card H v).2 hw
      omega
  have hs : ({a,b,c,d} : Finset V) ⊆ neighbors M v := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_neighbors]
    grind
  symm
  apply Finset.eq_of_subset_of_card_le hs
  simpa [ne_adj hab,hac,(ne_adj hda).symm,ne_adj hbc,hbd,ne_adj hcd] using hsize

#print axioms center_degree

theorem quad_outside (H : L.Tight) (centers : QuadCenters L) {a b c d x y : V}
    (pa : 0 ≤ L.defect a) (pb : 0 ≤ L.defect b) (pc : 0 ≤ L.defect c) (pd : 0 ≤ L.defect d)
    (hab : M.Adj a b) (hbc : M.Adj b c) (hcd : M.Adj c d) (hda : M.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (nac : ¬M.Adj a c) (nbd : ¬M.Adj b d)
    (px : 0 < L.defect x) (py : 0 < L.defect y) (hne : x ≠ y) (hxy : ¬M.Adj x y)
    (hx : x ∉ ({a,b,c,d} : Finset V)) (hy : y ∉ ({a,b,c,d} : Finset V)) : False := by
  obtain ⟨v,ha,hb,hc,hd⟩ := centers _ _ _ _ pa pb pc pd hab hbc hcd hda hac hbd nac nbd
  obtain ⟨hv,hv'⟩ := center_degree H hab hbc hcd hda hac hbd ha hb hc hd
  have hs : (∑ z ∈ ({x,y} : Finset V), L.defect z) -
      (∑ z ∈ ({v} : Finset V), L.defect z) ≤ 3 := by
    apply L.independent_negative H
    · intro i hi j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact M.adj_irrefl _
      · exact hxy
      · exact fun h => hxy (M.adj_symm h)
      · exact M.adj_irrefl _
    · intro i hi j hj he
      have eq := Finset.mem_singleton.mp hj
      subst j
      have hmem := mem_neighbors.mpr (M.adj_symm he)
      rw [hv'] at hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      grind
    · intro i hi hj
      exact M.opposite_ne i ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)
  rw [Finset.sum_pair hne,Finset.sum_singleton,hv] at hs
  omega

#print axioms quad_outside

theorem QuadCenters.positive (h : QuadCenters L) (H : L.Tight)
    (hp : 4 ≤ posExcess L.defect) : SquareCenters L := by
  intro a b c d ha hb hc hd hab hbc hcd hda hac hbd
  apply h a b c d ha.le hb.le hc.le hd.le hab hbc hcd hda hac hbd
  · exact fun he => L.triangle_free H hp ha hb hc hab hbc (M.adj_symm he)
  · exact fun he => L.triangle_free H hp hb hc hd hbc hcd (M.adj_symm he)

#print axioms QuadCenters.positive

end
end ErdosOlerCore.HighDefect
