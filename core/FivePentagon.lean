import FiveCases

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- The interior information from the chordless pentagon lemma. -/
def PentagonShape (L : Walls M) : Prop :=
  ∀ (p : Fin 5 → V), Walls.Labels L 5 false p →
    (∀ i j, M.Adj (p i) (p j) ↔ i+1 = j ∨ j+1 = i) →
    (∃ N, L.defect N = -1 ∧ ∀ i, M.Adj N (p i)) ∨
    (∃ A B, L.defect A = -2 ∧ L.defect B = -1 ∧ A ∉ Set.range M.w ∧
      M.Adj A B ∧ (∀ v, M.Adj A v → v ≠ B → 0 < L.defect v) ∧
      (∀ v, M.Adj B v → v ≠ A → 0 < L.defect v))

omit [Fintype V] [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] in
theorem interior_opposite {a b : V} (ha : a ∉ Set.range M.w) (h : M.Adj a b) :
    ∃ j k, M.Opposite a b j k := by
  obtain ⟨c,hc⟩ := h
  rcases M.side_cases c with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨_,_,i,hc,.inl ⟨rfl,rfl⟩⟩
  · rw [M.src_right,M.dst_right] at hc
    exact ⟨_,_,i,by grind,.inl ⟨rfl,rfl⟩⟩
  · rw [M.src_link,M.dst_link] at hc
    rcases hc with h|h
    · exact (ha ⟨_,h.1⟩).elim
    · exact (ha ⟨_,h.2⟩).elim

#print axioms interior_opposite

theorem pentagon_rim (H : L.Tight) {A B : V} (ha : L.defect A = -2)
    (hi : A ∉ Set.range M.w) (hab : M.Adj A B) :
    ∃ R, M.Adj A R ∧ R ≠ B ∧ ¬M.Adj R B ∧
      ∀ u, M.Adj A u → u ≠ R → u ≠ B → M.Adj u B := by
  obtain ⟨j,k,ho⟩ := interior_opposite hi hab
  obtain ⟨hne,ja,jb,ka,kb⟩ := opposite_incidence ho
  have hs : ({B,j,k} : Finset V) ⊆ neighbors M A := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rw [mem_neighbors]
    rcases hz with rfl|rfl|rfl
    · exact hab
    · exact M.adj_symm ja
    · exact M.adj_symm ka
  have hsize : (neighbors M A).card = 4 := by
    have := (link_card H A).2 hi
    omega
  have hcard : ({B,j,k} : Finset V).card = 3 := by
    simp [(ne_adj jb).symm,(ne_adj kb).symm,hne]
  obtain ⟨R,hR,hr⟩ := Finset.exists_of_ssubset
    (show ({B,j,k} : Finset V) ⊂ neighbors M A from
      ⟨hs,fun h => by have := Finset.card_le_card h; omega⟩)
  have eq : insert R ({B,j,k} : Finset V) = neighbors M A := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hR hs)
    rw [Finset.card_insert_of_notMem hr,hcard,hsize]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  refine ⟨R,mem_neighbors.mp hR,by grind,?_,?_⟩
  · intro h
    have := opposite_full H ho (M.adj_symm (mem_neighbors.mp hR)) h
    grind
  · intro u hu hne' hne''
    have h := mem_neighbors.mpr hu
    rw [← eq] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    grind

#print axioms pentagon_rim

theorem pentagon_excluded (H : L.Tight) (hp : posExcess L.defect = 5)
    {p : Fin 5 → V} (labels : Walls.Labels L 5 false p)
    {A B : V} (ha : L.defect A = -2) (hb : L.defect B = -1)
    (hi : A ∉ Set.range M.w) (hab : M.Adj A B)
    (pa : ∀ v, M.Adj A v → v ≠ B → 0 < L.defect v)
    (pb : ∀ v, M.Adj B v → v ≠ A → 0 < L.defect v) : False := by
  obtain ⟨R,har,hrb,nrb,common⟩ := pentagon_rim H ha hi hab
  have pr := pa R har hrb
  have hr : L.defect R = 1 := by
    obtain ⟨i,rfl⟩ := labels.all R pr
    rw [labels.val]
    simp [Walls.wt]
  have fan (u v : V) (hu : M.Adj A u) (hv : M.Adj A v) (he : M.Adj u v) :
      u = B ∨ u = R ∨ v = B ∨ v = R := by
    by_contra! h
    have ub := common u hu h.2.1 h.1
    have vb := common v hv h.2.2.2 h.2.2.1
    have hs : ({u,v,B} : Finset V) ⊆ neighbors M A := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rw [mem_neighbors]
      grind
    obtain ⟨x,hx,hx'⟩ := link_leaf H (by simp : ({u,v,B} : Finset V).Nonempty)
      hs (by simp [ne_adj he,ne_adj ub,ne_adj vb,ha])
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ne_adj vb (hx' _ (by simp) _ (by simp) he ub)
    · exact ne_adj ub (hx' _ (by simp) _ (by simp) (M.adj_symm he) vb)
    · exact ne_adj he (hx' _ (by simp) _ (by simp) (M.adj_symm ub) (M.adj_symm vb))
  have nBR : ¬M.Adj B R := fun h => nrb (M.adj_symm h)
  have across (u v z : V) (hu : M.Adj A u) (hv : M.Adj A v) (he : M.Adj u v)
      (zu : M.Adj z u) (zv : M.Adj z v) : z ≠ B ∧ z ≠ R := by
    have := M.adj_irrefl B
    have := M.adj_irrefl R
    have h := fan u v hu hv he
    grind
  have Q : Nonempty (Pentagon L) := by
    refine ⟨⟨A,B,R,ha,hb,hr,fun i h => hi ⟨i,h⟩,?_,?_,?_⟩⟩
    · intro c hc
      exact fan _ _ (hc ▸ M.adj_src c) (hc ▸ M.adj_dst c) (M.adj_side _)
    · intro i
      dsimp only
      have au := M.adj_src (M.left i)
      have av := M.adj_dst (M.left i)
      have bu := M.adj_dst (M.right i)
      have bv := M.adj_src (M.right i)
      rw [M.dst_right] at bu
      rw [M.src_right] at bv
      have hne := M.opposite_ne i
      rintro (h|h)
      · rw [h] at au av
        exact ⟨fan _ _ au av (M.adj_side _), fun _ => across _ _ _ au av (M.adj_side _) bu bv,
          fun k => (hne (h.trans k.symm)).elim⟩
      · rw [h] at bu bv
        exact ⟨fan _ _ bu bv (M.adj_side _),fun k => (hne (k.trans h.symm)).elim,
          fun _ => across _ _ _ bu bv (M.adj_side _) au av⟩
    · intro i
      dsimp only
      intro h
      obtain ⟨_,bu,bv,ru,rv⟩ := opposite_incidence
        (show M.Opposite (M.src (M.left i)) (M.dst (M.left i)) B R from
          ⟨i,.inl ⟨rfl,rfl⟩,h⟩)
      by_contra! hn
      exact L.triangle_free H (by omega) pr (pb _ bu hn.1) (pb _ bv hn.2)
        ru (M.adj_side _) (M.adj_symm rv)
  exact Q.some.exclude H hp

#print axioms pentagon_excluded

theorem wheel_excluded (H : L.Tight) (hp : posExcess L.defect = 5)
    {p : Fin 5 → V} (labels : Walls.Labels L 5 false p)
    (adj : ∀ i j, M.Adj (p i) (p j) ↔ i+1 = j ∨ j+1 = i)
    {N : V} (hn : L.defect N = -1) (hf : ∀ i, M.Adj N (p i)) : False := by
  have mark : Marking L 1 := by
    apply fan_marking H (P:=Finset.univ.image p) hn (labels.pos 0)
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact labels.pos i
    · intro v hv
      obtain ⟨i,rfl⟩ := labels.all v hv
      exact .inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact hf i
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨p (i+1),Finset.mem_image_of_mem _ (Finset.mem_univ _),(adj _ _).mpr (.inr rfl)⟩
    · exact .inl (hf 0)
  have := marked H mark
  omega

#print axioms wheel_excluded

theorem closed_link (H : L.Tight) {v : V} {S : Finset V} (hn : S.Nonempty)
    (hs : S ⊆ neighbors M v)
    (hc : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, M.Adj x y ∧ M.Adj x z ∧ y ≠ z) :
    v ∉ Set.range M.w ∧ neighbors M v = S ∧ L.defect v = (S.card : ℤ) - 6 := by
  have hm : L.defect v + 6 ≤ (S.card : ℤ) := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := link_leaf H hn hs h
    obtain ⟨y,hy,z,hz,xy,xz,yz⟩ := hc x hx
    exact yz (hx' y hy z hz xy xz)
  have hcard := Finset.card_le_card hs
  have hi : v ∉ Set.range M.w := by
    intro h
    have := (link_card H v).1 h
    omega
  have := (link_card H v).2 hi
  exact ⟨hi,(Finset.eq_of_subset_of_card_le hs (by omega)).symm,by omega⟩

#print axioms closed_link

end
end ErdosOlerCore.HighDefect
