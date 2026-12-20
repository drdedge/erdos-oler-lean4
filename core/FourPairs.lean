import FourGeometry

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

open Delaunay.Walls

/-- Two independent edges. Number the vertices so that the first
edge is critical. Each nonnegative tip of the other must meet it. -/
structure MatchCase (L : Walls M) where
  p : Fin 4 → V
  labels : Labels L 4 false p
  edges : ∀ i j, M.Adj (p i) (p j) ↔ linked matching₄ i j = true
  critical : Cr L (p 0) (p 1)
  other : ∃ j k, M.Opposite (p 2) (p 3) j k
  blocked : ∀ z, 0 ≤ L.defect z → M.Adj z (p 2) → M.Adj z (p 3) →
    M.Adj z (p 0) ∨ M.Adj z (p 1)

/-- A path and an isolated vertex. A regular opposite on the second
spoke cannot miss the isolated vertex. -/
structure ShortCase (L : Walls M) where
  p : Fin 4 → V
  labels : Labels L 4 false p
  edges : ∀ i j, M.Adj (p i) (p j) ↔ linked shortPath₄ i j = true
  critical : Cr L (p 0) (p 1)
  other : ∃ j k, M.Opposite (p 0) (p 2) j k
  blocked : ∀ z, 0 ≤ L.defect z → M.Adj z (p 0) → M.Adj z (p 2) → M.Adj z (p 3)
  covers : ∀ z, L.defect z < 0 → M.Adj (p 1) z ∨ M.Adj (p 2) z ∨ M.Adj (p 3) z

structure EndDoubleCase (L : Walls M) where
  p : Fin 3 → V
  labels : Labels L 3 true p
  edges : ∀ i j, M.Adj (p i) (p j) ↔ linked endDouble i j = true
  first : Cr L (p 0) (p 1)
  last : Cr L (p 1) (p 2)
  covers : ∀ z, L.defect z < 0 → M.Adj (p 0) z ∨ M.Adj (p 2) z

theorem double_case (H : L.Tight) (h : Pattern L true endDouble) :
    Nonempty (EndDoubleCase L) := by
  obtain ⟨p,l,e⟩ := h
  have h₀ : L.defect (p 0) = 2 := l.val 0
  have h₁ : L.defect (p 1) = 1 := l.val 1
  have h₂ : L.defect (p 2) = 1 := l.val 2
  obtain ⟨u,v⟩ := two_spokes H (l.pos 1) (l.pos 0) (l.pos 2)
    ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide))
    (l.inj.ne (by decide)) (by omega)
  refine ⟨⟨p,l,e,cr_symm u,v,?_⟩⟩
  intro z hz
  have ind : ∀ x ∈ ({p 0,p 2} : Finset V), ∀ y ∈ ({p 0,p 2} : Finset V), ¬M.Adj x y := by
    intro x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rw [e] <;> decide
  obtain ⟨x,hx,hx'⟩ := L.negative_neighbor H ind (by simp [l.inj.eq_iff,h₀,h₂]) hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  grind

#print axioms double_case

theorem second_edge (H : L.Tight) {p : Fin 4 → V} (lab : Labels L 4 false p)
    (a b c d : Fin 4)
    (only : ∀ i j, M.Adj (p i) (p j) → same i j a b ∨ same i j c d) :
    ∃ j k, M.Opposite (p c) (p d) j k := by
  let X := Finset.univ.image p
  have card : X.card = 4 := by
    unfold X
    rw [Finset.card_image_of_injective _ lab.inj]
    simp
  have mass : 4 ≤ ∑ v ∈ X, L.defect v := by
    have he : ∀ v ∈ X, L.defect v = 1 := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      simp [lab.val,wt]
    rw [Finset.sum_congr rfl he,Finset.sum_const,card]
    norm_num
  by_contra hn
  have e (i : I) (hi : i ∈ M.unsupported X) :
      same (M.src (M.left i)) (M.dst (M.left i)) (p a) (p b) := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2.1
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2.2.1
    have he := M.adj_side (M.left i)
    rw [← hu,← hv] at he
    rcases only u v he with h|h
    · unfold same at h ⊢
      grind
    · unfold same at h
      exact (hn ⟨_,_,i,by grind,.inl ⟨rfl,rfl⟩⟩).elim
  obtain ⟨i,hi,j,hj,hne⟩ := two_fail H mass
  have hi' := e i hi
  have hj' := e j hj
  unfold same at hi' hj'
  exact hne (L.edge_unique H (by grind))

#print axioms second_edge

omit [Fintype V] [Fintype I] [Fintype W] in
theorem reindex_four {p : Fin 4 → V} (l : Labels L 4 false p) (f : Fin 4 → Fin 4)
    (inv : ∀ i, f (f i) = i) : Labels L 4 false (p ∘ f) where
  inj := l.inj.comp (Function.LeftInverse.injective (show Function.LeftInverse f f from inv))
  all := by
    intro v hv
    obtain ⟨i,rfl⟩ := l.all v hv
    exact ⟨f i,by simp [inv]⟩
  val := by intro i; simp [l.val,wt]

#print axioms reindex_four

theorem matching_case (H : L.Tight) (centers : QuadCenters L)
    (pat : Pattern L false matching₄) : Nonempty (MatchCase L) := by
  have make (p : Fin 4 → V) (l : Labels L 4 false p)
      (e : ∀ i j, M.Adj (p i) (p j) ↔ linked matching₄ i j = true)
      (crit : Cr L (p 0) (p 1)) : Nonempty (MatchCase L) := by
    have only : ∀ i j, linked matching₄ i j = true → same i j 0 1 ∨ same i j 2 3 := by
      unfold same
      decide
    refine ⟨⟨p,l,e,crit,second_edge H l _ _ _ _
      (fun i j h => only i j ((e i j).mp h)),?_⟩⟩
    intro z hz h₂ h₃
    by_contra! hn
    exact stray_witness H (l.pos 0) (l.pos 1) (l.pos 2) (l.pos 3) hz
      (l.inj.ne (by decide)) ((e _ _).mpr (by decide)) (l.inj.ne (by decide))
      (l.inj.ne (by decide)) (l.inj.ne (by decide)) (l.inj.ne (by decide))
      (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)
      h₂ h₃ hn.2 (fun h => (hn.1 h).elim) (.inr (fun h => (by rw [e]; decide : ¬M.Adj (p 0) (p 2)) h |>.elim))
  obtain ⟨p,l,e⟩ := pat
  have h := separated_rule H centers _ _ _ _ (l.pos 0) (l.pos 1) (l.pos 2) (l.pos 3)
    ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide))
    (l.inj.ne (by decide)) (l.inj.ne (by decide)) (l.inj.ne (by decide)) (l.inj.ne (by decide))
    (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)
  rcases h with h|h
  · exact make p l e h
  · let f : Fin 4 → Fin 4 := ![2,3,0,1]
    apply make (p ∘ f) (reindex_four l f (by unfold f; decide)) _ h
    have equiv : ∀ i j, linked matching₄ (f i) (f j) = linked matching₄ i j := by unfold f; decide
    intro i j
    exact (e _ _).trans (by rw [equiv])

#print axioms matching_case

theorem short_case (H : L.Tight) (centers : QuadCenters L)
    (pat : Pattern L false shortPath₄) : Nonempty (ShortCase L) := by
  have make (p : Fin 4 → V) (l : Labels L 4 false p)
      (e : ∀ i j, M.Adj (p i) (p j) ↔ linked shortPath₄ i j = true)
      (crit : Cr L (p 0) (p 1)) : Nonempty (ShortCase L) := by
    have only : ∀ i j, linked shortPath₄ i j = true → same i j 0 1 ∨ same i j 0 2 := by
      unfold same
      decide
    refine ⟨⟨p,l,e,crit,second_edge H l _ _ _ _
      (fun i j h => only i j ((e i j).mp h)),?_,?_⟩⟩
    · intro z hz h₀ h₂
      by_contra hn
      exact stray_witness H (l.pos 1) (l.pos 3) (l.pos 0) (l.pos 2) hz
        (l.inj.ne (by decide)) ((e _ _).mpr (by decide)) (l.inj.ne (by decide))
        (l.inj.ne (by decide)) (l.inj.ne (by decide)) (l.inj.ne (by decide))
        (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)
        h₀ h₂ hn (fun _ => (e _ _).mpr (by decide)) (.inl (by rw [e]; decide))
    · intro z hz
      let S : Finset V := {p 1,p 2,p 3}
      have ind : ∀ x ∈ S, ∀ y ∈ S, ¬M.Adj x y := by
        intro x hx y hy
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rw [e] <;> decide
      obtain ⟨x,hx,hx'⟩ := L.negative_neighbor H ind (by norm_num [S,l.inj.eq_iff,l.val,wt]) hz
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
      grind
  obtain ⟨p,l,e⟩ := pat
  have h := isolated_rule H centers _ _ _ _ (l.pos 1) (l.pos 0) (l.pos 2) (l.pos 3)
    ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide))
    (l.inj.ne (by decide)) (l.inj.ne (by decide)) (l.inj.ne (by decide)) (l.inj.ne (by decide))
    (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)
  rcases h with h|h
  · exact make p l e (cr_symm h)
  · let f : Fin 4 → Fin 4 := ![0,2,1,3]
    apply make (p ∘ f) (reindex_four l f (by unfold f; decide)) _ h
    have equiv : ∀ i j, linked shortPath₄ (f i) (f j) = linked shortPath₄ i j := by unfold f; decide
    intro i j
    exact (e _ _).trans (by rw [equiv])

#print axioms short_case

end
end ErdosOlerCore.HighDefect
