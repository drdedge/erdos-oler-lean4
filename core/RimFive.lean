import FivePentagon
import QuadCenters

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- A nonconstant cyclic word of length five has a run of length
one or two. Start its indexing at the preceding letter. -/
theorem short_run {V : Type*} (x : Fin 5 → V) :
    (∀ i, x i = x 0) ∨
    ∃ a, x a ≠ x (a+1) ∧ (x (a+1) ≠ x (a+2) ∨ x (a+2) ≠ x (a+3)) := by
  by_cases h : ∃ a, x a ≠ x (a+1) ∧ (x (a+1) ≠ x (a+2) ∨ x (a+2) ≠ x (a+3))
  · exact .inr h
  push Not at h
  have h₀ : x 0 ≠ x 1 → x 1 = x 2 ∧ x 2 = x 3 := h 0
  have h₁ : x 1 ≠ x 2 → x 2 = x 3 ∧ x 3 = x 4 := h 1
  have h₂ : x 2 ≠ x 3 → x 3 = x 4 ∧ x 4 = x 0 := h 2
  have h₃ : x 3 ≠ x 4 → x 4 = x 0 ∧ x 0 = x 1 := h 3
  have h₄ : x 4 ≠ x 0 → x 0 = x 1 ∧ x 1 = x 2 := h 4
  left
  intro i
  clear h
  by_cases e : x 0 = x 1 <;> by_cases f : x 1 = x 2 <;> fin_cases i <;> simp only <;> grind

#print axioms short_run

/- Shape of the two transitions allowed by twelve rim corners. -/
omit [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V] in
theorem transitions (x : Fin 5 → V) (q : Fin 5 → ℕ) (total : (∑ i, q i) ≤ 12)
    (lo : ∀ i, 2 ≤ q i) (cost : ∀ i, x i ≠ x (i+1) → 3 ≤ q (i+1))
    (join : ∀ i, x i ≠ x (i+1) → q (i+1) ≤ 3 → M.Adj (x i) (x (i+1)))
    (a : Fin 5) (first : x a ≠ x (a+1))
    (next : x (a+1) ≠ x (a+2) ∨ x (a+2) ≠ x (a+3)) :
    M.Adj (x a) (x (a+1)) ∧ x (a+3) = x a ∧ x (a+4) = x a ∧
      (x (a+2) = x a ∨ x (a+2) = x (a+1)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft a) q] at total
  simp only [Fin.sum_univ_succ,Equiv.coe_addLeft,add_zero] at total
  have h₀ := lo a
  have h₁ := cost a first
  have h₂ := lo (a+2)
  have h₃ := lo (a+3)
  have h₄ := lo (a+4)
  have c₂ : x (a+1) ≠ x (a+2) → 3 ≤ q (a+2) := by
    simpa only [add_assoc,show (1:Fin 5)+1=2 by decide] using cost (a+1)
  have c₃ : x (a+2) ≠ x (a+3) → 3 ≤ q (a+3) := by
    simpa only [add_assoc,show (2:Fin 5)+1=3 by decide] using cost (a+2)
  have c₄ : x (a+3) ≠ x (a+4) → 3 ≤ q (a+4) := by
    simpa only [add_assoc,show (3:Fin 5)+1=4 by decide] using cost (a+3)
  have c₀ : x (a+4) ≠ x a → 3 ≤ q a := by
    simpa only [add_assoc,show (4:Fin 5)+1=0 by decide,add_zero] using cost (a+4)
  change q a + (q (a+1) + (q (a+2) + (q (a+3) + (q (a+4) + 0)))) ≤ 12 at total
  have extra : 3 ≤ q (a+2) ∨ 3 ≤ q (a+3) := next.imp c₂ c₃
  have k₀ : x (a+4) = x a := by by_contra h; have := c₀ h; omega
  have k₄ : x (a+3) = x a := by
    rw [← k₀]
    by_contra h
    have := c₄ h
    omega
  refine ⟨join a first (by omega),k₄,k₀,?_⟩
  by_contra! h
  have := c₃ (by rw [k₄]; exact h.1)
  have := c₂ h.2.symm
  omega

#print axioms transitions

theorem ring_triangle (H : L.Tight) {v a b c : V} (ha : M.Adj v a)
    (hb : M.Adj v b) (hc : M.Adj v c)
    (ab : M.Adj a b) (bc : M.Adj b c) (ca : M.Adj c a) : False := by
  let X : Finset V := {a,b,c}
  have hs : X ⊆ neighbors M v := by
    intro x hx
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_neighbors]
    grind
  have hsize : (X.card:ℤ) < L.defect v + 6 := by
    have := L.defect_lower H v
    have : X.card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨x,hx,h⟩ := link_leaf H (by simp [X] : X.Nonempty) hs hsize
  simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ne_adj bc (h _ (by simp [X]) _ (by simp [X]) ab (M.adj_symm ca))
  · exact ne_adj ca (h _ (by simp [X]) _ (by simp [X]) bc (M.adj_symm ab))
  · exact ne_adj ab (h _ (by simp [X]) _ (by simp [X]) ca (M.adj_symm bc))

#print axioms ring_triangle

theorem ring_five (H : L.Tight) {v a b c d e : V} (ha : M.Adj v a)
    (hb : M.Adj v b) (hc : M.Adj v c) (hd : M.Adj v d) (he : M.Adj v e)
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e) (ea : M.Adj e a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (da : d ≠ a) (eb : e ≠ b) :
    L.defect v = -1 ∧ neighbors M v = {a,b,c,d,e} := by
  let X : Finset V := {a,b,c,d,e}
  have hs : X ⊆ neighbors M v := by
    intro x hx
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_neighbors]
    grind
  have card : X.card = 5 := by
    simp [X,ne_adj ab,ne_adj bc,ne_adj cd,ne_adj de,(ne_adj ea).symm,ac,bd,ce,da.symm,eb.symm]
  obtain ⟨_,h₁,h₂⟩ := closed_link H (by simp [X] : X.Nonempty) hs (by
    intro x hx
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨e,by simp [X],b,by simp [X],M.adj_symm ea,ab,eb⟩
    · exact ⟨a,by simp [X],c,by simp [X],M.adj_symm ab,bc,ac⟩
    · exact ⟨b,by simp [X],d,by simp [X],M.adj_symm bc,cd,bd⟩
    · exact ⟨c,by simp [X],e,by simp [X],M.adj_symm cd,de,ce⟩
    · exact ⟨d,by simp [X],a,by simp [X],M.adj_symm de,ea,da⟩)
  rw [card] at h₂
  exact ⟨by omega,h₁⟩

#print axioms ring_five

def FiveRimBound (M : Mesh V T I W) : Prop :=
  ∀ (p : Fin 5 → V), Function.Injective p →
    (∀ i j, M.Adj (p i) (p j) ↔ i+1 = j ∨ j+1 = i) →
    ∃ (x : Fin 5 → V) (q : Fin 5 → ℕ), (∑ i, q i) ≤ 12 ∧
      (∀ i, M.Adj (p i) (x i) ∧ M.Adj (p (i+1)) (x i) ∧ ∀ j, x i ≠ p j) ∧
      (∀ i, 2 ≤ q i) ∧ (∀ i, x i ≠ x (i+1) → 3 ≤ q (i+1)) ∧
      (∀ i, x i ≠ x (i+1) → q (i+1) ≤ 3 → M.Adj (x i) (x (i+1)))

theorem pentagon_shape (H : L.Tight) (bound : FiveRimBound M) : PentagonShape L := by
  intro p labels adj
  obtain ⟨x,q,total,hx,lo,cost,join⟩ := bound p labels.inj adj
  have rim (i : Fin 5) : M.Adj (p i) (p (i+1)) := (adj i _).mpr (.inl rfl)
  rcases short_run x with same|⟨a,first,next⟩
  · left
    have ha (i : Fin 5) : M.Adj (x 0) (p i) := same i ▸ M.adj_symm (hx i).1
    refine ⟨x 0,?_,ha⟩
    exact (ring_five H (ha 0) (ha 1) (ha 2) (ha 3) (ha 4)
      (rim 0) (rim 1) (rim 2) (rim 3) (rim 4) (labels.inj.ne (by decide))
      (labels.inj.ne (by decide)) (labels.inj.ne (by decide)) (labels.inj.ne (by decide))
      (labels.inj.ne (by decide))).1
  right
  obtain ⟨join',h₃,h₄,h₂⟩ := transitions x q total lo cost join a first next
  let r := fun i : Fin 5 => p (a+i)
  let y := fun i : Fin 5 => x (a+i)
  have piece (i : Fin 5) : M.Adj (y i) (r i) ∧ M.Adj (y i) (r (i+1)) := by
    unfold r y
    rw [← add_assoc]
    exact ⟨M.adj_symm (hx _).1,M.adj_symm (hx _).2.1⟩
  have edge (i : Fin 5) : M.Adj (r i) (r (i+1)) := by
    unfold r
    rw [← add_assoc]
    exact rim _
  have inj : Function.Injective r := fun _ _ h => add_left_cancel (labels.inj h)
  have dis (i j : Fin 5) : y i ≠ r j := (hx _).2.2 _
  let A := y 1
  let B := y 0
  have ba : M.Adj B A := by simpa [B,A,y] using join'
  have b₃ : y 3 = B := by simpa [B,y] using h₃
  have b₄ : y 4 = B := by simpa [B,y] using h₄
  have b₁ : M.Adj B (r 1) := (piece 0).2
  have a₁ : M.Adj A (r 1) := (piece 1).1
  have a₂ : M.Adj A (r 2) := (piece 1).2
  have a' : y 2 = A := by
    rcases h₂ with h|h
    · have b₂ : y 2 = B := by simpa [B,y] using h
      have b₂' : M.Adj B (r 2) := b₂ ▸ (piece 2).1
      exact (ring_triangle H a₁ a₂ (M.adj_symm ba) (edge 1) (M.adj_symm b₂') b₁).elim
    · exact h
  have a₃ : M.Adj A (r 3) := a' ▸ (piece 2).2
  have b₃' : M.Adj B (r 3) := b₃ ▸ (piece 3).1
  have b₄' : M.Adj B (r 4) := b₄ ▸ (piece 4).1
  have b₀ : M.Adj B (r 0) := (piece 0).1
  obtain ⟨ha,hna⟩ := center_degree H (edge 1) (edge 2) (M.adj_symm b₃') b₁
    (inj.ne (by decide)) (dis 0 2).symm a₁ a₂ a₃ (M.adj_symm ba)
  obtain ⟨hb,hnb⟩ := ring_five H b₃' b₄' b₀ b₁ ba (edge 3) (edge 4) (edge 0)
    (M.adj_symm a₁) a₃ (inj.ne (by decide)) (inj.ne (by decide))
    (dis 1 0).symm (inj.ne (by decide)) (dis 1 4)
  have pos (i : Fin 5) : 0 < L.defect (r i) := labels.pos _
  refine ⟨A,B,ha,hb,?_,M.adj_symm ba,?_,?_⟩
  · intro hw
    have n := (link_card H A).1 hw
    have sd (i : Fin 5) : r i ≠ B := (dis 0 i).symm
    rw [hna] at n
    simp [inj.eq_iff,sd] at n
    omega
  · intro v hv hn
    have hm := mem_neighbors.mpr hv
    rw [hna] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|h
    · exact pos _
    · exact pos _
    · exact pos _
    · contradiction
  · intro v hv hn
    have hm := mem_neighbors.mpr hv
    rw [hnb] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|h
    · exact pos _
    · exact pos _
    · exact pos _
    · exact pos _
    · contradiction

#print axioms pentagon_shape

end
end ErdosOlerCore.HighDefect
