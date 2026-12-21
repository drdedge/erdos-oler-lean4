import FourGeometry

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- A single critical flip, retaining the original incidence witnesses. -/
structure Move (L : Walls M) where
  a : V
  b : V
  x : V
  y : V
  edge : M.Opposite a b x y
  pa : 0 < L.defect a
  pb : 0 < L.defect b
  nx : L.defect x < 0
  ny : L.defect y < 0

namespace Move
variable (F : Move L)

def d (v : V) : ℤ := L.defect v - hit F.a F.b v + hit F.x F.y v

def Adj (u v : V) : Prop :=
  (M.Adj u v ∧ ¬same u v F.a F.b) ∨ same u v F.x F.y

omit [Fintype V] [Fintype I] [Fintype W] in
theorem of_cr {a b : V} (pa : 0 < L.defect a) (pb : 0 < L.defect b)
    (cr : Cr L a b) : ∃ F : Move L, F.a = a ∧ F.b = b := by
  obtain ⟨x,y,o,hx,hy⟩ := cr
  exact ⟨⟨a,b,x,y,o,pa,pb,hx,hy⟩,rfl,rfl⟩

#print axioms of_cr

omit [Fintype V] [Fintype I] [Fintype W] in
theorem original : M.Adj F.a F.b := by
  obtain ⟨i,h,_⟩ := F.edge
  exact ⟨M.left i,h⟩

#print axioms original

theorem diagonal (H : L.Tight) : ¬ M.Adj F.x F.y := by
  obtain ⟨_,xa,xb,ya,yb⟩ := opposite_incidence F.edge
  intro xy
  exact ring_triangle H F.original (M.adj_symm xa) (M.adj_symm ya)
    (M.adj_symm xb) xy yb

#print axioms diagonal

omit [Fintype V] [Fintype I] [Fintype W] in
theorem simple (u : V) : ¬F.Adj u u := by
  have := M.adj_irrefl u
  have := (opposite_incidence F.edge).1
  unfold Adj same
  grind

#print axioms simple

omit [Fintype V] [Fintype I] [Fintype W] in
theorem losses (v : V) :
    max (F.d v) 0 = max (L.defect v) 0 - hit F.a F.b v ∧
    max (-F.d v) 0 = max (-L.defect v) 0 - hit F.x F.y v := by
  have pa := F.pa
  have pb := F.pb
  have nx := F.nx
  have ny := F.ny
  unfold d hit
  split_ifs <;> grind

#print axioms losses

omit [Fintype V] [Fintype I] [Fintype W] in
theorem neg {v : V} (h : F.d v < 0) : L.defect v < 0 := by
  have := (F.losses v).2
  unfold hit at this
  split at this <;> omega

#print axioms neg

omit [Fintype V] [Fintype I] [Fintype W] in
theorem survive {u v : V} (h : F.d v < 0) (adj : M.Adj u v) : F.Adj u v := by
  have := F.neg h
  have := F.pa
  have := F.pb
  exact .inl ⟨adj,by unfold same; grind⟩

#print axioms survive

omit [Fintype T] [Fintype I] [Fintype W] in
theorem hit_sum (a b : V) (h : a ≠ b) (w : V → ℤ) :
    ∑ v, w v * hit a b v = w a + w b := by
  have he (v : V) : w v * hit a b v =
      (if v = a then w v else 0) + (if v = b then w v else 0) := by
    unfold hit
    split_ifs <;> simp_all
  simp [he,Finset.sum_add_distrib]

#print axioms hit_sum

omit [Fintype I] [Fintype W] in
theorem mass (hp : posExcess L.defect = 4) : posExcess F.d = 2 := by
  have hn := hit_sum _ _ (ne_adj F.original) (fun _ => 1)
  simp only [one_mul] at hn
  unfold posExcess at hp ⊢
  simp_rw [fun v => (F.losses v).1]
  rw [Finset.sum_sub_distrib,hp,hn]
  norm_num

#print axioms mass

omit [Fintype I] [Fintype W] in
theorem score (w : V → ℤ) :
    (∑ v, w v * L.defect v) = (∑ v, w v * F.d v) + w F.a + w F.b - w F.x - w F.y := by
  simp only [d,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hit_sum _ _ (ne_adj F.original),hit_sum _ _ (opposite_incidence F.edge).1]
  ring

#print axioms score

theorem balanced (H : L.Tight) : ∑ v, F.d v = 0 := by
  have := F.score (fun _ => 1)
  simp only [one_mul,L.zero_sum H] at this
  omega

#print axioms balanced

def Touch : Prop := ∃ u v, 0 < F.d u ∧ F.d v < 0 ∧ F.Adj u v

/-- The separation conclusion required of the two defects after the
flip in the absence of a positive-negative edge (Lemma 6.3). -/
def Separated : Prop := ¬F.Touch →
  (∀ u v, 0 < F.d u → 0 < F.d v → ¬F.Adj u v) ∧
  ∀ j k z, F.d j < 0 → F.d k < 0 → j ≠ k → F.Adj z j → ¬F.Adj z k

omit [Fintype V] [Fintype I] [Fintype W] in
theorem gains (v : V) (hv : L.defect v < 0) (hp : 0 ≤ F.d v) :
    L.defect v = -1 ∧ (v = F.x ∨ v = F.y) := by
  have := (F.losses v).2
  unfold hit at this
  split at this <;> grind

#print axioms gains

/-- Two distinct negatives in the reduced complex must see a
positive site. The signed test itself uses original physical faces. -/
theorem touch (H : L.Tight) (sep : F.Separated)
    {u v j k : V} (hu : 0 < F.d u) (hv : 0 < F.d v) (hj : F.d j < 0)
    (hk : F.d k < 0) (uv : u ≠ v) (jk : j ≠ k)
    (old : ¬ M.Adj u v) : F.Touch := by
  by_contra h
  have pos (w : V) (hw : 0 < F.d w) : 0 < L.defect w := by
    have := (F.losses w).1
    unfold hit at this
    split at this <;> omega
  have nja := F.neg hj
  have nka := F.neg hk
  have m := pos u hu
  have n := pos v hv
  have bound : (∑ z ∈ ({u,v} : Finset V), L.defect z) -
      (∑ z ∈ ({j,k} : Finset V), L.defect z) ≤ 3 := by
    apply L.independent_negative H
    · intro x hx y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact M.adj_irrefl _
      · exact old
      · exact fun e => old (M.adj_symm e)
      · exact M.adj_irrefl _
    · intro x hx y hy e
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hp : 0 < F.d x := by grind
      have hn : F.d y < 0 := by grind
      exact h ⟨x,y,hp,hn,F.survive hn e⟩
    · intro i hi hi'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hi'
      have h₁ : F.d (M.p (M.left i)) < 0 := by grind
      have h₂ : F.d (M.p (M.right i)) < 0 := by grind
      have hr := M.adj_dst (M.right i)
      rw [M.dst_right] at hr
      exact (sep h).2 _ _ _ h₁ h₂ (M.opposite_ne i)
        (F.survive h₁ (M.adj_symm (M.adj_src (M.left i)))) (F.survive h₂ (M.adj_symm hr))
  rw [Finset.sum_pair uv,Finset.sum_pair jk] at bound
  omega

#print axioms touch

end Move
end
end ErdosOlerCore.HighDefect
