import MeshHeading

/-! Flows routed entirely along the cut. No acyclicity or simple-path
assumption is needed for constructing a development. -/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section

variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
  {A : Type*} [AddCommGroup A]

def Route (M : Mesh V T I W) (C : Set (Edge I W)) (o v : V) : Prop :=
  ∀ P : V → Prop, P o → (∀ e ∈ C, P (M.ends e).1 ↔ P (M.ends e).2) → P v

structure Cut (M : Mesh V T I W) where
  edges : Set (Edge I W)
  root : V
  connected : ∀ e ∈ edges, M.Route edges root (M.ends e).1

namespace Cut
variable (C : Cut M)

def Covers (C : Cut M) (v : V) := M.Route C.edges C.root v

theorem first {e} (h : e ∈ C.edges) : C.Covers (M.ends e).1 := C.connected e h

#print axioms first

theorem last {e} (h : e ∈ C.edges) : C.Covers (M.ends e).2 :=
  fun P ho step => (step e h).mp (C.first h P ho step)

#print axioms last

variable [DecidableEq V] [Fintype I] [Fintype W]

theorem carry {v : V} (hv : C.Covers v) (a : A) :
    ∃ f, M.divMap f = flow v C.root a ∧ ∀ e ∉ C.edges, f e = 0 := by
  classical
  refine hv (fun z => ∃ f, M.divMap f = flow z C.root a ∧ ∀ e ∉ C.edges, f e = 0)
    ⟨0,by simp [flow],by simp⟩ ?_
  intro e he
  constructor
  · rintro ⟨f,hf,hz⟩
    refine ⟨f - Pi.single e a,?_,?_⟩
    · rw [map_sub,hf,M.one_edge]
      unfold flow
      abel
    · intro k hk
      have h : k ≠ e := by rintro rfl; contradiction
      simp [hz k hk,h]
  · rintro ⟨f,hf,hz⟩
    refine ⟨f + Pi.single e a,?_,?_⟩
    · rw [map_add,hf,M.one_edge]
      unfold flow
      abel
    · intro k hk
      have h : k ≠ e := by rintro rfl; contradiction
      simp [hz k hk,h]

#print axioms carry

variable [Fintype V]

theorem prescribe (x : V → A) (hx : ∑ v, x v = 0)
    (hs : ∀ v, x v ≠ 0 → C.Covers v) :
    ∃ f, M.divMap f = x ∧ ∀ e ∉ C.edges, f e = 0 := by
  have h (v : V) : ∃ f, M.divMap f = flow v C.root (x v) ∧ ∀ e ∉ C.edges, f e = 0 := by
    by_cases he : x v = 0
    · exact ⟨0,by simp [flow,he],by simp⟩
    exact C.carry (hs v he) (x v)
  choose g hg hz using h
  refine ⟨∑ v, g v,?_,?_⟩
  · rw [map_sum]
    simp_rw [hg,flow]
    funext v
    simp only [Finset.sum_apply,Pi.sub_apply,Finset.sum_sub_distrib,Finset.sum_pi_single,
      Finset.mem_univ,ite_true]
    by_cases e : v = C.root <;> simp [e,hx]
  · intro e he
    simp [Finset.sum_apply,fun v => hz v e he]

#print axioms prescribe

variable [Fintype T]

def Spans (C : Cut M) (L : Walls M) := ∀ v, L.defect v ≠ 0 → C.Covers v

theorem orient_cut (H : L.Tight) (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k)
    (hC : C.Spans L) (d : W → Sixth)
    (hd : ∀ i, d i - d (M.s.symm i) = 3 - (L.t (M.w i) : Sixth)) :
    ∃ b : T → Sixth,
      (∀ i, Sum.inl i ∉ C.edges → heading b (M.left i) - heading b (M.right i) = 3) ∧
      (∀ i, Sum.inr i ∉ C.edges → heading b (M.link i) = d i) := by
  have hz : ∑ v, -(L.defect v : Sixth) = 0 := by
    rw [Finset.sum_neg_distrib,← Int.cast_sum,L.zero_sum H,Int.cast_zero,neg_zero]
  obtain ⟨j,hj,hk⟩ := C.prescribe _ hz (by
    intro v hv
    exact hC v (by intro e; simp [e] at hv))
  obtain ⟨b,hb⟩ := orient H cycle C.root d j hd (fun v => congrFun hj v)
  refine ⟨b,fun i h => ?_,fun i h => ?_⟩
  · rw [hb.1,hk _ h,zero_add]
  · rw [hb.2,hk _ h,zero_add]

#print axioms orient_cut

omit [Fintype T] in
theorem total_div (M : Mesh V T I W) (f : Edge I W → A) : ∑ v, M.divMap f v = 0 := by
  simp_rw [M.div_apply]
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

#print axioms total_div

/-- Vanishing divergence off the cut suffices to solve all uncut
edge equations. Values on cut edges are free. -/
theorem extend_eis (H : L.Tight) (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k)
    (f : Edge I W → Eis) (hf : ∀ v, M.divMap f v ≠ 0 → C.Covers v) :
    ∃ b, ∀ e ∉ C.edges, M.faceMap b e = f e := by
  obtain ⟨g,hg,hz⟩ := C.prescribe _ (total_div M f) hf
  obtain ⟨b,hb⟩ := fill_eis H cycle C.root (f - g) (by rw [map_sub,hg,sub_self])
  exact ⟨b,fun e he => by rw [hb,Pi.sub_apply,hz e he,sub_zero]⟩

#print axioms extend_eis

end Cut
end
end ErdosOlerCore.Delaunay.Mesh
