import RootPattern

/-!
# The degree-eight and degree-nine cases on the original mesh

The assumptions on the cut concern the combinatorial arrangement of
the spokes. The sector calculation also locates both degree-five
neighbors in the surviving degree-eight case.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
open DefectClassification
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
  {C : Cut M} {u : W → Eis}

variable [Fintype W] [Fintype T]

/-- The developed exterior encloses two more elementary triangles
than the disk has faces. -/
def VacancyWalk (L : Walls M) (u : W → Eis) : Prop :=
  BoundaryWalk L u ∧ M.exteriorArea u - (Fintype.card T : ℤ) = 2

namespace Cut.Pattern
variable [Fintype V] [DecidableEq V] (P : Pattern C L)

include P in
omit [Fintype W] in
theorem spans (hr : L.defect C.root = posExcess L.defect) : C.Spans L := by
  intro v hv
  by_cases he : v = C.root
  · subst v
    exact fun _ h _ => h
  have hn : L.defect v < 0 := by
    have hu : ∑ i ∈ ({C.root,v} : Finset V), max (L.defect i) 0 ≤ posExcess L.defect :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _)
    rw [Finset.sum_pair (Ne.symm he)] at hu
    omega
  have hm : v ∈ P.spokes.map Spoke.terminal := by
    rw [← List.mem_toFinset,P.terminals]
    simp [hn]
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  let i := a.path.getLast (by simp [Spoke.path])
  have hi : i ∈ P.banks.route := by
    rw [P.eq]
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_append_left _ (List.getLast_mem _)⟩
  have h := (P.banks.covers i).mp hi
  change C.Covers (M.target i)
  unfold target
  split
  · exact C.first h
  · exact C.last h

#print axioms spans

variable [Fintype I]

theorem classify (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (walk : VacancyWalk L u) (hr : L.defect C.root = posExcess L.defect)
    (hp : posExcess L.defect ≤ 3) :
    L.defect C.root = 2 ∧ P.spokes.length = 2 ∧
    (∀ a ∈ P.spokes, a.UnitSpoke) ∧
    ∀ v, L.defect v < 0 → L.defect v = -1 ∧ M.Adj C.root v := by
  obtain ⟨D⟩ := C.develop H cycle (P.spans hr) walk.1
  obtain ⟨closed,area⟩ := P.banks.identities D walk.1 P.chain
  rw [← P.steps D walk.1] at closed area
  obtain ⟨mass,unit,a,b,eq,_,_⟩ :=
    single_root closed (area.trans walk.2) ((P.mass D walk.1 H).trans_le hp)
      (P.order.read D walk.1)
  rw [P.mass D walk.1 H] at mass
  have len := congrArg List.length eq
  rw [legs,List.length_map] at len
  have hs (e : Spoke C L) (he : e ∈ P.spokes) : e.UnitSpoke :=
    (e.unit_iff D walk.1).mp (unit _ (List.mem_map_of_mem he))
  refine ⟨hr.trans mass,len,hs,?_⟩
  intro v hv
  have hm : v ∈ P.spokes.map Spoke.terminal := by
    rw [← List.mem_toFinset,P.terminals]
    simp [hv]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨h1,h2⟩ := hs e he
  constructor
  · have h := P.deficit e he
    rw [Spoke.cost,h2] at h
    norm_num at h
    omega
  · have h := M.bank_adj e.first
    rw [P.base _ he] at h
    simpa [Spoke.terminal,Spoke.path,h1] using h

#print axioms classify

end Cut.Pattern

end
end ErdosOlerCore.Delaunay.Mesh
