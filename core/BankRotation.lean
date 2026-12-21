import BankMass
import RootClassification

/-! Prescribe one sixth-turn on every oriented edge of a chain. Its
boundary cancels the unique pair of opposite unit defects. -/
namespace ErdosOlerCore.Delaunay.Mesh.Seam.Chain
noncomputable section
open scoped Classical
variable {V T I W N : Type*} {M : Mesh V T I W} {L : Walls M}
  {C : Cut M} {u : W → Eis} [Fintype N] (S : Chain C N)

def sign (k : Bool) : Sixth := if k then -1 else 1

def jump (S : Chain C N) : Edge I W → Sixth :=
  ∑ i, Pi.single (S.side i).1 (sign (S.side i).2)

theorem jump_on (i : N) : S.jump (S.side i).1 = sign (S.side i).2 := by
  rw [jump,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  intro k _ ne
  exact Pi.single_eq_of_ne (S.distinct.ne ne.symm) _

#print axioms jump_on

theorem jump_off (e : Edge I W) (he : e ∉ C.edges) : S.jump e = 0 := by
  have h (i : N) : e ≠ (S.side i).1 := by
    rw [S.cover] at he
    exact fun h => he ⟨i,h.symm⟩
  simp [jump,Finset.sum_apply,h]

#print axioms jump_off

variable [DecidableEq V] [Fintype I] [Fintype W]

theorem jump_div : M.divMap S.jump =
    ∑ i, flow (M.origin (S.side i)) (M.target (S.side i)) (1 : Sixth) := by
  rw [jump,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.one_edge]
  rcases S.side i with ⟨e,k⟩
  cases k
  · rfl
  · simp only [origin,target,sign,flow,ite_true,Pi.single_neg]
    abel

#print axioms jump_div

end
end ErdosOlerCore.Delaunay.Mesh.Seam.Chain
