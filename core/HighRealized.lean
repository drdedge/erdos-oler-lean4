import RimSites
import FourGeometry
import MeshAssembly

/-! The high-excess bound on an actual realized mesh. -/
namespace ErdosOlerCore.HighDefect
open Delaunay

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

theorem cyclic_bound (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (pair : PairLower L) (triple : TripleLower L) : posExcess L.defect ≤ 4 := by
  have pent : FiveRimBound M := fun p hin hadj =>
    rim_sites H cycle (k:=5) (by decide) p hin hadj
  exact high_bound H (quad_centers H cycle) pent pair.disjoint triple

#print axioms cyclic_bound
end ErdosOlerCore.HighDefect

namespace ErdosOlerCore.Delaunay
open HighDefect
variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Realized.high_bound (R : Realized z K listed A B M L)
    (pair : PairLower L) (triple : TripleLower L) : posExcess L.defect ≤ 4 :=
  cyclic_bound R.tight R.cycle pair triple

#print axioms Realized.high_bound

end ErdosOlerCore.Delaunay
