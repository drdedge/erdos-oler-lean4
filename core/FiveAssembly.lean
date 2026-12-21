import SixAssembly
import FiveGeometry

namespace ErdosOlerCore.HighDefect
open Delaunay Delaunay.Walls
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} (H : L.Tight)

include H in
theorem five_labeled (hp : posExcess L.defect = 5) (C : SquareCenters L) :
    FiveLabels L := by
  have sq (D : List (Fin 5 × Fin 5)) (h : Pattern L false D)
      (hr : ∀ i : Fin 4, linked D i.castSucc (i+1).castSucc = true)
      (hl : ∀ i : Fin 4, linked D 4 i.castSucc = true → i = 0) :
      FiveLabels L := by
    obtain ⟨p,lab,adj⟩ := h
    exact .square p lab (fun i => (adj _ _).mpr (hr i)) fun i hi => hl i ((adj _ _).mp hi)
  rcases five_shapes H hp (C.noBiclique H) with h|h|h|h|h
  · obtain ⟨p,lab,adj⟩ := h
    have he : ∀ i j, linked p₅ i j = true ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by decide
    exact .path p lab fun i j => (adj i j).trans (he i j)
  · obtain ⟨p,lab,adj⟩ := h
    have he : ∀ i j, linked c₅ i j = true ↔ i+1 = j ∨ j+1 = i := by decide
    exact .cycle p lab fun i j => (adj i j).trans (he i j)
  · exact sq _ h (by decide) (by decide)
  · exact sq _ h (by decide) (by decide)
  · obtain ⟨p,lab,adj⟩ := h
    have hr : ∀ i, linked c₄ i (i+1) = true := by decide
    exact .double p lab fun i => (adj _ _).mpr (hr i)

#print axioms five_labeled

end
end ErdosOlerCore.HighDefect
