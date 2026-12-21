import SixGeometry
import PositiveGraph

/-! The five-unit cases of Lemma 7.3, using the physical mesh. -/

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

inductive FiveLabels (L : Walls M) : Prop where
  | path (p : Fin 5 → V) (labels : Walls.Labels L 5 false p)
      (adj : ∀ i j, M.Adj (p i) (p j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val)
  | cycle (p : Fin 5 → V) (labels : Walls.Labels L 5 false p)
      (adj : ∀ i j, M.Adj (p i) (p j) ↔ i+1 = j ∨ j+1 = i)
  | square (p : Fin 5 → V) (labels : Walls.Labels L 5 false p)
      (rim : ∀ i : Fin 4, M.Adj (p i.castSucc) (p (i+1).castSucc))
      (leaf : ∀ i : Fin 4, M.Adj (p 4) (p i.castSucc) → i = 0)
  | double (p : Fin 4 → V) (labels : Walls.Labels L 4 true p)
      (rim : ∀ i, M.Adj (p i) (p (i+1)))

end
end ErdosOlerCore.HighDefect
