import RootClassification
import BoundaryHeading

/-! Vacancy walks for the triangle and rhombus. -/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
open HighDefect.FlipDeficit

variable {V T I W : Type} [Fintype V] [DecidableEq V] [Fintype T] [Fintype I]

theorem vacancy_walk [Fintype W] {M : Mesh V T I W} {L : Walls M} (H : L.Tight)
    (p : W → Eis × Eis) (step : ∀ i, (p (M.s i)).1 = (p i).2)
    (hd : BoundaryWalk L (fun i => (p i).1))
    (ha : ∑ i, det p i = 2 * (Fintype.card V : ℤ) - Fintype.card W) :
    VacancyWalk L (fun i => (p i).1) := by
  have h := (L.counts H.turns H.surplus).1
  refine ⟨hd,?_⟩
  rw [exteriorArea]
  simp_rw [step]
  change (∑ i, det p i) - _ = _
  rw [ha]
  omega

#print axioms vacancy_walk

variable {k : ℕ} [NeZero (k-1)]

theorem triangle_walk {M : Mesh V T I (Fin 3 × Fin (k-1))} {L : Walls M}
    (H : L.Tight) (hk : 4 ≤ k) (hm : Fintype.card V = k*(k+1)/2-1)
    (hs : M.s = panelSucc 3 (k-1))
    (ht : ∀ i, L.t (M.w i) = if i.2 = 0 then 1 else 3)
    :
    VacancyWalk L (fun i => (tri (k-1) i).1) := by
  refine vacancy_walk H (tri (k-1)) (fun i => by rw [hs,tri_next])
    (tri_boundary hs ht) ?_
  rw [tri_det]
  simpa only [Fintype.card_fin] using triangle_area k _ hk hm

#print axioms triangle_walk

theorem rhombus_walk {M : Mesh V T I (Fin 4 × Fin (k-1))} {L : Walls M}
    (H : L.Tight) (hk : 4 ≤ k) (hm : Fintype.card V + 1 = k^2)
    (hs : M.s = panelSucc 4 (k-1))
    (ht : ∀ i, L.t (M.w i) = if i.2 = 0 then rhoN i.1 else 3)
    :
    VacancyWalk L (fun i => (rhoShift (k-1) i).1) := by
  exact vacancy_walk H (rhoShift (k-1)) (fun i => by rw [hs,rho_next])
    (rho_boundary hs ht) (rhoShift_area k hk hm)

#print axioms rhombus_walk
end
end ErdosOlerCore.Delaunay.Mesh
