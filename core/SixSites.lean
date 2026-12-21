import VacancyFaces
import SmallCells
import Residual

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

/-- Nonempty off-grid sets need at least six sites. -/
theorem LimitTest.six_sites (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (hn : (islands X Y).Nonempty) :
    6 ≤ (islands X Y).card := by
  obtain ⟨A,hA,ha,_⟩ := Z.face_family
  have hV := Z.vacancy_bound hm
  by_contra! he
  have hn' : A.Nonempty := card_pos.mp (hA.symm ▸ card_pos.mpr hn)
  have := small_cells (V := vacancies n X Y) (by omega) ha hn'
  omega
#print axioms LimitTest.six_sites
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
