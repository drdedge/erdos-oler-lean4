import GridCount
import LatticeMap

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

/-- A limiting obstruction contains a point outside the triangular grid. -/
theorem LimitTest.off_grid (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (p q r : Fin m)
    (pins : p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧ r ∈ g.2.1 ∧ r ∈ g.2.2.1) :
    ∃ u, ∀ i j : ℕ, i+j ≤ n →
      X u ≠ (i:ℝ)+j/2 ∨ Y u ≠ Real.sqrt 3*j/2 := by
  by_contra! h
  let P := fun (u : Fin m) (i j : ℕ) =>
    X u = (i:ℝ)+j/2 ∧ Y u = Real.sqrt 3*j/2
  have unique : ∀ u v i j, P u i j → P v i j → u = v := by
    intro u v i j hu hv
    by_contra ne
    have hs := Z.sep u v ne
    rw [hu.1,hu.2,hv.1,hv.2] at hs
    norm_num at hs
  obtain ⟨a,b,hab,f,site,onto⟩ := one_vacancy hm p P h unique
  exact Z.noGrid f site p q r pins onto hab
#print axioms LimitTest.off_grid
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
