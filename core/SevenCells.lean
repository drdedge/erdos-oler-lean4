import OrientedCells
import Seven
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

/-- At seven lattice vacancies and six elementary faces the wheel
is forced. In particular all occupied elementary faces share a site. -/
theorem seven_cells {V : Finset (ℕ × ℕ)} {A : Finset (ℕ × ℕ × Bool)}
    (hv : V.card ≤ 7) (ha : ∀ t ∈ A, cell t.1 t.2.1 t.2.2 ⊆ V)
    (hc : 6 ≤ A.card) : ∃ p, ∀ t ∈ A, p ∈ cell t.1 t.2.1 t.2.2 := by
  obtain ⟨P,hu⟩ := oriented_center hv ha hc true
  obtain ⟨Q,hd⟩ := oriented_center hv ha hc false
  exact common_seven hv ha hc P Q hu hd
#print axioms seven_cells
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
