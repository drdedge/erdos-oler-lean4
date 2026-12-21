import Mathlib
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

def cell (i j : ℕ) (up : Bool) : Finset (ℕ × ℕ) :=
  if up then {(i,j),(i+1,j),(i,j+1)} else {(i+1,j+1),(i+1,j),(i,j+1)}

theorem cell_bound {i j a b n : ℕ} {up : Bool}
    (bound : i+j+1+(if up then 0 else 1) ≤ n) (h : (a,b) ∈ cell i j up) : a+b ≤ n := by
  cases up <;> simp [cell] at h bound <;> omega
#print axioms cell_bound

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
