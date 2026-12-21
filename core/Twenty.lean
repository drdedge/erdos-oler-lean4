import Mathlib

/-! Coordinate differences alone no longer exclude twenty points.
The unscaled barycentric side is 515. Divide by 103 to make the side five. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

theorem twenty_projection_obstruction :
    ∃ p : Fin 20 → ℕ × ℕ × ℕ,
      (∀ i, (p i).1 + (p i).2.1 + (p i).2.2 = 515) ∧
      p 0 = (0,0,515) ∧ p 4 = (0,515,0) ∧ p 12 = (515,0,0) ∧
      (∀ i j, i ≠ j →
        103 < Nat.dist (p i).1 (p j).1 ∨
        103 < Nat.dist (p i).2.1 (p j).2.1 ∨
        103 < Nat.dist (p i).2.2 (p j).2.2) ∧
      Nat.dist (p 1).1 (p 2).1 ^ 2 + Nat.dist (p 1).2.1 (p 2).2.1 ^ 2 +
        Nat.dist (p 1).2.2 (p 2).2.2 ^ 2 < 2 * 103^2 := by
  refine ⟨![(0,0,515),
     (1,169,345),
     (65,209,241),
     (1,313,201),
     (0,515,0),
     (145,1,369),
     (105,105,305),
     (113,401,1),
     (249,1,265),
     (225,289,1),
     (377,1,137),
     (337,177,1),
     (515,0,0),
     (41,65,409),
     (9,409,97),
     (169,145,201),
     (121,297,97),
     (273,81,161),
     (233,185,97),
     (409,73,33)], ?_⟩
  decide +kernel

#print axioms twenty_projection_obstruction
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
