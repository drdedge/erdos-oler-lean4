import Reduction
import Oler

/-! Specialize the public LeftToSolve proof of the Folkman–Graham triangle
bound to the inset of a packing. See the replay script for source hashes. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

theorem inset_oler : H2 := by
  intro m hm a ha hp
  dsimp only
  have hr := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have ha0 : 0 ≤ a := by linarith
  have hl : 0 ≤ a / 2 - Real.sqrt 3 := by linarith
  by_cases hm3 : 3 ≤ m
  · obtain ⟨ha', p, hmem, hsep⟩ := OlerProof.packs_shrink (by omega : 2 ≤ m) ha0 hp
    have hL : 0 < (a - 2 * Real.sqrt 3) / 2 := by linarith
    have h := OlerProof.folkman_graham_triangle hm3 hL p
      (fun i => (OlerProof.mem_eqTriangle_iff hL.le _).mp (hmem i)) hsep
    linarith
  · interval_cases m
    · norm_num
      nlinarith [sq_nonneg (a / 2 - Real.sqrt 3)]
    · have ha' := two_circles_side ha0 hp
      norm_num
      nlinarith [sq_nonneg (a / 2 - Real.sqrt 3)]

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

#print axioms OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.inset_oler
