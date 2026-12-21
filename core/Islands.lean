import Noncrystal
import MarkedWalls
import RadialLimit

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

def Crystal (x y : ℝ) : Prop := ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2

noncomputable def islands (X Y : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => ¬ Crystal (X i) (Y i)

theorem mem_islands (i : Fin m) : i ∈ islands X Y ↔ ¬ Crystal (X i) (Y i) := by
  classical
  simp [islands]

theorem LimitTest.corners (Z : LimitTest n X Y g) (i : Fin m) (hi : i ∈ islands X Y) :
    (i ∈ g.1 → i ∉ g.2.1) ∧ (i ∈ g.1 → i ∉ g.2.2.1) ∧
    (i ∈ g.2.1 → i ∉ g.2.2.1) := by
  have bad := (mem_islands i).mp hi
  have rt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨fun h l => ?_,fun h r => ?_,fun l r => ?_⟩
  · have hx := (mul_eq_zero.mp ((Z.leftEq i l).1.symm.trans (Z.baseEq i h).1)).resolve_left rt
    exact bad ⟨0,0,by simp [hx],by simp [(Z.baseEq i h).1]⟩
  · have hx := (mul_eq_zero.mp ((Z.rightEq i r).1.symm.trans (Z.baseEq i h).1)).resolve_left rt
    exact bad ⟨n,0,by push_cast; linarith,by simp [(Z.baseEq i h).1]⟩
  · have hx := mul_left_cancel₀ rt ((Z.leftEq i l).1.symm.trans (Z.rightEq i r).1)
    apply bad
    refine ⟨0,n,?_,?_⟩
    · push_cast; linarith
    · push_cast; rw [(Z.leftEq i l).1]; linarith [congrArg (fun t => Real.sqrt 3*t) hx]
#print axioms LimitTest.corners
