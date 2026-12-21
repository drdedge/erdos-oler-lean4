import Mathlib

/-! On any of the three walls, touching a lattice site at distance one
forces the wall point itself to be a lattice site. The perpendicular
lattice index can only be 0 or ±1. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

lemma wall_integer {t : ℝ} (i j : ℤ)
    (h : (2*t-2*i-j)^2 + 3*(j:ℝ)^2 = 4) : ∃ a : ℤ, t = a := by
  have hb : (j:ℝ)^2 < 4 := by linarith only [h,sq_nonneg (2*t-2*i-j)]
  have hl : -2 < j := by
    have : -2 < (j:ℝ) := by nlinarith only [hb,sq_nonneg ((j:ℝ)+2)]
    exact_mod_cast this
  have hr : j < 2 := by
    have : (j:ℝ) < 2 := by nlinarith only [hb,sq_nonneg ((j:ℝ)-2)]
    exact_mod_cast this
  interval_cases j
  · norm_num at h
    have he : (2*t-2*i+1)^2 = (1:ℝ)^2 := by linarith only [h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨i,by linarith⟩
    · exact ⟨i-1,by push_cast; linarith⟩
  · norm_num at h
    have he : (2*t-2*i)^2 = (2:ℝ)^2 := by linarith only [h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨i+1,by push_cast; linarith⟩
    · exact ⟨i-1,by push_cast; linarith⟩
  · norm_num at h
    have he : (2*t-2*i-1)^2 = (1:ℝ)^2 := by linarith only [h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨i+1,by push_cast; linarith⟩
    · exact ⟨i,by linarith⟩
#print axioms wall_integer

lemma left_wall_integer {x u v : ℝ}
    (hl : ∃ i j : ℤ, u = (i:ℝ)+j/2 ∧ v = Real.sqrt 3*j/2)
    (hd : (x-u)^2+(Real.sqrt 3*x-v)^2 = 1) :
    ∃ j : ℤ, 2*x = j := by
  obtain ⟨i,j,rfl,rfl⟩ := hl
  apply wall_integer j i
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination 4*hd - (2*x-(j:ℝ))^2*h
#print axioms left_wall_integer

theorem lattice_wall {n : ℕ} {x y u v : ℝ}
    (hw : y = 0 ∨ y = Real.sqrt 3*x ∨ y = Real.sqrt 3*((n:ℝ)-x))
    (hl : ∃ i j : ℤ, u = (i:ℝ)+j/2 ∧ v = Real.sqrt 3*j/2)
    (hd : (x-u)^2+(y-v)^2 = 1) :
    ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2 := by
  rcases hw with rfl|rfl|rfl
  · obtain ⟨i,j,rfl,rfl⟩ := hl
    have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    obtain ⟨a,ha⟩ := wall_integer (t := x) i j
      (by linear_combination 4*hd - (j:ℝ)^2*h)
    exact ⟨a,0,by simp [ha],by simp⟩
  · obtain ⟨j,hj⟩ := left_wall_integer hl hd
    refine ⟨0,j,?_,?_⟩ <;> rw [← hj] <;> push_cast <;> ring
  · have hm : ∃ i j : ℤ, (n:ℝ)-u = (i:ℝ)+j/2 ∧ v = Real.sqrt 3*j/2 := by
      obtain ⟨i,j,rfl,rfl⟩ := hl
      exact ⟨(n:ℤ)-i-j,j,by push_cast; ring,rfl⟩
    obtain ⟨j,hj⟩ := left_wall_integer (x := (n:ℝ)-x) hm (by linarith only [hd])
    refine ⟨(n:ℤ)-j,j,?_,?_⟩
    · push_cast
      linarith only [hj]
    · rw [← hj]
      ring
#print axioms lattice_wall

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
