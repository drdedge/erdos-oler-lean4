import Mathlib

/-! Triangular lattice membership propagates across an equilateral face. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

lemma equilateral_steps {a b c d : ℝ}
    (h : a^2+b^2=1) (k : c^2+d^2=1) (e : (a-c)^2+(b-d)^2=1) :
    (2*c = a - Real.sqrt 3*b ∧ 2*d = b + Real.sqrt 3*a) ∨
    (2*c = a + Real.sqrt 3*b ∧ 2*d = b - Real.sqrt 3*a) := by
  have dot : 2*(a*c+b*d)=1 := by linarith only [h,k,e]
  have det : (2*(a*d-b*c))^2 = (Real.sqrt 3)^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linear_combination 4*(c^2+d^2)*h + 4*k - (2*(a*c+b*d)+1)*dot
  have hc : 2*c = a - 2*(a*d-b*c)*b := by
    linear_combination a*dot - 2*c*h
  have hd : 2*d = b + 2*(a*d-b*c)*a := by
    linear_combination b*dot - 2*d*h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp det with g|g
  · left
    rw [g] at hc hd
    exact ⟨hc,hd⟩
  · right
    rw [g] at hc hd
    constructor <;> linarith only [hc,hd]
#print axioms equilateral_steps

theorem lattice_third {x y u v w z : ℝ}
    (a : ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2)
    (b : ∃ i j : ℤ, u = (i:ℝ)+j/2 ∧ v = Real.sqrt 3*j/2)
    (ab : (x-u)^2+(y-v)^2=1) (ac : (x-w)^2+(y-z)^2=1)
    (bc : (u-w)^2+(v-z)^2=1) :
    ∃ i j : ℤ, w = (i:ℝ)+j/2 ∧ z = Real.sqrt 3*j/2 := by
  have steps := equilateral_steps ab ac
    (show ((x-u)-(x-w))^2+((y-v)-(y-z))^2=1 by linarith only [bc])
  obtain ⟨i,j,hx,hy⟩ := a
  obtain ⟨k,l,hu,hv⟩ := b
  rw [hx,hy,hu,hv] at steps
  have r : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h := congrArg (fun t : ℝ => t*((j:ℝ)-l)) r
  rcases steps with ⟨p,q⟩|⟨p,q⟩
  · refine ⟨i+j-l,k+l-i,?_,?_⟩ <;> push_cast <;> linarith only [p,q,h]
  · refine ⟨k+l-j,j+i-k,?_,?_⟩ <;> push_cast <;> linarith only [p,q,h]
#print axioms lattice_third
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
