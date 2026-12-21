import Propagation

/-! A point with two unit neighbours in the triangular lattice
must itself be in the lattice. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

lemma small_lattice_norm {i j : ℤ} (h : 1 ≤ i^2+i*j+j^2) (k : i^2+i*j+j^2 ≤ 4) :
    i^2+i*j+j^2 = 1 ∨
    (i^2+i*j+j^2 = 3 ∧ 3 ∣ i-j) ∨
    (i^2+i*j+j^2 = 4 ∧ 2 ∣ i ∧ 2 ∣ j) := by
  have hi : 3*i^2 ≤ 16 := by nlinarith [sq_nonneg (i+2*j)]
  have hj : 3*j^2 ≤ 16 := by nlinarith [sq_nonneg (2*i+j)]
  have hi1 : -2 ≤ i := by nlinarith
  have hi2 : i ≤ 2 := by nlinarith
  have hj1 : -2 ≤ j := by nlinarith
  have hj2 : j ≤ 2 := by nlinarith
  interval_cases i <;> interval_cases j <;> norm_num at *
#print axioms small_lattice_norm

lemma wide_steps {a b c d : ℝ}
    (h : a^2+b^2=3) (k : c^2+d^2=1) (e : (a-c)^2+(b-d)^2=1) :
    (6*c = 3*a - Real.sqrt 3*b ∧ 6*d = 3*b + Real.sqrt 3*a) ∨
    (6*c = 3*a + Real.sqrt 3*b ∧ 6*d = 3*b - Real.sqrt 3*a) := by
  have dot : 2*(a*c+b*d)=3 := by linarith only [h,k,e]
  have det : (2*(a*d-b*c))^2 = (Real.sqrt 3)^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linear_combination 4*(c^2+d^2)*h + 12*k - (2*(a*c+b*d)+3)*dot
  have hc : 6*c = 3*a - 2*(a*d-b*c)*b := by
    linear_combination a*dot - 2*c*h
  have hd : 6*d = 3*b + 2*(a*d-b*c)*a := by
    linear_combination b*dot - 2*d*h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp det with g|g
  · left
    rw [g] at hc hd
    exact ⟨hc,hd⟩
  · right
    rw [g] at hc hd
    constructor <;> linarith only [hc,hd]
#print axioms wide_steps

theorem lattice_common {x y u v w z : ℝ}
    (a : ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2)
    (b : ∃ i j : ℤ, u = (i:ℝ)+j/2 ∧ v = Real.sqrt 3*j/2)
    (ab : 1 ≤ (x-u)^2+(y-v)^2) (ac : (x-w)^2+(y-z)^2=1)
    (bc : (u-w)^2+(v-z)^2=1) :
    ∃ i j : ℤ, w = (i:ℝ)+j/2 ∧ z = Real.sqrt 3*j/2 := by
  have mid : (x-u)^2+(y-v)^2 + (2*w-x-u)^2+(2*z-y-v)^2 = 4 := by
    linarith only [ac,bc]
  have bound : (x-u)^2+(y-v)^2 ≤ 4 := by
    linarith only [mid,sq_nonneg (2*w-x-u),sq_nonneg (2*z-y-v)]
  obtain ⟨i,j,hx,hy⟩ := a
  obtain ⟨k,l,hu,hv⟩ := b
  have r : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have H : (x-u)^2+(y-v)^2 =
      ((((k-i)^2+(k-i)*(l-j)+(l-j)^2 : ℤ)):ℝ) := by
    rw [hx,hy,hu,hv]
    push_cast
    linarith only [congrArg (fun z : ℝ => z*((j:ℝ)-l)^2) r]
  have lo := ab.trans_eq H
  have hi := H.symm.le.trans bound
  norm_cast at lo hi
  rcases small_lattice_norm lo hi with one|⟨three,t,ht⟩|⟨four,⟨s,hs⟩,t,ht⟩
  · rw [one] at H
    exact lattice_third ⟨i,j,hx,hy⟩ ⟨k,l,hu,hv⟩ (by simpa using H) ac bc
  · rw [three] at H
    norm_num at H
    have steps := wide_steps H ac
      (show ((x-u)-(x-w))^2+((y-v)-(y-z))^2=1 by linarith only [bc])
    rw [hx,hy,hu,hv] at steps
    have h := congrArg (fun z : ℝ => z*((j:ℝ)-l)) r
    have ht' : (k:ℝ)-i-(l-j) = 3*t := by exact_mod_cast ht
    have htr := congrArg (fun z : ℝ => Real.sqrt 3*z) ht'
    rcases steps with ⟨p,q⟩|⟨p,q⟩
    · refine ⟨i+t,l+t,?_,?_⟩ <;> push_cast <;> linarith only [p,q,h,ht',htr]
    · refine ⟨k-t,j-t,?_,?_⟩ <;> push_cast <;> linarith only [p,q,h,ht',htr]
  · rw [four] at H
    norm_num at H
    have mw : 2*w-x-u = 0 := by nlinarith [sq_nonneg (2*z-y-v)]
    have mz : 2*z-y-v = 0 := by nlinarith [sq_nonneg (2*w-x-u)]
    rw [hx,hu] at mw
    rw [hy,hv] at mz
    have hs' : (k:ℝ)-i = 2*s := by exact_mod_cast hs
    have ht' : (l:ℝ)-j = 2*t := by exact_mod_cast ht
    have htr := congrArg (fun z : ℝ => Real.sqrt 3*z) ht'
    refine ⟨i+s,j+t,?_,?_⟩ <;> push_cast <;> linarith only [mw,mz,hs',ht',htr]
#print axioms lattice_common
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
