import Confinement

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

/-- Dense means the number of vacancies cannot be small compared with
side length. Sparse configurations must instead present confined motion. -/
def MotionCase (sparse : Bool) (k m : ℕ) : Prop :=
  6 ≤ k ∧ m = k*(k+1)/2-1 ∧
  ∃ (X Y : Fin m → ℝ) (g : Pattern m) (p q r : Fin m),
    7 ≤ (islands X Y).card ∧ ForestCore (k-1) X Y ∧
    Thin k g ∧ MarkedRadial ((k:ℝ)-1) X Y g ∧ DenseDefect X Y g ∧
    (∃ Z : LimitTest (↑(k-1 : ℕ)) X Y g, AllSpreads k X Y Z.a Z.b ∧
      Inward (↑(k-1 : ℕ)) X Y Z.a Z.b Z.c ∧ FoldBound (↑(k-1 : ℕ)) X Y g ∧
      let V := (vacancies (k-1) X Y).card
      (2*(V+1) < k-1 → Z.c = 0) ∧
      if sparse then 8*V+12 ≤ k-1 ∧ Z.c = 0 ∧ Confined (k-1) X Y Z.a Z.b
      else k-1 < 8*V+12) ∧
    (∀ e ∈ g.2.2.2, e.1 < e.2) ∧
    p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧
    r ∈ g.2.1 ∧ r ∈ g.2.2.1 ∧
    ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows g S

theorem motion_of_failure (h : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ s k m, MotionCase s k m := by
  obtain ⟨k,m,hk,hm,X,Y,g,p,q,r,many,core,thin,rad,dense,hZ,rest⟩ :=
    spread_forest_of_failure h
  have hn : 1 ≤ k := by omega
  have size : m+1 = (k-1+1)*(k-1+2)/2 := by
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega]
    have : 2 ≤ k*(k+1) := by nlinarith
    omega
  have ne := card_pos.mp (show 0 < (islands X Y).card by omega)
  let : NeZero (k-1) := ⟨by omega⟩
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hn] at hZ
  obtain ⟨Z,sp,inw,fb⟩ := hZ
  by_cases hs : 8*(vacancies (k-1) X Y).card+12 ≤ k-1
  · refine ⟨true,k,m,hk,hm,X,Y,g,p,q,r,many,core,thin,rad,dense,?_,rest⟩
    exact ⟨Z,sp,inw,fb,Z.forest_c_zero size ne,by simpa using And.intro hs (Z.confined size ne hs)⟩
  · refine ⟨false,k,m,hk,hm,X,Y,g,p,q,r,many,core,thin,rad,dense,?_,rest⟩
    exact ⟨Z,sp,inw,fb,Z.forest_c_zero size ne,by simpa using lt_of_not_ge hs⟩
#print axioms motion_of_failure

theorem reduce_to_motion (dense : ∀ k m, ¬ MotionCase false k m)
    (sparse : ∀ k m, ¬ MotionCase true k m) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  by_contra bad
  obtain ⟨s,k,m,h⟩ := motion_of_failure bad
  cases s
  · exact dense k m h
  · exact sparse k m h
#print axioms reduce_to_motion
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
