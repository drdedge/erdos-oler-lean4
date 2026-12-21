import VacantCore

/-! Every remaining limit has a nonempty family of occupied elementary
triangles on at least eight vacant grid sites. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

def VacancyTest (k m : ℕ) : Prop :=
  6 ≤ k ∧ m = k*(k+1)/2-1 ∧
  ∃ (X Y : Fin m → ℝ) (g : Pattern m) (p q r : Fin m),
    7 ≤ (islands X Y).card ∧ VacantCore (k-1) X Y ∧
    Thin k g ∧ MarkedRadial ((k:ℝ)-1) X Y g ∧ DenseDefect X Y g ∧
    Nonempty (LimitTest ((k:ℝ)-1) X Y g) ∧
    (∀ e ∈ g.2.2.2, e.1 < e.2) ∧
    p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧
    r ∈ g.2.1 ∧ r ∈ g.2.2.1 ∧
    ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows g S

theorem vacancy_of_failure (h : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, VacancyTest k m := by
  obtain ⟨k,m,hk,hm,X,Y,g,p,q,r,thin,rad,dense,⟨Z⟩,rest⟩ := defect_of_failure h
  have hZ : LimitTest (↑(k-1 : ℕ)) X Y g := by
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    exact Z
  have size : m+1 = (k-1+1)*(k-1+2)/2 := by
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega]
    have hmul : 2 ≤ k*(k+1) := by nlinarith
    omega
  have ne : (islands X Y).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) dense.1)
  exact ⟨k,m,hk,hm,X,Y,g,p,q,r,hZ.seven_sites size ne,hZ.vacant_core size ne,
    thin,rad,dense,⟨Z⟩,rest⟩
#print axioms vacancy_of_failure

theorem reduce_to_vacancies (h : ∀ k m, ¬ VacancyTest k m) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  by_contra bad
  obtain ⟨k,m,test⟩ := vacancy_of_failure bad
  exact h k m test
#print axioms reduce_to_vacancies
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
