import UniformSeven

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

/-- A sufficient target stated entirely at finite scales. The exceptional
labels may change with the critical packing and with the tolerance. -/
def SixExceptions : Prop :=
  ∀ k m : ℕ, 6 ≤ k → m = k*(k+1)/2-1 →
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ, B < n →
      ∀ (L : ℝ) (P : Normalized m L), Critical k n P →
        ∃ E : Finset (Fin m), E.card ≤ 6 ∧ ∀ i ∉ E, ∃ a b : ℤ,
          (P.x i - ((a:ℝ)+b/2))^2 + (P.y i - Real.sqrt 3*b/2)^2 < ε

theorem reduce_to_six_exceptions (near : SixExceptions) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  by_contra bad
  obtain ⟨k,m,S,ε,hk,hm,large,pos,far⟩ := uniform_seven_of_failure bad
  obtain ⟨B,hB⟩ := near k m hk hm ε pos
  obtain ⟨n,L,P,hn,crit,dist⟩ := far B
  obtain ⟨E,small,hE⟩ := hB n hn L P crit
  have sub : S ⊆ E := by
    intro i hi
    by_contra hex
    obtain ⟨a,b,gap⟩ := hE i hex
    exact (dist i hi a b).not_gt gap
  exact (by decide : ¬ (7:ℕ) ≤ 6) (large.trans ((card_le_card sub).trans small))
#print axioms reduce_to_six_exceptions
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
