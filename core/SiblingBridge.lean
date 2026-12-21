import Extremal

/-!
Isolated check of the two exact obligations in @zxcipo753's sibling
https://github.com/lefttosolve2/open-math-agents/pull/289059
at 3076b46159b03e1c715122db06594b15653e199c (lines 34–41).
Credit to @zxcipo753 for the five-circle argument and shared coordinate
lemmas, and to Wang, Yue and Zeng for the geometric background.
No theorem from that sibling or conditional parent is assumed.
-/

namespace SiblingBridge

open OMA.S_wp_erdos_oler_conjecture
open OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

/-- Nine unit circles (`k = 4`) need an equilateral triangle of side at least `6 + 2 √3`. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 ≤ a → Packs 9 a → 6 + 2 * Real.sqrt 3 ≤ a

/-- For `k ≥ 5`, one circle fewer than the triangular number still needs side
`2 (k - 1) + 2 √3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ a : ℝ, 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a →
    2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ a

theorem h1 : H1 := nine_circles

theorem h2_iff :
    H2 ↔ ∀ k : ℕ, 6 ≤ k → ∀ a : ℝ, 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a →
      2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ a := by
  constructor
  · exact fun h k hk => h k (by omega)
  · intro h k hk a ha hp
    rcases eq_or_lt_of_le hk with rfl | h6
    · have bound := fourteen_circles a ha hp
      norm_num
      linarith
    · exact h k h6 a ha hp

#print axioms nine_circles
#print axioms fourteen_circles
#print axioms h1
#print axioms h2_iff

end SiblingBridge
