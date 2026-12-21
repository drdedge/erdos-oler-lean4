import StaticLimit

/-! Strict shortening forbids k marked sites on any wall, even if k sites
land on that wall at the limiting length. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m k : ℕ} {L : ℝ}

theorem spaced_card (hk : 0 < k) (S : Finset (Fin m)) (z : Fin m → ℝ)
    (box : ∀ i ∈ S, 0 ≤ z i ∧ z i < (k : ℝ)-1)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ (z i-z j)^2) :
    S.card < k := by
  have h := card_le_card_of_injOn (fun i => ⌊z i⌋₊) (s := S) (t := range (k-1))
    (by
      intro i hi
      apply mem_range.mpr
      apply (Nat.floor_lt (box i hi).1).mpr
      rw [Nat.cast_sub hk, Nat.cast_one]
      exact (box i hi).2)
    (by
      intro i hi j hj he
      change ⌊z i⌋₊ = ⌊z j⌋₊ at he
      by_contra hn
      have a := Nat.floor_le (box i hi).1
      have b := Nat.lt_floor_add_one (z i)
      rw [he] at a b
      have c := Nat.floor_le (box j hj).1
      have d := Nat.lt_floor_add_one (z j)
      nlinarith [gap i hi j hj hn, mul_pos (show 0 < 1-(z i-z j) by linarith)
        (show 0 < 1+(z i-z j) by linarith)])
  rw [card_range] at h
  omega
#print axioms spaced_card

def Thin (k : ℕ) (g : Pattern m) : Prop :=
  g.1.card < k ∧ g.2.1.card < k ∧ g.2.2.1.card < k

theorem thin_of_short (P : Normalized m L) (hk : 0 < k) (h : L < (k:ℝ)-1) :
    Thin k (pattern P) := by
  have rt : 0 < Real.sqrt 3 := by positivity
  have bounds (i) : 0 ≤ P.x i ∧ P.x i ≤ L := by
    obtain ⟨a,b,c⟩ := P.inside i
    exact ⟨nonneg_of_mul_nonneg_right (a.trans b) rt,
      sub_nonneg.mp (nonneg_of_mul_nonneg_right (a.trans c) rt)⟩
  unfold Thin pattern Active.base Active.left Active.right
  refine ⟨spaced_card hk _ P.x ?_ ?_,spaced_card hk _ (fun i => 2*P.x i) ?_ ?_,
    spaced_card hk _ (fun i => 2*(L-P.x i)) ?_ ?_⟩
  · exact fun i _ => ⟨(bounds i).1,(bounds i).2.trans_lt h⟩
  · intro i hi j hj hn
    have hs := P.sep i j hn
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2] at hs
    linarith
  · intro i hi
    have a := (P.inside i).2.2
    rw [(mem_filter.mp hi).2] at a
    constructor <;> linarith [(bounds i).1,le_of_mul_le_mul_left a rt]
  · intro i hi j hj hn
    have hs := P.sep i j hn
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,← mul_sub (Real.sqrt 3),mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hs
    linarith
  · intro i hi
    have a := (P.inside i).2.1
    rw [(mem_filter.mp hi).2] at a
    constructor <;> linarith [(bounds i).2,le_of_mul_le_mul_left a rt]
  · intro i hi j hj hn
    have hs := P.sep i j hn
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,← mul_sub (Real.sqrt 3),mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hs
    linarith
#print axioms thin_of_short
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
