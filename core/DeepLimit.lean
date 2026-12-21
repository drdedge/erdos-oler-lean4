import DeepMass

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
open OMA.S_wp_erdos_oler_conjecture
theorem deep_limit {m k : ℕ} {L : ℝ} (P : Normalized m L) (hk : 5 ≤ k)
    (hm : m = k*(k+1)/2-1) (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (hL : L < (k:ℝ)-1) :
    (k:ℝ)-1-L < 1/40 ∧ (¬P.Full k → (k:ℝ)-1-L < 1/72) := by
  let δ := (k:ℝ)-1-L
  let e := δ + (Real.sqrt (1+6*δ-3*δ^2)-1)
  let z := Real.sqrt (e-e^2/4)
  let B := δ*(2*k-2-δ)
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have d0 : 0 ≤ δ := by unfold δ; linarith only [hL]
  have k5 : (5:ℝ) ≤ k := by exact_mod_cast hk
  have b4 : δ*4 ≤ B := mul_le_mul_of_nonneg_left (show 4 ≤ 2*k-2-δ by unfold δ;linarith only [P.pos,k5]) d0
  have caps : 6*z+B ≤ 2 ∧ (¬P.Full k → 8*z+2*B ≤ 2) := by
    rcases P.deep_simultaneous_deficit (by omega) hm small hL with ⟨f,a,_⟩|⟨_,a,_⟩
    · exact ⟨a,fun nf => (nf f).elim⟩
    · rw [mul_assoc 2 δ] at a
      change 8*z+2*B ≤ 2 at a
      exact ⟨by linarith only [a,b4,d0,z0],fun _ => a⟩
  have d1 : δ ≤ 1/2 := by linarith only [caps.1,z0,b4]
  have b7 : δ*7.5 ≤ B := mul_le_mul_of_nonneg_left (show 7.5 ≤ 2*k-2-δ by linarith only [d1,k5]) d0
  have eq := Real.sq_sqrt (show 0 ≤ 1+6*δ-3*δ^2 by nlinarith only [d0,d1])
  have e2 : e ≤ 2 := by unfold e; nlinarith only [d1,eq,sq_nonneg (δ-1)]
  have zz : e-e^2/4 ≤ z^2 := (Real.sqrt_le_iff.mp (le_refl z)).2
  constructor
  · by_contra! h
    change 1/40 ≤ δ at h
    have t : 1.07 ≤ Real.sqrt (1+6*δ-3*δ^2) := by
      nlinarith only [eq,Real.sqrt_nonneg (1+6*δ-3*δ^2),mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 2-δ-1/40 by linarith only [d1])]
    have v : 0.095 ≤ e := by unfold e; linarith only [h,t]
    have w : 0.304 ≤ z := by
      nlinarith only [zz,z0,mul_nonneg (sub_nonneg.mpr v)
        (show 0 ≤ 4-e-0.095 by linarith only [e2])]
    linarith only [caps.1,h,b7,w]
  · intro nf
    by_contra! h
    change 1/72 ≤ δ at h
    have t : 1.04 ≤ Real.sqrt (1+6*δ-3*δ^2) := by
      nlinarith only [eq,Real.sqrt_nonneg (1+6*δ-3*δ^2),mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 2-δ-1/72 by linarith only [d1])]
    have v : 0.053 ≤ e := by unfold e; linarith only [h,t]
    have w : 0.228 ≤ z := by
      nlinarith only [zz,z0,mul_nonneg (sub_nonneg.mpr v)
        (show 0 ≤ 4-e-0.053 by linarith only [e2])]
    linarith only [caps.2 nf,h,b7,w]
#print axioms deep_limit
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
