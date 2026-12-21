import Extremal
import ActiveRank
import OlerBridge

/-! Link the extremal reduction to the public Oler bound and incidence counts.
A contact with one moving endpoint contributes one row, as does a contact
with both endpoints moving. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

theorem full_bound : H1 := by
  intro k hk a ha hp
  have h30 : 30 ≤ k * (k+1) := by nlinarith
  have ha' := two_circles_side ha
    (OMA.R_wp_erdos_oler_conjecture_R1.packs_mono (by omega : 2 ≤ k*(k+1)/2) hp)
  have hfull := inset_oler (k*(k+1)/2) (by omega) a (by linarith) hp
  dsimp only at hfull
  have hdvd : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  have hcast : 2 * ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hkr : (6 : ℝ) ≤ k := by exact_mod_cast hk
  by_contra! ht
  have hv : 0 < ((k:ℝ)-1-(a/2-Real.sqrt 3))*((k:ℝ)+2+(a/2-Real.sqrt 3)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith only [hv,hfull,hcast]
#print axioms full_bound

/-- The remaining exclusion can assume the incidence inequality on
every subset of points outside the three corners. -/
def CountedExclusion : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    let L := (k : ℝ) - 1 - 1 / n
    ¬ ∃ x y : Fin (k*(k+1)/2-1) → ℝ,
      (∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i)) ∧
      (∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) ∧
      (∀ u v : ℝ, 0 ≤ v → v ≤ Real.sqrt 3 * u → v ≤ Real.sqrt 3 * (L-u) →
        ∃ i, (u - x i)^2 + (v - y i)^2 < 1) ∧
      (∃ p q r, x p = 0 ∧ y p = 0 ∧ x q = L ∧ y q = 0 ∧
        x r = L/2 ∧ y r = Real.sqrt 3 * L/2 ∧
        Active.Peak L x y p q r ∧
        ∀ S : Finset (Fin (k*(k+1)/2-1)),
          (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
          2*S.card ≤ (Active.base S y).card + (Active.left S x y).card +
            (Active.right S L x y).card + (Active.contacts S x y).card)

theorem reduce_to_contacts (h : CountedExclusion) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  apply main full_bound
  intro k hk B
  obtain ⟨n,hn,hno⟩ := h k hk B
  refine ⟨n,hn,?_⟩
  dsimp only at hno ⊢
  rintro ⟨x,y,hi,hs,ht,p,q,r,hp,hp',hq,hq',hr,hr',hm⟩
  exact hno ⟨x,y,hi,hs,ht,p,q,r,hp,hp',hq,hq',hr,hr',hm,
    fun _ hh => Active.subset_count hm hh⟩
#print axioms reduce_to_contacts
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
