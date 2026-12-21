import Mathlib

/-!
# Counts of active constraints for a strict peak

Restrict velocities to any subset of the unpinned points. Coordinates
of the linear map are inward velocities at active walls and first
variations of contacts incident with the subset. Each contact occurs
once, even when both endpoints move. The strict peak test on opposite
velocities forces the map to be injective.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
namespace Active
noncomputable section
open Finset

variable {m : ℕ}

def base (S : Finset (Fin m)) (y : Fin m → ℝ) :=
  S.filter fun i => y i = 0

def left (S : Finset (Fin m)) (x y : Fin m → ℝ) :=
  S.filter fun i => y i = Real.sqrt 3 * x i

def right (S : Finset (Fin m)) (L : ℝ) (x y : Fin m → ℝ) :=
  S.filter fun i => y i = Real.sqrt 3 * (L-x i)

def contacts (S : Finset (Fin m)) (x y : Fin m → ℝ) :=
  (univ : Finset (Fin m × Fin m)).filter fun e =>
    e.1 < e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S) ∧
    (x e.1-x e.2)^2+(y e.1-y e.2)^2 = 1

def extend (S : Finset (Fin m)) : (S → ℝ) →ₗ[ℝ] Fin m → ℝ where
  toFun a i := if hi : i ∈ S then a ⟨i,hi⟩ else 0
  map_add' a b := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  map_smul' c a := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]

def test (S : Finset (Fin m)) (L : ℝ) (x y : Fin m → ℝ) :
    ((S → ℝ) × (S → ℝ)) →ₗ[ℝ]
    ((base S y → ℝ) × (left S x y → ℝ) × (right S L x y → ℝ) ×
      (contacts S x y → ℝ)) where
  toFun v :=
    let a := extend S v.1
    let b := extend S v.2
    (fun i => b i.val,
     fun i => Real.sqrt 3 * a i.val - b i.val,
     fun i => -Real.sqrt 3 * a i.val - b i.val,
     fun e => (x e.val.1 - x e.val.2) * (a e.val.1 - a e.val.2) +
       (y e.val.1 - y e.val.2) * (b e.val.1 - b e.val.2))
  map_add' v w := by
    ext <;> simp <;> ring
  map_smul' c v := by
    ext <;> simp <;> ring


/-- The strict peak condition, with the three indices p, q and r held fixed. -/
def Peak (L : ℝ) (x y : Fin m → ℝ) (p q r : Fin m) : Prop :=
  ∀ a b : Fin m → ℝ,
    (∀ i, i = p ∨ i = q ∨ i = r → a i = 0 ∧ b i = 0) →
    (∀ i, y i = 0 → 0 ≤ b i) →
    (∀ i, y i = Real.sqrt 3 * x i → b i ≤ Real.sqrt 3 * a i) →
    (∀ i, y i = Real.sqrt 3 * (L-x i) → b i ≤ -(Real.sqrt 3) * a i) →
    (∀ i j, i ≠ j → (x i-x j)^2+(y i-y j)^2 = 1 →
      0 ≤ (x i-x j)*(a i-a j) + (y i-y j)*(b i-b j)) →
    (∃ i, 0 < (a i)^2+(b i)^2) →
    (∑ i, ((x i-L/2)*a i+(y i-Real.sqrt 3*L/6)*b i)) < 0

variable {L : ℝ} {x y : Fin m → ℝ} {p q r : Fin m} {S : Finset (Fin m)}

lemma peak_zero (hp : Peak L x y p q r) (a b : Fin m → ℝ)
    (pin : ∀ i, i = p ∨ i = q ∨ i = r → a i = 0 ∧ b i = 0)
    (hb : ∀ i, y i = 0 → b i = 0)
    (hl : ∀ i, y i = Real.sqrt 3 * x i → b i = Real.sqrt 3 * a i)
    (hr : ∀ i, y i = Real.sqrt 3 * (L-x i) → b i = -(Real.sqrt 3) * a i)
    (hc : ∀ i j, i ≠ j → (x i-x j)^2+(y i-y j)^2 = 1 →
      (x i-x j)*(a i-a j) + (y i-y j)*(b i-b j) = 0) :
    ∀ i, a i = 0 ∧ b i = 0 := by
  intro i
  by_contra hn
  have hpos : 0 < (a i)^2+(b i)^2 := by
    by_cases ha : a i = 0
    · have hb' : b i ≠ 0 := fun he => hn ⟨ha,he⟩
      positivity
    · positivity
  have h₁ := hp a b pin (fun j h => (hb j h).ge) (fun j h => (hl j h).le)
    (fun j h => (hr j h).le) (fun j k h e => (hc j k h e).ge) ⟨i,hpos⟩
  have h₂ := hp (-a) (-b) (by simpa using pin)
    (fun j h => by simp [hb j h]) (fun j h => by simp [hl j h])
    (fun j h => by simp [hr j h])
    (fun j k h e => by simp only [Pi.neg_apply]; linarith only [hc j k h e])
    ⟨i,by simpa using hpos⟩
  simp only [Pi.neg_apply, mul_neg, ← neg_add, sum_neg_distrib] at h₂
  exact (not_lt_of_ge (neg_nonneg.mpr h₁.le)) h₂
#print axioms peak_zero

theorem test_injective (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) :
    Function.Injective (test S L x y) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,v⟩ he
  let a := extend S u
  let b := extend S v
  have outside (i : Fin m) (hi : i ∉ S) : a i = 0 ∧ b i = 0 := by
    simp [a,b,extend,hi]
  have hb : ∀ i, y i = 0 → b i = 0 := by
    intro i hi
    by_cases h : i ∈ S
    · exact congrFun (congrArg Prod.fst he) ⟨i,mem_filter.mpr ⟨h,hi⟩⟩
    · exact (outside i h).2
  have hl : ∀ i, y i = Real.sqrt 3 * x i → b i = Real.sqrt 3 * a i := by
    intro i hi
    by_cases h : i ∈ S
    · have he' := congrFun (congrArg (fun w => w.2.1) he) ⟨i,mem_filter.mpr ⟨h,hi⟩⟩
      exact (sub_eq_zero.mp he').symm
    · simp [(outside i h).1,(outside i h).2]
  have hr : ∀ i, y i = Real.sqrt 3 * (L-x i) → b i = -Real.sqrt 3 * a i := by
    intro i hi
    by_cases h : i ∈ S
    · have he' := congrFun (congrArg (fun w => w.2.2.1) he) ⟨i,mem_filter.mpr ⟨h,hi⟩⟩
      exact (sub_eq_zero.mp he').symm
    · simp [(outside i h).1,(outside i h).2]
  have ordered (i j : Fin m) (hij : i < j) (hd : (x i-x j)^2+(y i-y j)^2 = 1) :
      (x i-x j)*(a i-a j) + (y i-y j)*(b i-b j) = 0 := by
    by_cases h : i ∈ S ∨ j ∈ S
    · exact congrFun (congrArg (fun w => w.2.2.2) he)
        ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij,h,hd⟩⟩
    · obtain ⟨hi,hj⟩ := not_or.mp h
      simp [(outside i hi).1,(outside i hi).2,(outside j hj).1,(outside j hj).2]
  have hz := peak_zero hp a b (fun i hi => outside i (hs i hi)) hb hl hr (by
    intro i j hij hd
    rcases lt_or_gt_of_ne hij with h|h
    · exact ordered i j h hd
    · rw [sub_sq_comm (x i),sub_sq_comm (y i)] at hd
      linarith only [ordered j i h hd])
  apply Prod.ext
  · funext i
    simpa [a,extend] using (hz i).1
  · funext i
    simpa [b,extend] using (hz i).2
#print axioms test_injective

/-- Every selected set of free vertices needs two incident constraints
per vertex on average, counting unordered unit contacts only once. -/
theorem subset_count (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) :
    2*S.card ≤ (base S y).card + (left S x y).card +
      (right S L x y).card + (contacts S x y).card := by
  have h := LinearMap.finrank_le_finrank_of_injective (test_injective hp hs)
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] at h
  omega
#print axioms subset_count

/-- Pinned wall rows and contacts between two pinned points are excluded.
The lower bound does not require any separate proof that the pins differ. -/
theorem count (hp : Peak L x y p q r) :
    let S := univ \ ({p,q,r} : Finset (Fin m))
    2*m - 6 ≤ (base S y).card + (left S x y).card +
      (right S L x y).card + (contacts S x y).card := by
  let P : Finset (Fin m) := {p,q,r}
  have h := subset_count (S := univ \ P) hp (by intro i hi; simp [P,hi])
  have hc := card_sdiff_add_card_eq_card (subset_univ P)
  rw [card_univ,Fintype.card_fin] at hc
  have hb : P.card ≤ 3 := by
    unfold P
    have h₁ := card_insert_le p ({q,r} : Finset (Fin m))
    have h₂ := card_insert_le q ({r} : Finset (Fin m))
    rw [card_singleton] at h₂
    omega
  exact le_trans (by omega : 2*m - 6 ≤ 2*(univ \ P).card) h
#print axioms count

end
end Active
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
