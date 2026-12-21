import FrozenContacts
import StripCount
open Finset

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

/-- Descent inspired by @zxcipo753, open-math-agents PR 286895. -/
theorem least_frozen (bad : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, (∀ j, 2 ≤ j → j < k → SideBound j) ∧ Nonempty (Frozen k m) := by
  classical
  have ex : ∃ k : ℕ, 3 ≤ k ∧ ¬ SideBound k := by
    by_contra! all
    exact bad (fun k hk => all k hk)
  let k := Nat.find ex
  obtain ⟨hk,fail⟩ : 3 ≤ k ∧ ¬ SideBound k := Nat.find_spec ex
  have big : 6 ≤ k := by
    by_contra hn
    exact fail (side_of_scale full_bound k hk (fun h => (hn h).elim))
  have smaller (j : ℕ) (hj : 2 ≤ j) (lt : j < k) : SideBound j := by
    rcases hj.eq_or_lt with rfl | h
    · intro a ha hp
      norm_num
      exact two_circles_side ha hp
    by_contra no
    exact Nat.find_min ex lt ⟨by omega,no⟩
  have h : ¬ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ AtScale k n :=
    fun q => fail (side_of_assembly k big q)
  push Not at h
  obtain ⟨B,hB⟩ := h
  let d := fun t : ℕ => B + t + 1
  have hd : StrictMono d := fun _ _ h' => by unfold d; omega
  have hx (t : ℕ) : ∃ L : ℝ, ∃ P : Normalized (k*(k+1)/2-1) L, Critical k (d t) P := by
    by_contra! hno
    apply hB (d t) (by unfold d; omega)
    intro m L P crit
    have hsize := crit.size
    subst m
    exact (hno L P crit).elim
  choose L P hp using hx
  exact ⟨k,_,smaller,freeze hd P hp⟩
#print axioms least_frozen

theorem frozen_strips (bad : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, ∃ F : Frozen k m, ∀ t : ℕ, ∀ a b c : ℝ, a+b+c = 1 →
      let P := F.packing t
      k+1 ≤ #{i | P.x i-P.y i/Real.sqrt 3 < a ∨ 2*P.y i/Real.sqrt 3 < b ∨
        F.length t-(P.x i-P.y i/Real.sqrt 3)-2*P.y i/Real.sqrt 3 < c} := by
  obtain ⟨k,m,smaller,⟨F⟩⟩ := least_frozen bad
  refine ⟨k,m,F,?_⟩
  intro t a b c h
  have ht := F.critical t
  have hk := ht.large
  exact unit_strip_count ht.size (by omega) (smaller (k-1) (by omega) (by omega))
    (F.packing t).sep ht.short a b c h

#print axioms frozen_strips
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
