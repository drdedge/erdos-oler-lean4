import Cells

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

abbrev Face := ℕ × ℕ × Bool
def cornersOf (t : Face) := cell t.1 t.2.1 t.2.2

/-- Each deletion removes at most one occupied face. The surplus of sites
over occupied faces never grows, so the last triangle cannot disappear. -/
theorem prune_faces (V : Finset (ℕ × ℕ)) (A : Finset Face)
    (ha : ∀ t ∈ A, cornersOf t ⊆ V) (hne : A.Nonempty) (h : V.card ≤ A.card + 1) :
    ∃ W ⊆ V, ∃ B ⊆ A, B.Nonempty ∧ W.card ≤ B.card + 1 ∧
      (∀ t ∈ B, cornersOf t ⊆ W) ∧
      ∀ p ∈ W, 2 ≤ (B.filter fun t => p ∈ cornersOf t).card := by
  classical
  induction V using Finset.strongInductionOn generalizing A with
  | _ V ih =>
    by_cases ok : ∀ p ∈ V, 2 ≤ (A.filter fun t => p ∈ cornersOf t).card
    · exact ⟨V,Subset.rfl,A,Subset.rfl,hne,h,ha,ok⟩
    push Not at ok
    obtain ⟨p,hp,lo⟩ := ok
    let B := A.filter fun t => p ∉ cornersOf t
    have card : (V.erase p).card ≤ B.card + 1 := by
      have split := card_filter_add_card_filter_not (s := A) (fun t => p ∈ cornersOf t)
      rw [card_erase_of_mem hp]
      unfold B
      omega
    have bound : 3 ≤ V.card := by
      obtain ⟨⟨i,j,u⟩,ht⟩ := hne
      apply le_trans _ (card_le_card (ha _ ht))
      cases u <;> simp [cornersOf,cell]
    have bne : B.Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hp] at card
      omega
    have sub : B ⊆ A := filter_subset _ _
    have inc : ∀ t ∈ B, cornersOf t ⊆ V.erase p := by
      intro t ht q hq
      exact mem_erase.mpr ⟨fun eq => (mem_filter.mp ht).2 (eq ▸ hq),ha _ (sub ht) hq⟩
    obtain ⟨W,hw,C,hc,rest⟩ := ih _ (erase_ssubset hp) B inc bne card
    exact ⟨W,hw.trans (erase_subset _ _),C,hc.trans sub,rest⟩
#print axioms prune_faces
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
