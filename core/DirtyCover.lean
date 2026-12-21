import Mathlib

/-! Each vacant site can obstruct at most six starting indices of the
six-bounce trajectories. Keep both endpoints until reducing modulo D. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem blocked_indices (D : ℕ) (V : Finset (ℕ × ℕ)) :
    ∃ A : Finset ℕ, A.card ≤ 6 * V.card ∧ ∀ t ≤ D, t ∉ A →
      ∀ i j : ℕ, (i=t ∨ j=t ∨ i+j=t ∨ i=D-t ∨ j=D-t ∨ i+j=D-t) → (i,j) ∉ V := by
  let row := fun p : ℕ × ℕ =>
    ({p.1,p.2,p.1+p.2,D-p.1,D-p.2,D-(p.1+p.2)} : Finset ℕ)
  refine ⟨V.biUnion row,?_,?_⟩
  · rw [Nat.mul_comm]
    apply card_biUnion_le_card_mul
    intro p _
    unfold row
    repeat' first | exact le_rfl | apply (card_insert_le _ _).trans; apply Nat.add_le_add_right
  intro t ht clean i j h mem
  apply clean
  refine mem_biUnion.mpr ⟨(i,j),mem,?_⟩
  simp only [row,mem_insert,mem_singleton]
  omega
#print axioms blocked_indices

theorem dirty_cover (D : ℕ) [NeZero D] (V : Finset (ℕ × ℕ)) :
    ∃ B : Finset (ZMod D), B.card ≤ 6 * V.card ∧ ∀ t : ZMod D, t ∉ B →
      ∀ i j : ℕ, (i=t.val ∨ j=t.val ∨ i+j=t.val ∨
        i=D-t.val ∨ j=D-t.val ∨ i+j=D-t.val) → (i,j) ∉ V := by
  obtain ⟨A,hA,h⟩ := blocked_indices D V
  refine ⟨A.image (fun t : ℕ => (t : ZMod D)),card_image_le.trans hA,?_⟩
  intro t ht
  apply h t.val t.val_lt.le
  intro mem
  exact ht (mem_image.mpr ⟨t.val,mem,ZMod.natCast_zmod_val t⟩)
#print axioms dirty_cover
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
