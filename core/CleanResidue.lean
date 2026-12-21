import Mathlib

/-! # Additive constraints on projections in intact lattice rows -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

section Additive
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem clean_auxiliary (B : Finset G) (hs : 4 * B.card < Fintype.card G) (x z : G) :
    ∃ y : G, y ∉ B ∧ x+y ∉ B ∧ y+z ∉ B ∧ x+y+z ∉ B := by
  let X := B.image fun t => t-x
  let Z := B.image fun t => t-z
  let W := B.image fun t => t-z-x
  have h : (B ∪ X ∪ Z ∪ W).card < (univ : Finset G).card := by
    rw [card_univ]
    have hx : X.card ≤ B.card := card_image_le
    have hz : Z.card ≤ B.card := card_image_le
    have hw : W.card ≤ B.card := card_image_le
    have h₁ := card_union_le B X
    have h₂ := card_union_le (B ∪ X) Z
    have h₃ := card_union_le (B ∪ X ∪ Z) W
    omega
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_union, not_or] at hy
  refine ⟨y, hy.1.1.1, fun a => hy.1.1.2 ?_, fun a => hy.1.2 ?_, fun a => hy.2 ?_⟩
  · exact mem_image.mpr ⟨x+y, a, by abel⟩
  · exact mem_image.mpr ⟨y+z, a, by abel⟩
  · exact mem_image.mpr ⟨x+y+z, a, by abel⟩
#print axioms clean_auxiliary

theorem clean_zero (B : Finset G) (q : G → ℝ) (hs : 4 * B.card < Fintype.card G)
    (hr : ∀ x y, x ∉ B → y ∉ B → x+y ∉ B → q (x+y) = -q x - q y)
    (x : G) (hx : x ∉ B) : q x = 0 := by
  have eq (z : G) (hz : z ∉ B) : q x = q z := by
    obtain ⟨y, hy, hxy, hyz, hxyz⟩ := clean_auxiliary B hs x z
    have h := hr (x+y) z hxy hz hxyz
    rw [add_assoc] at hxyz h
    linarith only [h, hr x (y+z) hx hyz hxyz, hr x y hx hy hxy, hr y z hy hz hyz]
  obtain ⟨y, hy, hxy, _, _⟩ := clean_auxiliary B hs x x
  linarith only [eq y hy, eq (x+y) hxy, hr x y hx hy hxy]
#print axioms clean_zero
end Additive

section Exceptional
variable {D : ℕ}

def dirtyLifts (B : Finset (ZMod D)) : Finset ℕ := insert D (B.image ZMod.val)

theorem dirtyLifts_mem (B : Finset (ZMod D)) (a : ℕ) (ha : a ≤ D)
    (hb : (a : ZMod D) ∈ B) : a ∈ dirtyLifts B := by
  rcases ha.eq_or_lt with h | h
  · exact mem_insert.mpr (.inl h)
  · exact mem_insert.mpr (.inr (mem_image.mpr ⟨a, hb, by rw [ZMod.val_natCast,
      Nat.mod_eq_of_lt h]⟩))
#print axioms dirtyLifts_mem

def exceptionalSites (B : Finset (ZMod D)) : Finset (ℕ × ℕ) :=
  let P := dirtyLifts B ×ˢ dirtyLifts B
  P ∪ P.image (fun p => (p.1, p.2-p.1)) ∪ P.image (fun p => (p.2-p.1, p.1))

theorem exceptionalSites_card (B : Finset (ZMod D)) :
    (exceptionalSites B).card ≤ 3 * (B.card + 1)^2 := by
  have hl : (dirtyLifts B).card ≤ B.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  let P := dirtyLifts B ×ˢ dirtyLifts B
  have hP : P.card ≤ (B.card+1)^2 := by
    unfold P
    rw [card_product, pow_two]
    exact Nat.mul_le_mul hl hl
  exact (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) card_image_le).trans
    ((Nat.add_le_add (Nat.add_le_add hP (card_image_le.trans hP)) hP).trans (by omega)))
#print axioms exceptionalSites_card

theorem exceptionalSites_out (B : Finset (ZMod D)) (i j : ℕ) (h : i+j ≤ D)
    (hout : (i,j) ∉ exceptionalSites B) :
    ((i : ZMod D) ∉ B ∧ (j : ZMod D) ∉ B) ∨
    ((i : ZMod D) ∉ B ∧ ((i+j : ℕ) : ZMod D) ∉ B) ∨
    ((j : ZMod D) ∉ B ∧ ((i+j : ℕ) : ZMod D) ∉ B) := by
  have s (hi : (i : ZMod D) ∈ B) (hj : (j : ZMod D) ∈ B) : False :=
    hout (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_product.mpr
      ⟨dirtyLifts_mem B i (by omega) hi, dirtyLifts_mem B j (by omega) hj⟩)))))
  have t (hi : (i : ZMod D) ∈ B) (hs : ((i+j : ℕ) : ZMod D) ∈ B) : False :=
    hout (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr
      ⟨(i,i+j), mem_product.mpr ⟨dirtyLifts_mem B i (by omega) hi,
        dirtyLifts_mem B _ h hs⟩, by simp⟩)))))
  have u (hj : (j : ZMod D) ∈ B) (hs : ((i+j : ℕ) : ZMod D) ∈ B) : False :=
    hout (mem_union.mpr (.inr (mem_image.mpr
      ⟨(j,i+j), mem_product.mpr ⟨dirtyLifts_mem B j (by omega) hj,
        dirtyLifts_mem B _ h hs⟩, by simp⟩)))
  tauto
#print axioms exceptionalSites_out
end Exceptional
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
