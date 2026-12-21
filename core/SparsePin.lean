import DirtyCover
import PinProjection
import SixBounce
import VacantGrid

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

variable {D m : ℕ} [NeZero D] {X Y : Fin m → ℝ} {g : Pattern m}

theorem LimitTest.pin_clean (Z : LimitTest D X Y g) [Nonempty (Fin m)]
    (B : Finset (ZMod D)) (hs : 4 * B.card < D)
    (miss : ∀ t : ZMod D, t ∉ B → ∀ i j : ℕ,
      (i=t.val ∨ j=t.val ∨ i+j=t.val ∨ i=D-t.val ∨ j=D-t.val ∨ i+j=D-t.val) →
      (i,j) ∉ vacancies D X Y) :
    Z.c = 0 ∧ ∀ i j : ℕ, i+j ≤ D → (((i : ZMod D) ∉ B ∧ (j : ZMod D) ∉ B) ∨
      ((i : ZMod D) ∉ B ∧ ((i+j:ℕ) : ZMod D) ∉ B) ∨
      ((j : ZMod D) ∉ B ∧ ((i+j:ℕ) : ZMod D) ∉ B)) → ∀ u,
      X u = (i:ℝ)+j/2 → Y u = Real.sqrt 3*j/2 → Z.a u = 0 ∧ Z.b u = 0 := by
  classical
  have occupied (i j : ℕ) (hij : i+j ≤ D) (hv : (i,j) ∉ vacancies D X Y) :
      ∃ u, X u = (i:ℝ)+j/2 ∧ Y u = Real.sqrt 3*j/2 :=
    Classical.byContradiction fun h => hv (mem_filter.mpr ⟨(grid_mem _ _ _).mpr hij,h⟩)
  choose! f hf using occupied
  have row (t : ZMod D) (ht : t ∉ B) := Z.six_bounce f t.val_lt.le
    (fun i j h e => hf i j h (miss t ht i j e))
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset (ZMod D)).card by rw [card_univ,ZMod.card]; omega)
  refine ⟨(row t ht).1, ?_⟩
  intro i j hij he u hx hy
  have hv : (i,j) ∉ vacancies D X Y := fun h => (mem_filter.mp h).2 ⟨u,hx,hy⟩
  have eq : u = f i j := by
    by_contra ne
    have := Z.sep _ _ ne
    obtain ⟨h₁,h₂⟩ := hf i j hij hv
    rw [hx,hy,h₁,h₂] at this
    norm_num at this
  rw [eq]
  have hp := projection_clean B (fun x y => Z.a (f x y))
    (fun x y => Real.sqrt 3*Z.b (f x y)) hs (fun x h => (row x h).2) i j hij he
  exact ⟨hp.1,(mul_eq_zero.mp hp.2).resolve_left (by positivity)⟩
#print axioms LimitTest.pin_clean

theorem LimitTest.pin_from_cover (Z : LimitTest D X Y g) [Nonempty (Fin m)]
    (B : Finset (ZMod D)) (hs : 4 * B.card < D)
    (miss : ∀ t : ZMod D, t ∉ B → ∀ i j : ℕ,
      (i=t.val ∨ j=t.val ∨ i+j=t.val ∨ i=D-t.val ∨ j=D-t.val ∨ i+j=D-t.val) →
      (i,j) ∉ vacancies D X Y) :
    Z.c = 0 ∧ ∀ i j : ℕ, i+j ≤ D → (i,j) ∉ exceptionalSites B → ∀ u,
      X u = (i:ℝ)+j/2 → Y u = Real.sqrt 3*j/2 → Z.a u = 0 ∧ Z.b u = 0 := by
  obtain ⟨hc,H⟩ := Z.pin_clean B hs miss
  exact ⟨hc,fun i j h he => H i j h (exceptionalSites_out B i j h he)⟩
#print axioms LimitTest.pin_from_cover

omit [NeZero D] in
theorem LimitTest.sparse_c_zero (Z : LimitTest D X Y g) [Nonempty (Fin m)]
    (hs : 6 * (vacancies D X Y).card ≤ D) : Z.c = 0 := by
  classical
  obtain ⟨A,hA,miss⟩ := blocked_indices D (vacancies D X Y)
  obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (range (D+1)).card by rw [card_range]; omega)
  have htD := Nat.le_of_lt_succ (mem_range.mp ht)
  have occupied (i j : ℕ) (hij : i+j ≤ D) (hv : (i,j) ∉ vacancies D X Y) :
      ∃ u, X u = (i:ℝ)+j/2 ∧ Y u = Real.sqrt 3*j/2 :=
    Classical.byContradiction fun h => hv (mem_filter.mpr ⟨(grid_mem _ _ _).mpr hij,h⟩)
  choose! f hf using occupied
  exact (Z.six_bounce f htD (fun i j h e => hf i j h (miss t htD ht' i j e))).1
#print axioms LimitTest.sparse_c_zero

theorem LimitTest.sparse_pin (Z : LimitTest D X Y g) [Nonempty (Fin m)]
    (hs : 24 * (vacancies D X Y).card < D) :
    Z.c = 0 ∧ ∃ E : Finset (ℕ × ℕ), E.card ≤ 3 * (6*(vacancies D X Y).card+1)^2 ∧
      ∀ i j : ℕ, i+j ≤ D → (i,j) ∉ E → ∀ u,
        X u = (i:ℝ)+j/2 → Y u = Real.sqrt 3*j/2 → Z.a u = 0 ∧ Z.b u = 0 := by
  obtain ⟨B,hB,miss⟩ := dirty_cover D (vacancies D X Y)
  obtain ⟨hc,hp⟩ := Z.pin_from_cover B (by omega) miss
  exact ⟨hc, exceptionalSites B, (exceptionalSites_card B).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)), hp⟩
#print axioms LimitTest.sparse_pin
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
