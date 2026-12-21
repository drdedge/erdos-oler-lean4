import ForestLimit
import SparsePin
import AxisBudget

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {D m : ℕ} [NeZero D] {X Y : Fin m → ℝ} {g : Pattern m}

/-- Use all occupied faces before pruning, so their cardinality differs
from the number of vacancies by at most one in the needed direction. -/
theorem LimitTest.forest_cover (Z : LimitTest D X Y g)
    (hm : m+1 = (D+1)*(D+2)/2) (ne : (islands X Y).Nonempty) :
    ∃ B : Finset (ZMod D), B.card ≤ 2*((vacancies D X Y).card+1) ∧
      ∀ t : ZMod D, t ∉ B → ∀ i j : ℕ,
        (i=t.val ∨ j=t.val ∨ i+j=t.val ∨ i=D-t.val ∨ j=D-t.val ∨ i+j=D-t.val) →
        (i,j) ∉ vacancies D X Y := by
  classical
  obtain ⟨A,o,f,b,size,inc,_,inj,loc⟩ := Z.position_family ne
  have hA : A.Nonempty := card_pos.mp (size.symm ▸ card_pos.mpr ne)
  apply forest_dirty_cover D A _ inc (by rw [size];exact Z.vacancy_bound hm)
  apply occupied_forest hA (X ∘ o) (Y ∘ o) f b
  · exact fun t ht => (loc t ht).2
  · exact fun t ht u hu h => Z.sep _ _ (fun e => h (inj ht hu e))
#print axioms LimitTest.forest_cover

theorem LimitTest.forest_c_zero (Z : LimitTest D X Y g)
    (hm : m+1 = (D+1)*(D+2)/2) (ne : (islands X Y).Nonempty)
    (hs : 2*((vacancies D X Y).card+1) < D) : Z.c = 0 := by
  classical
  let : Nonempty (Fin m) := ⟨ne.choose⟩
  obtain ⟨B,hB,miss⟩ := Z.forest_cover hm ne
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset (ZMod D)).card by rw [card_univ,ZMod.card]; omega)
  have occ (i j : ℕ) (hij : i+j ≤ D) (hv : (i,j) ∉ vacancies D X Y) :
      ∃ u, X u = (i:ℝ)+j/2 ∧ Y u = Real.sqrt 3*j/2 :=
    Classical.byContradiction fun h => hv (mem_filter.mpr ⟨(grid_mem _ _ _).mpr hij,h⟩)
  choose! f hf using occ
  exact (Z.six_bounce f t.val_lt.le (fun i j h e => hf i j h (miss t ht i j e))).1
#print axioms LimitTest.forest_c_zero

theorem LimitTest.forest_pin (Z : LimitTest D X Y g)
    (hm : m+1 = (D+1)*(D+2)/2) (ne : (islands X Y).Nonempty)
    (hs : 8*((vacancies D X Y).card+1) < D) :
    Z.c = 0 ∧ ∃ E : Finset (ℕ × ℕ), E.card ≤ 3 * (2*(vacancies D X Y).card+3)^2 ∧
      ∀ i j : ℕ, i+j ≤ D → (i,j) ∉ E → ∀ u,
        X u = (i:ℝ)+j/2 → Y u = Real.sqrt 3*j/2 → Z.a u = 0 ∧ Z.b u = 0 := by
  let : Nonempty (Fin m) := ⟨ne.choose⟩
  obtain ⟨B,hB,miss⟩ := Z.forest_cover hm ne
  obtain ⟨hc,hp⟩ := Z.pin_from_cover B (by omega) miss
  exact ⟨hc,exceptionalSites B,(exceptionalSites_card B).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),hp⟩
#print axioms LimitTest.forest_pin
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
