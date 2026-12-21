import Capacity
import SevenSites

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

def VacantCore (n : ℕ) (X Y : Fin m → ℝ) : Prop :=
  ∃ W ⊆ vacancies n X Y, ∃ B : Finset Face,
    8 ≤ W.card ∧ W.card ≤ B.card + 1 ∧ B.card ≤ (islands X Y).card ∧
    (∀ t ∈ B, cornersOf t ⊆ W) ∧
    (∀ p ∈ W, 2 ≤ (B.filter fun t => p ∈ cornersOf t).card ∧
      (B.filter fun t => p ∈ cornersOf t).card ≤ 5) ∧
    (∀ t ∈ B, ∃ u ∈ islands X Y, InFace (X u) (Y u) t.1 t.2.1 t.2.2)

theorem LimitTest.vacant_core (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (hn : (islands X Y).Nonempty) :
    VacantCore n X Y := by
  classical
  obtain ⟨A,hA,ha,hf⟩ := Z.face_family
  have hV := Z.vacancy_bound hm
  have ne : A.Nonempty := card_pos.mp (by rw [hA]; exact card_pos.mpr hn)
  obtain ⟨W,hw,B,hb,bne,bsize,inc,lo⟩ :=
    prune_faces (vacancies n X Y) A ha ne (by omega)
  have cap (p) : (B.filter fun t => p ∈ cornersOf t).card ≤ 5 :=
    (card_le_card (filter_subset_filter _ hb)).trans (Z.face_capacity hA hf p)
  have large : 8 ≤ W.card := by
    by_contra! h
    have six : 6 ≤ B.card := by
      by_contra! hs
      have := small_cells (V := W) (by omega) inc bne
      omega
    obtain ⟨p,allp⟩ := seven_cells (V := W) (by omega) inc six
    have he : (B.filter fun t => p ∈ cornersOf t) = B := filter_eq_self.mpr allp
    have := cap p
    rw [he] at this
    omega
  refine ⟨W,hw,B,large,bsize,(card_le_card hb).trans hA.le,inc,
    fun p hp => ⟨lo p hp,cap p⟩,?_⟩
  choose! f mem face using hf
  have inj : Set.InjOn f (islands X Y) := by
    intro i hi j hj eq
    by_contra e
    have h := face i hi
    rw [eq] at h
    exact (not_lt_of_ge (Z.sep i j e)) (h.close (face j hj) ((mem_islands i).mp hi))
  have full : (islands X Y).image f = A := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact mem i hi
    · rw [card_image_of_injOn inj,hA]
  intro t ht
  have h := hb ht
  rw [← full] at h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,hi,face i hi⟩
#print axioms LimitTest.vacant_core
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
