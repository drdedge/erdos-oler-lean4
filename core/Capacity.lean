import SixSites
import OpenDisk
import FaceCore

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

theorem LimitTest.face_capacity (Z : LimitTest n X Y g)
    {A : Finset Face} (hA : A.card = (islands X Y).card)
    (hf : ∀ u ∈ islands X Y, ∃ t ∈ A, InFace (X u) (Y u) t.1 t.2.1 t.2.2)
    (p : ℕ × ℕ) : (A.filter fun t => p ∈ cornersOf t).card ≤ 5 := by
  classical
  let S := islands X Y
  have existsFace (u) (hu : u ∈ S) := hf u hu
  choose! f member face using existsFace
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    by_contra ne
    have h := face i hi
    rw [eq] at h
    exact (not_lt_of_ge (Z.sep i j ne)) (h.close (face j hj) ((mem_islands i).mp hi))
  have eq : S.image f = A := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact member i hi
    · rw [card_image_of_injOn inj,hA]
  let T := S.filter fun i => p ∈ cornersOf (f i)
  have bound := open_disk_five T X Y ((p.1:ℝ)+p.2/2) (Real.sqrt 3*p.2/2) (by
    intro i hi
    obtain ⟨hs,hp⟩ := mem_filter.mp hi
    exact (face i hs).close (InFace.vertex hp) ((mem_islands i).mp hs))
    (fun i _ j _ ne => Z.sep i j ne)
  refine le_trans (card_le_card ?_) (card_image_le.trans bound : (T.image f).card ≤ 5)
  intro t ht
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  rw [← eq] at ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact mem_image_of_mem f (mem_filter.mpr ⟨hi,hp⟩)
#print axioms LimitTest.face_capacity
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
