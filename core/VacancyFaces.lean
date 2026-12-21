import VacantGrid
import GridNear

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

theorem LimitTest.face_empty (Z : LimitTest n X Y g)
    {u : Fin m} (hu : u ∈ islands X Y) {i j : ℕ} {up : Bool}
    (bound : i+j+1+(if up then 0 else 1) ≤ n)
    (h : InFace (X u) (Y u) i j up) :
    cell i j up ⊆ vacancies n X Y := by
  classical
  rintro ⟨a,b⟩ hab
  have inside : a+b ≤ n := by
    exact cell_bound bound hab
  apply mem_filter.mpr
  refine ⟨(grid_mem _ _ _).mpr inside,?_⟩
  rintro ⟨v,hx,hy⟩
  change X v = (a:ℝ)+b/2 at hx
  change Y v = Real.sqrt 3*b/2 at hy
  have off := (mem_islands u).mp hu
  have ne : u ≠ v := by
    rintro rfl
    exact off ⟨a,b,by push_cast; exact hx,by push_cast; exact hy⟩
  have hv : InFace (X v) (Y v) i j up := by
    rw [hx,hy]
    exact InFace.vertex hab
  exact (not_lt_of_ge (Z.sep u v ne)) (h.close hv off)
#print axioms LimitTest.face_empty

theorem LimitTest.face_family (Z : LimitTest n X Y g) :
    ∃ A : Finset (ℕ × ℕ × Bool), A.card = (islands X Y).card ∧
      (∀ t ∈ A, cell t.1 t.2.1 t.2.2 ⊆ vacancies n X Y) ∧
      ∀ u ∈ islands X Y, ∃ t ∈ A, InFace (X u) (Y u) t.1 t.2.1 t.2.2 := by
  classical
  have ex (u) (hu : u ∈ islands X Y) :=
    grid_face (Z.inside u) ((mem_islands u).mp hu)
  choose! a b o bound face using ex
  let f := fun u => (a u,b u,o u)
  refine ⟨(islands X Y).image f,card_image_of_injOn ?_,?_,?_⟩
  · intro u hu v hv eq
    by_contra ne
    obtain ⟨ha,hb,ho⟩ : a u = a v ∧ b u = b v ∧ o u = o v := by
      simpa [f] using eq
    have fv := face v hv
    rw [← ha,← hb,← ho] at fv
    exact (not_lt_of_ge (Z.sep u v ne))
      ((face u hu).close fv ((mem_islands u).mp hu))
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact Z.face_empty hu (bound u hu) (face u hu)
  · intro u hu
    exact ⟨f u,mem_image_of_mem f hu,face u hu⟩
#print axioms LimitTest.face_family
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
