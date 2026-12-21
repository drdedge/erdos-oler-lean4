import SixSites
import SevenCells
import OpenDisk

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

theorem LimitTest.seven_sites (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (hn : (islands X Y).Nonempty) :
    7 ≤ (islands X Y).card := by
  have six := Z.six_sites hm hn
  obtain ⟨A,hA,ha,hf⟩ := Z.face_family
  have hV := Z.vacancy_bound hm
  by_contra! he
  obtain ⟨⟨a,b⟩,common⟩ := seven_cells (V := vacancies n X Y) (by omega) ha (by omega)
  have five := open_disk_five (islands X Y) X Y ((a:ℝ)+b/2) (Real.sqrt 3*b/2) (by
    intro u hu
    obtain ⟨t,ht,face⟩ := hf u hu
    exact face.close (InFace.vertex (common t ht)) ((mem_islands u).mp hu))
    (fun i _ j _ hij => Z.sep i j hij)
  omega
#print axioms LimitTest.seven_sites
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
