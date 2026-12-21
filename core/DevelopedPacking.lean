import PanelMesh
import HighRealized

/-!
# Two to four positive units on the original packing meshes

No charts, cuts or ordering hypotheses are needed for this range.
The normalized packing hypotheses provide the triangular or reflected
boundary and permit an arbitrary batch of distinct critical flips.
-/
namespace ErdosOlerCore.Delaunay
open HighDefect HighDefect.FlipDeficit

variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Developed.bounds (D : Developed z K listed A B M L) :
    2 ≤ posExcess L.defect ∧ posExcess L.defect ≤ 4 :=
  ⟨D.lower,D.toRealized.high_bound D.pair D.triple⟩

#print axioms Developed.bounds

theorem Developed.batch_lower (D : Developed z K listed A B M L)
    {k : ℕ} (F : Fin k → Move L) (hd : Distinct F) :
    2 ≤ posExcess (batch F) := by
  obtain ⟨_,walk⟩ := D.vacancy
  exact tilted_lower D.tight D.cycle walk F hd

#print axioms Developed.batch_lower

theorem Developed.single (D : Developed z K listed A B M L)
    {C : Mesh.Cut M} (P : C.Pattern L)
    (hr : L.defect C.root = posExcess L.defect) (hp : posExcess L.defect ≤ 3) :
    posExcess L.defect = 2 ∧ ∀ v, L.defect v < 0 → L.defect v = -1 ∧ M.Adj C.root v := by
  obtain ⟨_,walk⟩ := D.vacancy
  obtain ⟨h,_,_,hn⟩ := P.classify D.tight D.cycle walk hr hp
  exact ⟨hr.symm.trans h,hn⟩

#print axioms Developed.single
end ErdosOlerCore.Delaunay

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore ErdosOlerCore.Delaunay
variable {m k : ℕ} {L : ℝ} (P : Normalized m L)

theorem triangle_developed (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hf : P.Full k) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh (Fin m) T I (Fin 3 × Fin (k-1))) (H : Walls M),
      Developed P.coord (region L) P.Listed (L^2) (3*L) M H := by
  obtain ⟨i,_⟩ := P.left
  have : Nonempty (Fin m) := ⟨i⟩
  let : NeZero (k-1) := ⟨by omega⟩
  have h := P.long_side hk hm hL
  obtain ⟨U⟩ := wall_count P hf.1
  obtain ⟨V⟩ := wall_count P.tilt hf.2.1
  obtain ⟨W⟩ := wall_count P.reverse.tilt hf.2.2
  obtain ⟨R,ho,hi,hv,hlink⟩ := P.triangle_region hk hm hL hf
  obtain ⟨_,hP⟩ := P.triangle_patch ho hi hv hlink
  have ht : (∑ _ : Fin 3, (3-(↑(1 : ℕ) : ℝ))) ≤ 6 := by norm_num
  obtain ⟨T,I,hT,hI,M,H,hr,hs,ht'⟩ :=
    (triangleCircuit h U V W).indexed (ErdosOlerCore.Delaunay.triangle_links h U V W) ht tri_area
      (by norm_num : (↑(3 : ℕ) : ℝ)*L = 3*L) (triangle_strict hk hm hL h)
      P.coord_injective ho hi hv hlink hP
  exact ⟨T,I,hT,hI,M,H,hr.developed (Mesh.triangle_walk hr.tight hk (by simpa using hm) hs ht')⟩

#print axioms triangle_developed

theorem reflected_developed (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hc : P.strip.card+1=k) (hc' : Fintype.card P.Copies + 1 = k^2) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh P.Copies T I (Fin 4 × Fin (k-1))) (H : Walls M),
      Developed P.copyCoord (rhombusRegion L) P.RhombusListed (2*L^2) (4*L) M H := by
  obtain ⟨i,_⟩ := P.left
  have : Nonempty P.Copies := ⟨Sum.inl i⟩
  let : NeZero (k-1) := ⟨by omega⟩
  have h := P.long_side hk hm hL
  obtain ⟨U⟩ := wall_count _ (P.outside_count hk hm hL hc false)
  obtain ⟨V⟩ := wall_count _ (P.outside_count hk hm hL hc true)
  obtain ⟨R,ho,hi,hv,hlink⟩ := P.reflected_region hk hm hL hc
  obtain ⟨_,hP⟩ := P.reflected_patch hk hm hL hc ho hi hv hlink
  have ht : (∑ i, (3-(rhoN i : ℝ))) ≤ 6 := by norm_num [rhoN,Fin.sum_univ_succ]
  obtain ⟨T,I,hT,hI,M,H,hr,hs,ht'⟩ :=
    (rhombusCircuit (P:=P) h U V).indexed (ErdosOlerCore.Delaunay.rhombus_links (P:=P) h U V) ht rho_area
      (by norm_num : (↑(4 : ℕ) : ℝ)*L = 4*L) (rhombus_strict P hk hm hL hc)
      P.copyCoord_injective ho hi hv hlink hP
  exact ⟨T,I,hT,hI,M,H,hr.developed (Mesh.rhombus_walk hr.tight hk hc' hs ht')⟩

#print axioms reflected_developed
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
