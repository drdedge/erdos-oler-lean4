import PanelMesh
import DefectReserve
import PanelHeight


/-!
# Preserve the lattice walk when realizing the boundary cycle

The circuit realizing a normalized packing fixes the panel order and
the reference sector counts. Retain them until the lattice vacancy
identity has been applied.
-/
namespace ErdosOlerCore.Delaunay
noncomputable section
open HighDefect HighDefect.FlipDeficit

variable {V T I W : Type} [Fintype V] [Fintype T] [Fintype I] [Fintype W]
  {z : V → Point} {K U : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Circuit.indexed_mass [Nonempty V] {L : ℝ} {k n : ℕ} [NeZero k] [NeZero n]
    (C : Circuit z L k n)
    (links : ∀ f, listed f → C.hasLink f)
    (ht : (∑ i, (3-(C.F.N i : ℝ))) ≤ 6)
    (ha : 4*(∑ i, L*wedge (C.F.P i) (C.F.D i))/Real.sqrt 3=A)
    (hb : k*L=B) (hs : A+B+2-2*Fintype.card V<2)
    (hz : Function.Injective z) (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (Set.range z))
    (hv : Set.range z ⊆ closure U) (hL : Triangulation.OnLinks (Set.range z) U listed)
    {F : Finset Face} (P : Triangulation.Patch K (Set.range z) U listed F) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh V T I (Fin k × Fin n)) (H : Walls M), Realized z K listed A B M H ∧
      k * Real.sqrt ((n-L)-(n-L)^2/4) ≤ ∑ i, H.u i ∧
      M.s = panelSucc k n ∧ ∀ i, H.t (M.w i) = if i.2 = 0 then C.F.N i.1 else 3 := by
  let d := C.data links ht ha hb hs
  obtain ⟨T,I,hT,hI,M,hz',hw,hp,hK,hS,hF,he⟩ :=
    P.index_geometry hz d.w d.s d.hw d.cycle d.O d.pos d.links
  change M.w = C.w at hw
  change M.s = panelSucc k n at hp
  have h1 := (congrArg (fun a => 4*a/Real.sqrt 3) (C.area M hz' hw hp)).trans ha
  have h2 := (C.perimeter M hz' hw hp).trans hb
  have tight : (C.walls M hz' hw hp).Tight := by
    constructor
    · rw [C.turns]; exact ht
    · unfold Walls.surplus containerSurplus
      rw [h1,h2]
      exact hs
  refine ⟨T,I,hT,hI,M,C.walls M hz' hw hp,⟨tight,h1,h2,hz',hz,hK,hS,he,?_,?_,
    U,ho,hi,hv,hL,?_⟩,C.height_mass M hz' hw hp,hp,?_⟩
  · rw [hp]
    exact panelSucc_cycle
  · rw [hw,hp]
    exact d.links
  · rw [hF]
    exact P
  · change ∀ i, C.t (M.w i) = _
    rw [hw]
    exact C.t_w

#print axioms Circuit.indexed_mass

end
end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay
variable {V T I W : Type} [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
  {M : Mesh V T I W} {L : Walls M} {z : V → Point} {K : Set Point}
  {listed : Face → Prop} {A B : ℝ}

theorem Developed.mass_bound (D : Developed z K listed A B M L)
    {a : ℝ} (ha : a ≤ ∑ i, L.u i) :
    max (0.9+(2*Real.sqrt 3-3.2)*a) (0.3*(posExcess L.defect : ℝ)+(2*Real.sqrt 3-2.6)*a)
      ≤ A+B+2-2*Fintype.card V := by
  have eq : L.surplus = A+B+2-2*Fintype.card V := by
    unfold Walls.surplus containerSurplus
    rw [D.area,D.perimeter]
  have hr : 1.7 ≤ Real.sqrt 3 := by nlinarith only [r_sq,r_pos]
  refine max_le ?_ ?_
  · have e := mul_le_mul_of_nonneg_left ha (by linarith only [hr] : 0 ≤ 2*Real.sqrt 3-3.2)
    linarith only [Walls.pair_reserve D.tight D.lower,eq,e]
  · have e := mul_le_mul_of_nonneg_left ha (by linarith only [hr] : 0 ≤ 2*Real.sqrt 3-2.6)
    linarith only [Walls.half_reserve D.tight,eq,e]
#print axioms Developed.mass_bound
end ErdosOlerCore.Delaunay

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore ErdosOlerCore.Delaunay
variable {m k : ℕ} {L : ℝ} (P : Normalized m L)

theorem triangle_mass (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hf : P.Full k) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh (Fin m) T I (Fin 3 × Fin (k-1))) (H : Walls M),
      Developed P.coord (region L) P.Listed (L^2) (3*L) M H ∧
      3 * Real.sqrt (((k:ℝ)-1-L)-((k:ℝ)-1-L)^2/4) ≤ ∑ i, H.u i := by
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
  obtain ⟨T,I,hT,hI,M,H,hr,hY,hs,ht'⟩ :=
    (triangleCircuit h U V W).indexed_mass (ErdosOlerCore.Delaunay.triangle_links h U V W) ht tri_area
      (by norm_num : (↑(3 : ℕ) : ℝ)*L = 3*L) (triangle_strict hk hm hL h)
      P.coord_injective ho hi hv hlink hP
  refine ⟨T,I,hT,hI,M,H,hr.developed (Mesh.triangle_walk hr.tight hk (by simpa using hm) hs ht'),?_⟩
  simpa only [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,Nat.cast_ofNat] using hY

#print axioms triangle_mass

theorem reflected_mass (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hc : P.strip.card+1=k) (hc' : Fintype.card P.Copies + 1 = k^2) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh P.Copies T I (Fin 4 × Fin (k-1))) (H : Walls M),
      Developed P.copyCoord (rhombusRegion L) P.RhombusListed (2*L^2) (4*L) M H ∧
      4 * Real.sqrt (((k:ℝ)-1-L)-((k:ℝ)-1-L)^2/4) ≤ ∑ i, H.u i := by
  obtain ⟨i,_⟩ := P.left
  have : Nonempty P.Copies := ⟨Sum.inl i⟩
  let : NeZero (k-1) := ⟨by omega⟩
  have h := P.long_side hk hm hL
  obtain ⟨U⟩ := wall_count _ (P.outside_count hk hm hL hc false)
  obtain ⟨V⟩ := wall_count _ (P.outside_count hk hm hL hc true)
  obtain ⟨R,ho,hi,hv,hlink⟩ := P.reflected_region hk hm hL hc
  obtain ⟨_,hP⟩ := P.reflected_patch hk hm hL hc ho hi hv hlink
  have ht : (∑ i, (3-(rhoN i : ℝ))) ≤ 6 := by norm_num [rhoN,Fin.sum_univ_succ]
  obtain ⟨T,I,hT,hI,M,H,hr,hY,hs,ht'⟩ :=
    (rhombusCircuit (P:=P) h U V).indexed_mass (ErdosOlerCore.Delaunay.rhombus_links (P:=P) h U V) ht rho_area
      (by norm_num : (↑(4 : ℕ) : ℝ)*L = 4*L) (rhombus_strict P hk hm hL hc)
      P.copyCoord_injective ho hi hv hlink hP
  refine ⟨T,I,hT,hI,M,H,hr.developed (Mesh.rhombus_walk hr.tight hk hc' hs ht'),?_⟩
  simpa only [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,Nat.cast_ofNat] using hY

#print axioms reflected_mass
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
