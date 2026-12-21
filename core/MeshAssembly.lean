import PatchIndex
import WallCycle
import VacancyReduction

/-! From normalized corner packings to indexed tight wall meshes.

The realized mesh retains the original vertex coordinates, container,
closed physical face region, directed face indexing, edge matching and
the normalized area and perimeter of the reference polygon. The remaining
realization problem is the classification and removal of the vacancy
patch from this mesh. -/

namespace ErdosOlerCore.Delaunay

noncomputable section

variable {V T I W : Type} [Fintype V] [Fintype T] [Fintype I] [Fintype W]

/-- Geometric data available for constructing an exterior assembly. -/
structure Realized (z : V → Point) (K : Set Point) (listed : Face → Prop) (A B : ℝ)
    (M : Mesh V T I W) (L : Walls M) : Prop where
  tight : L.Tight
  area : 4 * L.area / Real.sqrt 3 = A
  perimeter : L.perimeter = B
  coordinates : M.coord = z
  injective : Function.Injective z
  container : M.K = K
  sites : M.S = Set.range z
  occurrences : Function.Bijective (fun c => (⟨M.face c,M.side_mem c⟩ : M.faces))
  cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j
  links : ∀ f, listed f → ∃ i, (f.a=z (M.w i) ∧ f.b=z (M.w (M.s i))) ∨
    (f.b=z (M.w i) ∧ f.a=z (M.w (M.s i)))
  front : ∃ U, IsOpen U ∧ U ⊆ convexHull ℝ (Set.range z) ∧ Set.range z ⊆ closure U ∧
    Triangulation.OnLinks (Set.range z) U listed ∧
    Triangulation.Patch K (Set.range z) U listed M.faces

variable {z : V → Point} {K U : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem BoundaryData.realized [Nonempty V] (d : BoundaryData z listed W A B)
    (hz : Function.Injective z) (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (Set.range z))
    (hv : Set.range z ⊆ closure U) (hL : Triangulation.OnLinks (Set.range z) U listed)
    {F : Finset Face} (P : Triangulation.Patch K (Set.range z) U listed F) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh V T I W) (L : Walls M), Realized z K listed A B M L := by
  obtain ⟨T,I,hT,hI,M,hz',hw,hs,hK,hS,hF,he⟩ :=
    P.index_geometry hz d.w d.s d.hw d.cycle d.O d.pos d.links
  obtain ⟨L,ht,ha,hb⟩ := d.realize M hz' hw hs
  refine ⟨T,I,hT,hI,M,L,ht,ha,hb,hz',hz,hK,hS,he,?_,?_,U,ho,hi,hv,hL,?_⟩
  · rw [hs]
    exact d.cycle
  · rw [hs,hw]
    exact d.links
  · rw [hF]
    exact P

#print axioms BoundaryData.realized

end
end ErdosOlerCore.Delaunay

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

open ErdosOlerCore.Delaunay
open ErdosOlerCore.Exterior

namespace Normalized

variable {m k : ℕ} {L : ℝ} (P : Normalized m L)

theorem coord_injective : Function.Injective P.coord := by
  intro i j h
  by_contra hn
  have hs : 1 ≤ ds (P.coord i) (P.coord j) := P.sep i j hn
  rw [h] at hs
  norm_num [ds] at hs

#print axioms coord_injective

theorem copyCoord_injective : Function.Injective P.copyCoord := by
  intro i j h
  by_contra hn
  have hs : 1 ≤ ds (P.copyCoord i) (P.copyCoord j) := P.copies_sep i j hn
  rw [h] at hs
  norm_num [ds] at hs

#print axioms copyCoord_injective

theorem triangle_realized (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hf : P.Full k)
    (d : BoundaryData P.coord (Listed P) (Fin 3 × Fin (k-1)) (L^2) (3*L)) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh (Fin m) T I (Fin 3 × Fin (k-1))) (H : Walls M),
      Realized P.coord (region L) (Listed P) (L^2) (3*L) M H := by
  obtain ⟨i,_⟩ := P.left
  have : Nonempty (Fin m) := ⟨i⟩
  obtain ⟨U,ho,hi,hv,hlink⟩ := P.triangle_region hk hm hL hf
  obtain ⟨_,hP⟩ := P.triangle_patch ho hi hv hlink
  exact d.realized P.coord_injective ho hi hv hlink hP

#print axioms triangle_realized

theorem reflected_realized (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hc : P.strip.card + 1 = k)
    (d : BoundaryData P.copyCoord (RhombusListed P) (Fin 4 × Fin (k-1)) (2*L^2) (4*L)) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh P.Copies T I (Fin 4 × Fin (k-1))) (H : Walls M),
      Realized P.copyCoord (rhombusRegion L) (RhombusListed P) (2*L^2) (4*L) M H := by
  obtain ⟨i,_⟩ := P.left
  have : Nonempty P.Copies := ⟨Sum.inl i⟩
  obtain ⟨U,ho,hi,hv,hlink⟩ := P.reflected_region hk hm hL hc
  obtain ⟨_,hP⟩ := P.reflected_patch hk hm hL hc ho hi hv hlink
  exact d.realized P.copyCoord_injective ho hi hv hlink hP

#print axioms reflected_realized

end Normalized

/-- The remaining triangle realization is restricted to an actual
normalized packing and its tight, geometrically realized mesh. -/
def TriangleRealization : Prop :=
  ∀ (k m : ℕ) (L : ℝ) (P : Normalized m L), 4 ≤ k → m = k*(k+1)/2-1 →
    L < (k : ℝ)-1 → (k : ℝ)-1-L < 1/4 → P.Full k →
    ∀ (T I : Type) [Fintype T] [Fintype I] (M : Mesh (Fin m) T I (Fin 3 × Fin (k-1)))
      (H : Walls M),
    Realized P.coord (Normalized.region L) P.Listed (L^2) (3*L) M H →
    Assembly (Fin m) (L^2) (3*L)

/-- The analogous realization in a rhombus reflected across a short list. -/
def ReflectedRealization : Prop :=
  ∀ (k m : ℕ) (L : ℝ) (P : Normalized m L), 4 ≤ k → m = k*(k+1)/2-1 →
    L < (k : ℝ)-1 → (k : ℝ)-1-L < 1/4 → P.strip.card + 1 = k →
    Fintype.card P.Copies + 1 = k^2 → (∀ b, (P.outsideWall b).strip.card = k) →
    ∀ (T I : Type) [Fintype T] [Fintype I] (M : Mesh P.Copies T I (Fin 4 × Fin (k-1)))
      (H : Walls M),
    Realized P.copyCoord (Normalized.rhombusRegion L) P.RhombusListed (2*L^2) (4*L) M H →
    Assembly P.Copies (2*L^2) (4*L)

theorem triangle_assembly
    (h : TriangleRealization) : TriangleAssembly := by
  intro k m L P hk hm hL hδ hf
  obtain ⟨d⟩ := triangle_cycle P hk hm hL hf
  obtain ⟨T,I,hT,hI,M,H,hr⟩ := P.triangle_realized hk hm hL hf d
  exact h k m L P hk hm hL hδ hf T I M H hr

#print axioms triangle_assembly

theorem reflected_assembly
    (h : ReflectedRealization) : ReflectedAssembly := by
  intro k m L P hk hm hL hδ hc hcard hw
  obtain ⟨d⟩ := rhombus_cycle P hk hm hL hc
  obtain ⟨T,I,hT,hI,M,H,hr⟩ := P.reflected_realized hk hm hL hc d
  exact h k m L P hk hm hL hδ hc hcard hw T I M H hr

#print axioms reflected_assembly

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
