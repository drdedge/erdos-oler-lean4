import DevelopedPacking

/-! The two remaining assembly problems on actual developed disks. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open ErdosOlerCore ErdosOlerCore.Delaunay ErdosOlerCore.Exterior

def TriangleDeveloped : Prop :=
  ∀ (k m : ℕ) (L : ℝ) (P : Normalized m L), 4 ≤ k → m = k*(k+1)/2-1 →
    L < (k : ℝ)-1 → (k : ℝ)-1-L < 1/4 → P.Full k →
    ∀ (T I : Type) [Fintype T] [Fintype I] (M : Mesh (Fin m) T I (Fin 3 × Fin (k-1)))
      (H : Walls M),
    Developed P.coord (Normalized.region L) P.Listed (L^2) (3*L) M H →
    2 ≤ posExcess H.defect → posExcess H.defect ≤ 4 →
    Assembly (Fin m) (L^2) (3*L)

/-- The analogous realization in a rhombus reflected across a short list. -/
def ReflectedDeveloped : Prop :=
  ∀ (k m : ℕ) (L : ℝ) (P : Normalized m L), 4 ≤ k → m = k*(k+1)/2-1 →
    L < (k : ℝ)-1 → (k : ℝ)-1-L < 1/4 → P.strip.card + 1 = k →
    Fintype.card P.Copies + 1 = k^2 → (∀ b, (P.outsideWall b).strip.card = k) →
    ∀ (T I : Type) [Fintype T] [Fintype I] (M : Mesh P.Copies T I (Fin 4 × Fin (k-1)))
      (H : Walls M),
    Developed P.copyCoord (Normalized.rhombusRegion L) P.RhombusListed (2*L^2) (4*L) M H →
    2 ≤ posExcess H.defect → posExcess H.defect ≤ 4 →
    Assembly P.Copies (2*L^2) (4*L)

theorem reduce_to_developed (tri : TriangleDeveloped) (rh : ReflectedDeveloped) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  apply reduce_to_assemblies
  · intro k m L P hk hm hL hδ hf
    obtain ⟨T,I,hT,hI,M,H,D⟩ := P.triangle_developed hk hm hL hf
    exact tri k m L P hk hm hL hδ hf T I M H D D.bounds.1 D.bounds.2
  · intro k m L P hk hm hL hδ hc hcard hw
    obtain ⟨T,I,hT,hI,M,H,D⟩ := P.reflected_developed hk hm hL hc hcard
    exact rh k m L P hk hm hL hδ hc hcard hw T I M H D D.bounds.1 D.bounds.2

#print axioms reduce_to_developed
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
