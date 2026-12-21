import ContactAssembly
import DevelopedPacking

/-! Both cases may assume the same strict contact and wall conditions.
In the reflected case keep the link to the original maximizer. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open ErdosOlerCore ErdosOlerCore.Delaunay ErdosOlerCore.Exterior Normalized

def DevelopedAt (k n : ℕ) : Prop :=
  ∀ (m : ℕ) (L : ℝ) (P : Normalized m L), Critical k n P →
    (P.Full k →
      ∀ (T I : Type) [Fintype T] [Fintype I] (M : Mesh (Fin m) T I (Fin 3 × Fin (k-1)))
        (H : Walls M),
      Developed P.coord (Normalized.region L) P.Listed (L^2) (3*L) M H →
      2 ≤ posExcess H.defect → posExcess H.defect ≤ 4 →
      Assembly (Fin m) (L^2) (3*L)) ∧
    (∀ Q, WallFrame P Q → Q.strip.card + 1 = k →
      Fintype.card Q.Copies + 1 = k^2 → (∀ b, (Q.outsideWall b).strip.card = k) →
      ∀ (T I : Type) [Fintype T] [Fintype I] (M : Mesh Q.Copies T I (Fin 4 × Fin (k-1)))
        (H : Walls M),
      Developed Q.copyCoord (Normalized.rhombusRegion L) Q.RhombusListed (2*L^2) (4*L) M H →
      2 ≤ posExcess H.defect → posExcess H.defect ≤ 4 →
      Assembly Q.Copies (2*L^2) (4*L))

theorem reduce_to_critical_meshes
    (h : ∀ k : ℕ, 6 ≤ k → ∀ B : ℕ, ∃ n : ℕ, B < n ∧ DevelopedAt k n) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  apply reduce_to_scales
  intro k hk B
  obtain ⟨n,hn,hd⟩ := h k hk B
  refine ⟨n,hn,?_⟩
  intro m L P hc
  obtain ⟨tri,rh⟩ := hd m L P hc
  have hk4 : 4 ≤ k := by omega
  constructor
  · intro hf
    obtain ⟨T,I,hT,hI,M,H,D⟩ := P.triangle_developed hk4 hc.size hc.short hf
    exact tri hf T I M H D D.bounds.1 D.bounds.2
  · intro Q frame hn hq hw
    obtain ⟨T,I,hT,hI,M,H,D⟩ := Q.reflected_developed hk4 hc.size hc.short hn hq
    exact rh Q frame hn hq hw T I M H D D.bounds.1 D.bounds.2
#print axioms reduce_to_critical_meshes
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
