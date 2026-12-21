import ReflectPin
import Torque

/-! Count moving labels and localize each one on the grid. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m D : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

noncomputable def mobile (a b : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0

def Confined (D : ℕ) (X Y a b : Fin m → ℝ) : Prop :=
  let V := vacancies D X Y
  (mobile a b).Nonempty ∧
  (mobile a b \ islands X Y).card ≤ 3*(2*V.card+3)^2 ∧
  ∀ u ∈ mobile a b, ∀ i j : ℕ, i+j ≤ D →
    X u = (i:ℝ)+j/2 → Y u = Real.sqrt 3*j/2 →
    ∃ p ∈ V, Nat.dist i p.1 ≤ 4*V.card+6 ∧ Nat.dist j p.2 ≤ 4*V.card+6

theorem LimitTest.confined [NeZero D] (Z : LimitTest D X Y g)
    (hm : m+1 = (D+1)*(D+2)/2) (ne : (islands X Y).Nonempty)
    (big : 8*(vacancies D X Y).card+12 ≤ D) :
    Z.c = 0 ∧ Confined D X Y Z.a Z.b := by
  classical
  obtain ⟨hc,E,he,hp⟩ := Z.forest_pin hm ne (by omega)
  have move (u) (hu : u ∈ mobile Z.a Z.b) : Z.a u ≠ 0 ∨ Z.b u ≠ 0 := (mem_filter.mp hu).2
  obtain ⟨l,hl⟩ := Z.nonzero.resolve_left (by simp [hc])
  refine ⟨hc,⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩,?_,?_⟩
  · let S := mobile Z.a Z.b \ islands X Y
    have ex (u : Fin m) (hu : u ∈ S) : ∃ i j : ℕ, i+j ≤ D ∧
        X u = (i:ℝ)+j/2 ∧ Y u = Real.sqrt 3*j/2 := by
      apply lattice_inside_grid (Z.inside u)
      exact Classical.byContradiction fun h => (mem_sdiff.mp hu).2 ((mem_islands u).mpr h)
    choose! a b loc hx hy using ex
    apply le_trans _ he
    apply card_le_card_of_injOn (fun u => (a u,b u))
    · intro u hu
      by_contra out
      obtain ⟨x,y⟩ := hp _ _ (loc u hu) out u (hx u hu) (hy u hu)
      exact (move u (mem_sdiff.mp hu).1).elim (· x) (· y)
    · intro u hu v hv eq
      obtain ⟨e,d⟩ := Prod.mk.inj eq
      by_contra diff
      have h := Z.sep u v diff
      rw [hx u hu,hx v hv,hy u hu,hy v hv,e,d] at h
      norm_num at h
  · intro u hu i j ij x y
    by_contra! none
    have cl : Clear (vacancies D X Y) i j (4*(vacancies D X Y).card+6) := by
      intro p q a b c d mem
      have t := none (p,q) mem
      simp only [Nat.dist] at t
      omega
    obtain ⟨a,b⟩ := Z.reflect_pin hm ne ij big cl u x y
    exact (move u hu).elim (· a) (· b)
#print axioms LimitTest.confined
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
