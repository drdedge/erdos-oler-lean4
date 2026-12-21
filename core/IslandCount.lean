import Islands
import LatticeCommon
import WallLattice
import ExternalRows

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

/-- Every off-lattice site has at most one marked external constraint.
A wall excludes all contacts with lattice sites, and two distinct
lattice neighbors would force the site onto the lattice. -/
theorem LimitTest.external {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}
    (Z : LimitTest n X Y g) (ord : ∀ e ∈ g.2.2.2, e.1 < e.2)
    (i : Fin m) (hi : i ∈ islands X Y) : externalRows g (islands X Y) i ≤ 1 := by
  obtain ⟨bl,br,lr⟩ := Z.corners i hi
  have bad := (mem_islands i).mp hi
  have good (j : Fin m) (h : j ∉ islands X Y) : Crystal (X j) (Y j) :=
    Classical.byContradiction fun hn => h ((mem_islands j).mpr hn)
  have unit (j : Fin m) (e : (i,j) ∈ g.2.2.2 ∨ (j,i) ∈ g.2.2.2) :
      (X i-X j)^2+(Y i-Y j)^2 = 1 := by
    rcases e with h|h
    · exact (Z.pairEq i j h).1
    · linarith only [(Z.pairEq j i h).1]
  apply external_le_one hi ord bl br lr
  · intro j hj e
    have hn := fun hw => bad (lattice_wall (n := n) hw (good j hj) (unit j e))
    exact ⟨fun h => hn (.inl (Z.baseEq i h).1),
      fun h => hn (.inr (.inl (Z.leftEq i h).1)),
      fun h => hn (.inr (.inr (Z.rightEq i h).1))⟩
  · intro j hj e k hk f
    by_contra h
    exact bad (lattice_common (good j hj) (good k hk) (Z.sep j k h)
      (by linarith only [unit j e]) (by linarith only [unit k f]))
#print axioms LimitTest.external

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
