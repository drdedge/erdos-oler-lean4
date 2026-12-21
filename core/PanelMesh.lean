import PanelDevelopment
import TiltBound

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

theorem Circuit.indexed [Nonempty V] {L : ℝ} {k n : ℕ} [NeZero k] [NeZero n]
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
    U,ho,hi,hv,hL,?_⟩,hp,?_⟩
  · rw [hp]
    exact panelSucc_cycle
  · rw [hw,hp]
    exact d.links
  · rw [hF]
    exact P
  · change ∀ i, C.t (M.w i) = _
    rw [hw]
    exact C.t_w

#print axioms Circuit.indexed

/-- Keep the original physical mesh data, the matching exterior
lattice polygon, and both lower bounds used in the high-defect cases. -/
structure Developed [DecidableEq V] (z : V → Point) (K : Set Point)
    (listed : Face → Prop) (A B : ℝ) (M : Mesh V T I W) (L : Walls M) : Prop
    extends Realized z K listed A B M L where
  vacancy : ∃ u, Mesh.VacancyWalk L u
  lower : 2 ≤ posExcess L.defect
  pair : PairLower L
  triple : TripleLower L

variable [DecidableEq V] {M : Mesh V T I W} {L : Walls M}

theorem Realized.developed (R : Realized z K listed A B M L)
    {u : W → Eis} (walk : Mesh.VacancyWalk L u) : Developed z K listed A B M L :=
  ⟨R,⟨u,walk⟩,original_lower R.tight R.cycle walk,tilted_pair R.tight R.cycle walk,
    tilted_triple R.tight R.cycle walk⟩

#print axioms Realized.developed

theorem Developed.range (D : Developed z K listed A B M L)
    (model : posExcess L.defect = 4 → StripModel L)
    (geo : posExcess L.defect = 4 → LocalPlacements L) :
    posExcess L.defect = 2 ∨ posExcess L.defect = 3 := by
  have := D.toRealized.three_local D.pair D.triple model geo
  have := D.lower
  omega

#print axioms Developed.range

end
end ErdosOlerCore.Delaunay
