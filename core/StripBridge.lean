import StripGeometry
import PairPentagons

/-! Geometric placement obligations for the remaining strip cases.
The signed weight computations use the original physical incidences. -/

namespace ErdosOlerCore.HighDefect
open Delaunay Delaunay.Walls
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- The local strip placements from §7.4 after reducing to two units.
The two independent edges need no strip-coordinate hypothesis. -/
structure Layouts (L : Walls M) : Prop where
  double : ∀ (S : StripInput L) (Q : EndDoubleCase L),
    S.flip.a = Q.p 0 → S.flip.b = Q.p 1 → S.u = Q.p 0 → S.v = Q.p 2 →
    Nonempty (Buffer L {Q.p 0,Q.p 2})
  isolated : ∀ (S : StripInput L) (Q : ShortCase L),
    S.flip.a = Q.p 0 → S.flip.b = Q.p 1 → S.u = Q.p 2 → S.v = Q.p 3 →
    Nonempty (Buffer L {Q.p 1,Q.p 2,Q.p 3})
  middle : ∀ S : StripInput L, Path L S.u S.flip.a S.flip.b S.v →
    ¬Cr L S.u S.flip.a → ¬Cr L S.flip.b S.v → 0 ≤ S.flip.d S.flip.x ∧ 0 ≤ S.flip.d S.flip.y
  endpoint : ∀ S : StripInput L, Path L S.flip.a S.flip.b S.u S.v →
    Cr L S.flip.b S.u → Nonempty (HexLayout S)

theorem EndDoubleCase.exclude (Q : EndDoubleCase L) (H : L.Tight)
    (B : Buffer L {Q.p 0,Q.p 2}) : False := by
  have e := Q.edges
  have l := Q.labels
  apply B.exclude H
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> exact l.pos _
  · intro x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rw [e] <;> decide
  · norm_num [l.val,wt,l.inj.eq_iff]

#print axioms EndDoubleCase.exclude

theorem ShortCase.exclude (Q : ShortCase L) (H : L.Tight)
    (B : Buffer L {Q.p 1,Q.p 2,Q.p 3}) : False := by
  have e := Q.edges
  have l := Q.labels
  apply B.exclude H
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> exact l.pos _
  · intro x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rw [e] <;> decide
  · norm_num [l.val,wt,l.inj.eq_iff]

#print axioms ShortCase.exclude

theorem close_placement (H : L.Tight) (cyc : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (facts : ReducedFacts L) (geo : Layouts L) (S : StripInput L)
    {a b u v : V} (p : Placement L a b u v)
    (ha : S.flip.a = a) (hb : S.flip.b = b) (hu : S.u = u) (hv : S.v = v) : False := by
  cases p with
  | double Q =>
    obtain ⟨B⟩ := geo.double S Q ha hb hu hv
    exact Q.exclude H B
  | isolated Q =>
    obtain ⟨B⟩ := geo.isolated S Q ha hb hu hv
    exact Q.exclude H B
  | matching Q => exact match_excluded H cyc facts Q
  | endpoint P _ mid =>
    have hP : Path L S.flip.a S.flip.b S.u S.v := by rw [ha,hb,hu,hv]; exact P
    obtain ⟨G⟩ := geo.endpoint S hP (by rw [hb,hu]; exact mid)
    exact (G.realize H hP).some.exclude H
  | middle P left _ right deep =>
    obtain ⟨hx,hy⟩ := geo.middle S (by rw [ha,hb,hu,hv]; exact P)
      (by rw [hu,ha]; exact left) (by rw [hb,hv]; exact right)
    exact S.no_deep hx hy deep

#print axioms close_placement

end
end ErdosOlerCore.HighDefect

namespace ErdosOlerCore.Delaunay
open HighDefect

variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Realized.three_from_layouts (R : Realized z K listed A B M L)
    (pair : PairLower L) (triple : TripleLower L)
    (facts : posExcess L.defect = 4 → ReducedFacts L)
    (geo : posExcess L.defect = 4 → Layouts L) : posExcess L.defect ≤ 3 := by
  apply R.three_bound pair triple facts
  intro hp S
  exact (close_placement R.tight R.cycle (facts hp) (geo hp) S S.shape rfl rfl rfl rfl).elim

#print axioms Realized.three_from_layouts
end ErdosOlerCore.Delaunay
