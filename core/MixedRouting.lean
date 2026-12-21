import MixedBanks

/-!
# Combinatorial input for the original two-positive case

These patterns have no coordinate or area parameters. Each is given by
a spanning cut, the order of its banks and fan sizes. Consecutive steps
are assigned one of two consecutive headings, as in the root patterns.
-/
namespace ErdosOlerCore.Delaunay.Mesh.Cut
noncomputable section
open DefectClassification DefectClassification.Mixed
variable {V T I W : Type} {M : Mesh V T I W} {L : Walls M} {C : Cut M}

def Ray.joins {neg : Bool} (R : Ray C L neg) (x y : V) : Prop :=
  M.origin R.first = x ∧ M.target (R.outward.getLast (by simp [outward])) = y

theorem Ray.remote {neg : Bool} {R : Ray C L neg} {x y : V}
    (ends : R.joins x y) (far : ¬ M.Adj x y) : 2 ≤ R.outward.length := by
  obtain ⟨a,b⟩ := ends
  by_cases h : R.rest = []
  · have ax := M.bank_adj R.first
    rw [a] at ax
    rw [← b] at far
    exact (far (by simpa [outward,h] using ax)).elim
  simp only [outward,List.length_cons]
  have := List.length_pos_iff.mpr h
  omega

#print axioms Ray.remote

variable [DecidableEq V] [Fintype T] [Fintype I] [Fintype W]

structure TwoBanks (L : Walls M) where
  cut : Cut M
  spans : cut.Spans L
  banks : Banks cut
  linked : cut.Linked L banks.route
  a : Ray cut L false
  b : Ray cut L false
  order : banks.route = a.route ++ b.route

structure ThreeBanks (L : Walls M) (x y i j : V) (pos : Bool) where
  cut : Cut M
  spans : cut.Spans L
  banks : Banks cut
  linked : cut.Linked L banks.route
  a : Ray cut L pos
  b : Ray cut L pos
  c : Ray cut L (!pos)
  order : banks.route = a.route ++ b.route ++ c.route
  first : a.joins x i
  second : b.joins x j
  short : M.Adj x y → c.outward.length ≤ 1
  via : ∀ z, M.Adj x z → M.Adj z y → c.outward.length ≤ 2

variable [Fintype V]
  {u : W → Eis}

theorem TwoBanks.closed (Q : TwoBanks L) (H : L.Tight)
    (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) (walk : VacancyWalk L u) :
    ∃ a b, Mixed.trace (word false a ++ word false b) := by
  obtain ⟨D⟩ := Q.cut.develop H cycle Q.spans walk.1
  obtain ⟨closed,area⟩ := Q.banks.identities D walk.1 Q.linked
  rw [Q.order,List.map_append,(Q.a.read D walk.1).1,(Q.b.read D walk.1).1] at closed area
  exact ⟨_,_,closed,area.trans walk.2⟩

#print axioms TwoBanks.closed

theorem ThreeBanks.frame {x y i j : V} {pos : Bool} (Q : ThreeBanks L x y i j pos)
    (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (walk : VacancyWalk L u) (root : L.defect x = if pos then 1 else -1) :
    Nonempty (Mixed.Frame L.defect M.Adj x y i j pos) := by
  obtain ⟨D⟩ := Q.cut.develop H cycle Q.spans walk.1
  obtain ⟨closed,area⟩ := Q.banks.identities D walk.1 Q.linked
  obtain ⟨a,_,fa⟩ := Q.a.read D walk.1
  obtain ⟨b,_,fb⟩ := Q.b.read D walk.1
  obtain ⟨c,unit,_⟩ := Q.c.read D walk.1
  rw [Q.order,List.map_append,List.map_append,a,b,c] at closed area
  refine ⟨⟨Q.a.steps D,Q.b.steps D,Q.c.steps D,⟨closed,area.trans walk.2⟩,
    fun e => fa (Ray.remote Q.first e),fun e => fb (Ray.remote Q.second e),
    ?_,?_,unit,root⟩⟩
  · simpa [Ray.steps] using Q.short
  simpa [Ray.steps] using Q.via

#print axioms ThreeBanks.frame
end
end ErdosOlerCore.Delaunay.Mesh.Cut

namespace ErdosOlerCore.Delaunay
open Mesh.Cut DefectClassification.Mixed
variable {V T I W : Type} [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] {M : Mesh V T I W} {L : Walls M}

/-- Pure incidence obligations for the unflipped disk. These are needed
only in the two-positive case, and the two three-ray patterns only for
a putative counterexample with no positive-negative edge. -/
structure MixedRouting (L : Walls M) : Prop where
  pair : ∀ u v z, u ≠ v → L.defect u = 1 → L.defect v = 1 → L.defect z = -2 →
    Nonempty (TwoBanks L)
  triple : ∀ u v i j, u ≠ v → i ≠ j →
    L.defect u = 1 → L.defect v = 1 → L.defect i = -1 → L.defect j = -1 →
    (¬ ∃ x y, 0 < L.defect x ∧ L.defect y < 0 ∧ M.Adj x y) →
    Nonempty (ThreeBanks L u v i j true) ∧ Nonempty (ThreeBanks L i j u v false)

variable [Fintype V]
  {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Developed.cuts_of_routes (D : Developed z K listed A B M L)
    (Q : MixedRouting L) : Cuts L.defect M.Adj := by
  obtain ⟨_,walk⟩ := D.vacancy
  constructor
  · intro u v i uv a b h
    exact (Q.pair u v i uv a b h).some.closed D.tight D.cycle walk
  · intro u v i j uv ij a b c d e
    exact (Q.triple u v i j uv ij a b c d e).1.some.frame D.tight D.cycle walk a
  intro u v i j uv ij a b c d e
  exact (Q.triple u v i j uv ij a b c d e).2.some.frame D.tight D.cycle walk c

#print axioms Developed.cuts_of_routes

theorem Developed.touch_of_routes (D : Developed z K listed A B M L)
    (Q : MixedRouting L) (mass : posExcess L.defect = 2)
    {u v : V} (hu : 0 < L.defect u) (hv : 0 < L.defect v) (uv : u ≠ v) :
    ∃ a b, 0 < L.defect a ∧ L.defect b < 0 ∧ M.Adj a b :=
  Walls.paired_touch D.tight mass (D.cuts_of_routes Q) hu hv uv

#print axioms Developed.touch_of_routes
end ErdosOlerCore.Delaunay
