import MixedAll
import CutSpokes

/-!
# Reading mixed-sign contours on the original tight disk

A pattern here consists only of banks, incidences and sector counts.
The atlas, closure, and signed area follow from the existing development
of a spanning cut. The patterns are sufficient conditions, not assertions
that all shortest routes pass through regular vertices.
-/
namespace ErdosOlerCore.Delaunay.Mesh.Cut
noncomputable section
open DefectClassification DefectClassification.Mixed
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M} {C : Cut M} {u : W → Eis}

/-- At a degree-seven tip the return step is rotated by four sixth-turns
from the outward step. A degree-five tip uses two sixth-turns. -/
theorem signed_tip (p : Eis) (negative : Bool) :
    (rot60^[if negative then 5 else 7]) (-p) = Mixed.turn negative p := by
  cases negative <;> ext <;>
    norm_num [Function.iterate_succ_apply,Mixed.turn,back,rot60]

#print axioms signed_tip

theorem signed_switch (p : Eis) (b c neg : Bool) :
    (rot60^[sectors c b]) (-Mixed.turn neg (aim p c)) = Mixed.turn neg (aim p b) := by
  have comm (i : Bool) : Mixed.turn neg (aim p i) = aim (Mixed.turn neg p) i := by
    cases i <;> cases neg <;> rfl
  rw [comm,comm,switch]

#print axioms signed_switch

inductive Marked (C : Cut M) (L : Walls M) (neg : Bool) :
    Bool → Bank I W → List (Bank I W) → Prop
  | stop {b e} (tip : Angle C L e (mate e) (if neg then 5 else 7)) :
    Marked C L neg b e []
  | more {b c e f t} (out : Angle C L e f (sectors b c))
      (ret : Angle C L (mate f) (mate e) (sectors c b))
      (tail : Marked C L neg c f t) : Marked C L neg b e (f :: t)

theorem Marked.decode {neg b : Bool} {e : Bank I W} {t : List (Bank I W)}
    (a : Marked C L neg b e t) (D : Atlas C u) (w : BoundaryWalk L u)
    {p : Eis} (head : D.dir e = aim p b) :
    ∀ r ∈ e::t, (D.dir r = p ∨ D.dir r = rot60 p) ∧
      D.dir (mate r) = Mixed.turn neg (D.dir r) := by
  have fits (b : Bool) : aim p b = p ∨ aim p b = rot60 p := by cases b <;> simp [aim]
  induction a with
  | @stop b e tip =>
    intro r hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨by rw [head]; exact fits b, (tip.fan D w).2.trans (signed_tip _ _)⟩
  | @more b c e f t out ret _ ih =>
    have next : D.dir f = aim p c := (out.fan D w).2.trans (by rw [head,switch])
    have tail := ih next
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · refine ⟨by rw [head]; exact fits b,?_⟩
      rw [(ret.fan D w).2,(tail f (by simp)).2,next,signed_switch,head]
    exact tail r h

#print axioms Marked.decode

structure Ray (C : Cut M) (L : Walls M) (neg : Bool) where
  first : Bank I W
  rest : List (Bank I W)
  index : Bool
  marked : Marked C L neg index first rest

namespace Ray
variable {neg : Bool} (R : Ray C L neg) (D : Atlas C u) (w : BoundaryWalk L u)
def outward := R.first :: R.rest
def route := R.outward ++ R.outward.reverse.map mate
def steps := R.outward.map D.dir

include w in
theorem read :
    R.route.map D.dir = word neg (R.steps D) ∧
    (∀ z ∈ R.steps D, hexNorm z = 1) ∧
    (2 ≤ R.outward.length → Far (R.steps D)) := by
  obtain ⟨i,hi⟩ := D.unit_dir w R.first
  obtain ⟨j,hj⟩ := sector_index i R.index
  have dec := R.marked.decode D w (hi.trans hj)
  refine ⟨?_,?_,?_⟩
  · rw [route,List.map_append,word,steps,← List.map_reverse,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    exact (dec x (List.mem_reverse.mp hx)).2
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨k,hk⟩ := D.unit_dir w x
    rw [hk,eisDir_unit]
  intro len
  refine .inl ⟨by simpa [steps],eisDir j,eisDir_unit j,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (dec x hx).1

#print axioms read
end Ray
end
end ErdosOlerCore.Delaunay.Mesh.Cut
