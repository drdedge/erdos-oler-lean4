import CutWalk

/-!
# Reading paired shortest legs from face sectors

An outward path may switch between two adjacent lattice directions.
Its sector labels specify the lower or the higher of the two, with no
absolute orientation. At each internal vertex the two banks cross
complementary fans. Only the terminal has a nonzero defect.
-/

namespace ErdosOlerCore.Delaunay.Mesh.Cut
noncomputable section
open DefectClassification
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
  {C : Cut M} {u : W → Eis}

def sectors (b c : Bool) := 3 + c.toNat - b.toNat
def aim (p : Eis) (b : Bool) := if b then rot60 p else p

theorem switch (p : Eis) (b c : Bool) :
    (rot60^[sectors b c]) (-aim p b) = aim p c := by
  cases b <;> cases c <;> ext <;>
    norm_num [aim,sectors,Function.iterate_succ_apply,rot60]

#print axioms switch

theorem switch_back (p : Eis) (b c four : Bool) :
    (rot60^[sectors c b]) (-back four (aim p c)) = back four (aim p b) := by
  have commute (d : Bool) : back four (aim p d) = aim (back four p) d := by
    cases four <;> cases d <;> rfl
  rw [commute c,commute b,switch]

#print axioms switch_back

theorem tip_turn (p : Eis) (four : Bool) :
    (rot60^[if four then 4 else 5]) (-p) = back four p := by
  cases four <;> ext <;>
    norm_num [Function.iterate_succ_apply,back,rot60]

#print axioms tip_turn

theorem sector_index (i : Fin 6) (b : Bool) :
    ∃ j, eisDir i = aim (eisDir j) b := by
  cases b with
  | false => exact ⟨i,rfl⟩
  | true =>
    refine ⟨i-1,?_⟩
    change _ = rot60 _
    rw [eisDir_rot60,sub_add_cancel]

#print axioms sector_index

inductive Straight (C : Cut M) (L : Walls M) (four : Bool) :
    Bool → Bank I W → List (Bank I W) → Prop
  | terminal {b a} (h : Angle C L a (mate a) (if four then 4 else 5)) :
      Straight C L four b a []
  | extend {b c a d t} (out : Angle C L a d (sectors b c))
      (ret : Angle C L (mate d) (mate a) (sectors c b))
      (next : Straight C L four c d t) : Straight C L four b a (d :: t)

theorem Straight.read {b four : Bool} {a : Bank I W} {t : List (Bank I W)}
    (h : Straight C L four b a t) (D : Atlas C u) (walk : BoundaryWalk L u)
    {p : Eis} (he : D.dir a = aim p b) :
    Sector p ((a::t).map D.dir) ∧
    ∀ i ∈ a::t, D.dir (mate i) = back four (D.dir i) := by
  have fits (e : Bank I W) (j : Bool) (hj : D.dir e = aim p j) :
      D.dir e = p ∨ D.dir e = rot60 p := by
    cases j
    · exact .inl hj
    · exact .inr hj
  induction h with
  | @terminal b a tip =>
    have ht := (tip.fan D walk).2
    rw [tip_turn] at ht
    simpa [Sector] using And.intro (fits a b he) ht
  | @extend b c a d t out ret _ ih =>
    have hd := (out.fan D walk).2
    rw [he,switch] at hd
    obtain ⟨hs,hr⟩ := ih hd
    have ha := (ret.fan D walk).2
    rw [hr d (by simp),hd,switch_back,← he] at ha
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact fits a b he
      · exact hs v hm
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hm
      · exact ha
      · exact hr i hm

#print axioms Straight.read

structure Spoke (C : Cut M) (L : Walls M) where
  first : Bank I W
  rest : List (Bank I W)
  four : Bool
  initial : Bool
  straight : Straight C L four initial first rest

namespace Spoke

variable (S : Spoke C L) (D : Atlas C u) (walk : BoundaryWalk L u)

def path := S.first :: S.rest

def circuit := S.path ++ S.path.reverse.map mate

include walk in
theorem read :
    ∃ l : Leg, l.four = S.four ∧ eisDir l.first = D.dir S.first ∧
      l.rest = S.rest.map D.dir ∧ l.word = S.circuit.map D.dir := by
  obtain ⟨i,hi⟩ := D.unit_dir walk S.first
  obtain ⟨j,hj⟩ := sector_index i S.initial
  obtain ⟨hs,hb⟩ := S.straight.read D walk (hi.trans hj)
  have sh : ∃ k, Sector (eisDir k) (eisDir i :: S.rest.map D.dir) := by
    rw [← hi]
    exact ⟨j,hs⟩
  let l : Leg := ⟨i,S.rest.map D.dir,S.four,sh⟩
  refine ⟨l,rfl,hi.symm,rfl,?_⟩
  have he : l.steps = S.path.map D.dir := by
    change eisDir i :: _ = D.dir S.first :: _
    rw [← hi]
  rw [Leg.word,circuit,List.map_append,he,List.map_reverse,List.map_map,List.map_map]
  congr 1
  rw [← List.map_reverse]
  apply List.map_congr_left
  intro a ha
  exact (hb a (List.mem_reverse.mp ha)).symm

#print axioms read

def leg (S : Spoke C L) (D : Atlas C u) (w : BoundaryWalk L u) := (S.read D w).choose

include walk in
theorem data : (S.leg D walk).four = S.four ∧ eisDir (S.leg D walk).first = D.dir S.first ∧
    (S.leg D walk).rest = S.rest.map D.dir ∧ (S.leg D walk).word = S.circuit.map D.dir :=
  (S.read D walk).choose_spec

#print axioms data

end Spoke

end
end ErdosOlerCore.Delaunay.Mesh.Cut
