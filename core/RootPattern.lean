import CutSpokes

/-!
# Single-root combinatorics on a tight mesh

The remaining hypothesis uses only sides of the original finite
triangulation and counts of incident sectors. No lattice coordinates,
displacement or area of the cut, or developed link are required.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
open DefectClassification
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
  {C : Cut M} {u : W → Eis}

def origin (M : Mesh V T I W) (a : Bank I W) :=
  if a.2 then (M.ends a.1).2 else (M.ends a.1).1

def target (M : Mesh V T I W) (a : Bank I W) :=
  if a.2 then (M.ends a.1).1 else (M.ends a.1).2

theorem bank_adj (M : Mesh V T I W) (a : Bank I W) :
    M.Adj (M.origin a) (M.target a) := by
  have h (e : Edge I W) : M.Adj (M.ends e).1 (M.ends e).2 := by
    cases e
    · exact M.adj_side _
    · exact M.adj_side _
  unfold origin target
  split
  · exact M.adj_symm (h _)
  exact h _

#print axioms bank_adj

namespace Cut
namespace Spoke
variable (S : Spoke C L)

def terminal := M.target (S.path.getLast (by simp [path]))

def cost : ℤ := if S.four then 2 else 1

def UnitSpoke : Prop := S.rest = [] ∧ S.four = false

def GapCount (a b : Spoke C L) (n : ℕ) : Prop :=
  1 ≤ n ∧ Angle C L (mate a.first) b.first n

theorem unit_iff (D : Atlas C u) (walk : BoundaryWalk L u) :
    (S.leg D walk).rest = [] ∧ (S.leg D walk).four = false ↔ S.UnitSpoke := by
  simp [UnitSpoke,(S.data D walk).2.2.1,(S.data D walk).1]

#print axioms unit_iff

theorem gap_turn (p : Eis) {n : ℕ} (hn : 1 ≤ n) :
    (rot60^[n]) (-back false p) = (rot60^[n-1]) p := by
  obtain _ | n := n
  · omega
  rw [Function.iterate_succ_apply,Nat.succ_sub_one]
  have he : rot60 (-back false p) = p := by
    ext <;> simp [rot60,back]
  rw [he]

#print axioms gap_turn

theorem GapCount.read {a b : Spoke C L} {n : ℕ} (g : GapCount a b n)
    (D : Atlas C u) (walk : BoundaryWalk L u) (ha : a.UnitSpoke) :
    Gap (a.leg D walk) (b.leg D walk) n := by
  obtain ⟨i,hi⟩ := D.unit_dir walk a.first
  obtain ⟨j,hj⟩ := sector_index i a.initial
  have hc := (a.straight.read D walk (hi.trans hj)).2 a.first (by simp)
  rw [ha.2] at hc
  have he := (g.2.fan D walk).2
  rw [hc,gap_turn _ g.1] at he
  exact ⟨g.1,by rw [(b.data D walk).2.1,(a.data D walk).2.1,he]⟩

#print axioms GapCount.read

def Ordered (s : List (Spoke C L)) : Prop :=
  (∀ a ∈ s, a.UnitSpoke) →
  match s with
  | [a,b] => ∃ n m, GapCount a b n ∧ GapCount b a m ∧ n + m = 8
  | [a,b,c] => ∃ n m, GapCount a b n ∧ GapCount b c m ∧ n + m ≤ 9
  | _ => True

theorem Ordered.read {s : List (Spoke C L)} (ord : Ordered s) (D : Atlas C u)
    (walk : BoundaryWalk L u) : InOrder (s.map fun a => a.leg D walk) := by
  intro small
  have h (a : Spoke C L) (ha : a ∈ s) := (a.unit_iff D walk).mp (small _ (List.mem_map_of_mem ha))
  specialize ord h
  match s with
  | [] | [_] | _ :: _ :: _ :: _ :: _ => trivial
  | [a,b] | [a,b,_] =>
    obtain ⟨n,m,h1,h2,hs⟩ := ord
    exact ⟨n,m,h1.read D walk (h a (by simp)),h2.read D walk (h b (by simp)),hs⟩

#print axioms Ordered.read

end Spoke

variable [Fintype V] [Fintype T] [DecidableEq V]

structure Pattern (C : Cut M) (L : Walls M) where
  spokes : List (Spoke C L)
  base : ∀ a ∈ spokes, M.origin a.first = C.root
  order : Spoke.Ordered spokes
  banks : Banks C
  eq : banks.route = spokes.flatMap Spoke.circuit
  chain : C.Linked L banks.route
  distinct : (spokes.map Spoke.terminal).Nodup
  terminals : (spokes.map Spoke.terminal).toFinset = Finset.univ.filter (fun v => L.defect v < 0)
  deficit : ∀ a ∈ spokes, a.cost = -L.defect a.terminal

namespace Pattern
variable (P : Pattern C L) (D : Atlas C u) (w : BoundaryWalk L u)

def legs := P.spokes.map fun a => a.leg D w

theorem steps : excursions (P.legs D w) = P.banks.route.map D.dir := by
  rw [P.eq]
  unfold excursions legs
  generalize P.spokes = s
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append,ih,(a.data D w).2.2.2]

#print axioms steps

variable [Fintype I] [Fintype W]

theorem mass (H : L.Tight) : loss ((P.legs D w).map Leg.arm) = posExcess L.defect := by
  have aux (s : List (Spoke C L)) (sub : ∀ a ∈ s, a ∈ P.spokes) :
      loss ((s.map (fun a => a.leg D w)).map Leg.arm) =
      ((s.map Spoke.terminal).map (fun v => -L.defect v)).sum := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      have ha := P.deficit a (sub a (by simp))
      simp only [List.map_cons,List.sum_cons,loss,ih (fun b hb => sub b (by simp [hb])),
        Arm.deficit,Leg.arm,(a.data D w).1]
      exact congrArg (· + _) ha
  rw [legs,aux _ (fun _ h => h),← List.sum_toFinset _ P.distinct,P.terminals]
  exact negative_mass (L.graph H)

#print axioms mass

end Pattern
end Cut
end
end ErdosOlerCore.Delaunay.Mesh
