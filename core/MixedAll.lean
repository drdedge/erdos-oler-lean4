import RootWords
import DoubleStrip
import DevelopedPacking

/-!
# Mixed-sign developed arms in the two-unit case

Wang, Yue and Zeng, sections 6.1 and 6.3. The inputs are words on
paired banks of a rooted cut, with closure and signed area two.
Interior turns are unrestricted. Only the total displacement matters.
The words for degree-seven tips use the inverse of the degree-five
return rotation. This file does not assume any straight-line realization.
-/
namespace ErdosOlerCore.DefectClassification.Mixed

/-- True for a degree-five tip and false for a degree-seven tip. -/
def turn (neg : Bool) (p : Eis) :=
  if neg then back false p else back false (back false p)

def word (neg : Bool) (w : List Eis) := w ++ w.reverse.map (turn neg)

theorem bank (neg : Bool) (w : List Eis) :
    hexNorm (word neg w).sum = hexNorm w.sum ∧
    moment (word neg w) = if neg then hexNorm w.sum else -hexNorm w.sum := by
  have S : (w.reverse.map (turn neg)).sum = turn neg w.sum := by
    cases neg
    · change (w.reverse.map (back false ∘ back false)).sum = _
      rw [← List.map_map,sum_back,sum_back,List.sum_reverse]
      rfl
    · change (w.reverse.map (back false)).sum = _
      rw [sum_back,List.sum_reverse]
      rfl
  have A : moment (w.reverse.map (turn neg)) = -moment w := by
    cases neg
    · change moment (w.reverse.map (back false ∘ back false)) = _
      rw [← List.map_map,moment_back,moment_back,moment_reverse]
    · change moment (w.reverse.map (back false)) = _
      rw [moment_back,moment_reverse]
  rw [word,List.sum_append,moment_append,S,A]
  cases neg <;> constructor <;> simp [turn,back,rot60,hexNorm,eisCross] <;> ring

#print axioms bank

def trace (w : List Eis) : Prop := w.sum = 0 ∧ moment w = 2

/-- Two degree-seven leaves cannot be developed from a degree-four
root. This requires no length assumption and allows repeated steps. -/
theorem not_four (a b : List Eis) (h : trace (word false a ++ word false b)) : False := by
  obtain ⟨closed,area⟩ := h
  rw [List.sum_append] at closed
  rw [moment_append,(bank false a).2,(bank false b).2,
    eq_neg_of_add_eq_zero_right closed] at area
  simp only [Bool.false_eq_true,↓reduceIte,eisCross,Prod.fst_neg,Prod.snd_neg] at area
  linarith only [area,hexNorm_nonneg a.sum,hexNorm_nonneg b.sum]

#print axioms not_four

/-- The first two terminals have the sign opposite to the root.
The third has the root's sign. A cyclic shift can put it last. -/
def three (positive : Bool) (a b c : List Eis) : Prop :=
  trace (word positive a ++ word positive b ++ word (!positive) c)

theorem triangle {positive : Bool} {a b c : List Eis} (h : three positive a b c) :
    ∃ T : ℤ, 3 * |T| ≤ hexNorm a.sum + hexNorm b.sum + hexNorm c.sum ∧
      3 * T^2 = 4 * hexNorm a.sum * hexNorm b.sum -
        (hexNorm a.sum + hexNorm b.sum - hexNorm c.sum)^2 ∧
      (if positive then hexNorm a.sum + hexNorm b.sum - hexNorm c.sum
        else hexNorm c.sum - hexNorm a.sum - hexNorm b.sum) + T = 2 := by
  obtain ⟨closed,area⟩ := h
  rw [List.sum_append,List.sum_append] at closed
  let A := (word positive a).sum
  let B := (word positive b).sum
  have last : (word (!positive) c).sum = -(A+B) := eq_neg_of_add_eq_zero_right closed
  have X : hexNorm A = hexNorm a.sum := (bank _ _).1
  have Y : hexNorm B = hexNorm b.sum := (bank _ _).1
  have Z := (bank (!positive) c).1
  refine ⟨eisCross A B,?_,?_,?_⟩
  · rw [← X,← Y,← Z]
    exact chord_triangle _ _ _ closed
  · rw [← X,← Y,← Z,last]
    simp only [hexNorm,eisCross,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
    ring
  · rw [moment_append,moment_append,List.sum_append,last,
      (bank positive a).2,(bank positive b).2,(bank (!positive) c).2] at area
    have zero : eisCross (A+B) (-(A+B)) = 0 := by
      simp only [eisCross,Prod.fst_neg,Prod.snd_neg]
      ring
    rw [zero] at area
    change (_ + _ + eisCross A B + _ + 0 : ℤ) = 2 at area
    cases positive <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at area ⊢ <;>
      linarith

#print axioms triangle

end ErdosOlerCore.DefectClassification.Mixed

/-! Arithmetic restrictions on the three arms in Lemma 6.3. -/
namespace ErdosOlerCore.DefectClassification.Mixed
variable {a b c : List Eis}

/-- The first two arms lead to the opposite-sign terminals. -/
def apart (a b : List Eis) := 3 ≤ hexNorm a.sum ∧ 3 ≤ hexNorm b.sum

theorem lattice_small (p : Eis) (h : hexNorm p ≤ 6) :
    hexNorm p = 0 ∨ hexNorm p = 1 ∨ hexNorm p = 3 ∨ hexNorm p = 4 := by
  obtain ⟨x,y⟩ := p
  simp only [hexNorm] at h ⊢
  have hx : x^2 ≤ 8 := by linarith only [h,sq_nonneg (x+2*y)]
  have hy : y^2 ≤ 8 := by linarith only [h,sq_nonneg (y+2*x)]
  have ax : -2 ≤ x := by nlinarith
  have bx : x ≤ 2 := by nlinarith
  have ay : -2 ≤ y := by nlinarith
  have by' : y ≤ 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at h <;> norm_num

#print axioms lattice_small

/-- When both opposite-sign terminals are nonadjacent to a negative
root, its same-sign partner is farther than two unit steps away. -/
theorem negative_root (h : three false a b c) (far : apart a b) :
    5 ≤ hexNorm c.sum := by
  obtain ⟨T,bound,_,area⟩ := triangle h
  simp only [Bool.false_eq_true,↓reduceIte] at area
  obtain ⟨p,q⟩ := far
  linarith only [p,q,bound,area,le_abs_self T]

#print axioms negative_root

theorem negative_three (h : three false a b c) (far : apart a b) :
    7 ≤ hexNorm c.sum := by
  have h₅ := negative_root h far
  by_contra! h₆
  have := lattice_small c.sum (by omega)
  omega

#print axioms negative_three

/-- The area and determinant identities rule out two opposite-sign
arms of squared lengths three or four simultaneously. -/
theorem long_opposite (h : three true a b c) (far : apart a b) :
    7 ≤ hexNorm a.sum ∨ 7 ≤ hexNorm b.sum := by
  by_contra! small
  obtain ⟨T,_,det,area⟩ := triangle h
  simp only [↓reduceIte] at area
  obtain ⟨pa,pb⟩ := far
  have ap := lattice_small a.sum (by omega)
  have bp := lattice_small b.sum (by omega)
  have p : 3 = hexNorm a.sum ∨ 4 = hexNorm a.sum := by omega
  have q : 3 = hexNorm b.sum ∨ 4 = hexNorm b.sum := by omega
  have eq : T^2 - T + 1 = hexNorm a.sum * hexNorm b.sum := by
    rw [show hexNorm a.sum + hexNorm b.sum - hexNorm c.sum = 2-T by omega] at det
    linarith only [det]
  have up : hexNorm a.sum * hexNorm b.sum ≤ 16 := by
    rcases p with p|p <;> rcases q with q|q <;> rw [← p,← q] <;> decide
  have lo : -3 ≤ T := by nlinarith only [eq,up]
  have hi : T ≤ 4 := by nlinarith only [eq,up]
  have vals : T^2 - T + 1 = 9 ∨ T^2 - T + 1 = 12 ∨ T^2 - T + 1 = 16 := by
    rw [eq]
    rcases p with p|p <;> rcases q with q|q <;> rw [← p,← q] <;> decide
  interval_cases T <;> norm_num at vals

#print axioms long_opposite

/-- From a positive root neither a unit edge nor a short diagonal
of a unit rhombus can reach the other positive. -/
theorem positive_root (h : three true a b c) (far : apart a b) :
    4 ≤ hexNorm c.sum := by
  obtain ⟨T,bound,_,area⟩ := triangle h
  simp only [↓reduceIte] at area
  have deep := long_opposite h far
  obtain ⟨p,q⟩ := far
  rcases deep with e|e <;> linarith only [e,p,q,bound,area,neg_le_abs T]

#print axioms positive_root

end ErdosOlerCore.DefectClassification.Mixed

/-!
# Rooted cuts for four exceptional vertices

Only a shortest-route estimate for the same-sign tip is used. The
other two developed paths can be straight, or can go through a cone,
in which case their two nontrivial displacements turn by at most 60°.
We record just the resulting strict increase in squared norm.
-/
namespace ErdosOlerCore.DefectClassification.Mixed

def Far (w : List Eis) : Prop :=
  (2 ≤ w.length ∧ ∃ d, hexNorm d = 1 ∧ Sector d w) ∨
  (∃ p q : Eis, p ≠ 0 ∧ q ≠ 0 ∧ w.sum = p+q ∧ hexNorm p + hexNorm q < hexNorm (p+q))

theorem Far.lower {w : List Eis} (h : Far w) : 3 ≤ hexNorm w.sum := by
  rcases h with ⟨len,d,unit,sector⟩|⟨p,q,hp,hq,eq,gt⟩
  · have h := sector_norm unit sector
    have l : (2:ℤ) ≤ w.length := by exact_mod_cast len
    nlinarith only [l,h]
  · rw [eq]
    have a := hexNorm_pos_of_ne_zero hp
    have b := hexNorm_pos_of_ne_zero hq
    omega

#print axioms Far.lower

/-- The square of the length of a displacement made in at most two steps. -/
theorem two_steps {w : List Eis} (unit : ∀ z ∈ w, hexNorm z = 1) (len : w.length ≤ 2) :
    hexNorm w.sum ≤ 4 := by
  match w with
  | [] => norm_num [hexNorm]
  | [a] => simp [unit a (by simp)]
  | [a,b] =>
    have ha := unit a (by simp)
    have hb := unit b (by simp)
    have h := hexNorm_nonneg (a-b)
    rw [List.sum_cons,List.sum_singleton]
    simp only [hexNorm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at ha hb h ⊢
    linarith only [ha,hb,h]
  | _::_::_::_ => simp at len

#print axioms two_steps

variable {V : Type*}

/-- A choice of paired developments. The first two arms end at opposite
signs. The last arm reaches the other tip of the root's sign. -/
structure Frame (d : V → ℤ) (A : V → V → Prop) (x y u v : V) (positive : Bool) where
  a : List Eis
  b : List Eis
  c : List Eis
  contour : three positive a b c
  longA : ¬ A x u → Far a
  longB : ¬ A x v → Far b
  edge : A x y → c.length ≤ 1
  two : ∀ z, A x z → A z y → c.length ≤ 2
  unit : ∀ z ∈ c, hexNorm z = 1
  root : d x = if positive then 1 else -1

/-- Data needed for Lemmas 6.1 and 6.3, stated for both the original
and exchanged adjacency relations. Each choice of root may use its
own cut. Positive tips on a two-arm contour both have degree seven. -/
structure Cuts (d : V → ℤ) (A : V → V → Prop) : Prop where
  pair : ∀ u v z, u ≠ v → d u = 1 → d v = 1 → d z = -2 →
    ∃ a b, trace (word false a ++ word false b)
  plus : ∀ u v j k, u ≠ v → j ≠ k → d u = 1 → d v = 1 → d j = -1 → d k = -1 →
    (¬ ∃ x y, 0 < d x ∧ d y < 0 ∧ A x y) →
    Nonempty (Frame d A u v j k true)
  minus : ∀ u v j k, u ≠ v → j ≠ k → d u = 1 → d v = 1 → d j = -1 → d k = -1 →
    (¬ ∃ x y, 0 < d x ∧ d y < 0 ∧ A x y) →
    Nonempty (Frame d A j k u v false)

namespace Frame
variable {d : V → ℤ} {A : V → V → Prop} {x y u v : V}

theorem independent (F : Frame d A x y u v true) (xu : ¬ A x u) (xv : ¬ A x v) :
    ¬ A x y := by
  intro h
  have near := F.edge h
  have far := positive_root F.contour ⟨(F.longA xu).lower,(F.longB xv).lower⟩
  have unit := F.unit
  generalize F.c = w at near far unit
  match w with
  | [] => norm_num [hexNorm] at far
  | [a] => simp [unit a (by simp)] at far
  | _::_::_ => simp at near

#print axioms independent

theorem separate (F : Frame d A x y u v false) (xu : ¬ A x u) (xv : ¬ A x v)
    (z : V) (xz : A x z) : ¬ A z y := by
  intro zy
  have far := negative_root F.contour ⟨(F.longA xu).lower,(F.longB xv).lower⟩
  have near := two_steps F.unit (F.two z xz zy)
  omega

#print axioms separate
end Frame

end ErdosOlerCore.DefectClassification.Mixed

/-!
# Distinct negative sites and same-sign separation after one flip

Apply the developed arm calculations to a balanced defect function.
For a critical flip the balance and mass hypotheses come from the
original disk. No lower bound on individual negative defects is used.
-/
namespace ErdosOlerCore.DefectClassification.Mixed
open HighDefect
variable {V : Type*} [Fintype V] [DecidableEq V]
  {d : V → ℤ} {A : V → V → Prop} {u v : V}

omit [DecidableEq V] in
theorem negative_units (mass : posExcess d = 2) (zero : ∑ v, d v = 0) :
    posExcess (fun v => -d v) = 2 := by
  have e (v : V) : max (-d v) 0 = max (d v) 0 - d v := by omega
  unfold posExcess at *
  simp only [e,Finset.sum_sub_distrib,zero,sub_zero,mass]

#print axioms negative_units

theorem ones (mass : posExcess d = 2) (hu : 0 < d u) (hv : 0 < d v) (ne : u ≠ v) :
    d u = 1 ∧ d v = 1 := by
  have a := two_units _ mass hu hv ne u
  have b := two_units _ mass hu hv ne v
  simp only [hit,eq_self,or_true,true_or,↓reduceIte] at a b
  omega

#print axioms ones

theorem Cuts.distinct (G : Cuts d A) (mass : posExcess d = 2) (zero : ∑ v, d v = 0)
    (hu : 0 < d u) (hv : 0 < d v) (uv : u ≠ v) :
    ∃ i j, d i < 0 ∧ d j < 0 ∧ i ≠ j := by
  have neg := negative_units mass zero
  change (∑ v, max (-d v) 0) = 2 at neg
  have ex : ∃ z, d z < 0 := by
    by_contra! h
    have e (z : V) : max (-d z) 0 = 0 := by have := h z; omega
    simp [e] at neg
  obtain ⟨z,hz⟩ := ex
  by_contra h
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)] at neg
  · obtain ⟨a,b⟩ := ones mass hu hv uv
    obtain ⟨p,q,t⟩ := G.pair u v z uv a b (by omega)
    exact not_four _ _ t
  intro y _ yz
  have nonneg : 0 ≤ d y := le_of_not_gt fun hy => h ⟨y,z,hy,hz,yz⟩
  omega

#print axioms Cuts.distinct

theorem Cuts.separation (G : Cuts d A) (mass : posExcess d = 2) (zero : ∑ v, d v = 0)
    (sym : ∀ x y, A x y → A y x) (simple : ∀ x, ¬ A x x)
    (hu : 0 < d u) (hv : 0 < d v) (uv : u ≠ v)
    (untouched : ¬ ∃ x y, 0 < d x ∧ d y < 0 ∧ A x y) :
    (∀ a b, 0 < d a → 0 < d b → ¬ A a b) ∧
    ∀ j k z, d j < 0 → d k < 0 → j ≠ k → A z j → ¬ A z k := by
  have neg := negative_units mass zero
  have minus (i j) (hi : d i < 0) (hj : d j < 0) (ij : i ≠ j) :
      d i = -1 ∧ d j = -1 := by
    obtain ⟨a,b⟩ := ones neg (u:=i) (v:=j) (by simpa) (by simpa) ij
    omega
  constructor
  · intro a b ha hb ab
    have ne : a ≠ b := by rintro rfl; exact simple a ab
    obtain ⟨i,j,hi,hj,ij⟩ := G.distinct mass zero hu hv uv
    obtain ⟨l,r⟩ := ones mass ha hb ne
    obtain ⟨p,q⟩ := minus i j hi hj ij
    obtain ⟨F⟩ := G.plus a b i j ne ij l r p q untouched
    exact F.independent (fun e => untouched ⟨a,i,ha,hi,e⟩)
      (fun e => untouched ⟨a,j,ha,hj,e⟩) ab
  intro j k z hj hk jk zj zk
  obtain ⟨l,r⟩ := ones mass hu hv uv
  obtain ⟨p,q⟩ := minus j k hj hk jk
  obtain ⟨F⟩ := G.minus u v j k uv jk l r p q untouched
  exact F.separate (fun e => untouched ⟨u,j,hu,hj,sym _ _ e⟩)
    (fun e => untouched ⟨v,j,hv,hj,sym _ _ e⟩) z (sym _ _ zj) zk

#print axioms Cuts.separation

end ErdosOlerCore.DefectClassification.Mixed

/-!
# Two-sign contours on the original and exchanged disks

The remaining inputs here are existence of paired developments and
the row and placement data when opposite signs touch. These theorems
do not assume distinctness of the two negative tips or same-sign
separation; both follow from the contour calculations.
-/
namespace ErdosOlerCore.Delaunay
open HighDefect DefectClassification.Mixed
variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

/-- The four-exceptional-vertex step of Proposition 6.6.
In the untouched case the signed test charges four units. -/
theorem Walls.paired_touch (H : L.Tight) (mass : posExcess L.defect = 2)
    (G : Cuts L.defect M.Adj) {u v : V}
    (hu : 0 < L.defect u) (hv : 0 < L.defect v) (uv : u ≠ v) :
    ∃ a b, 0 < L.defect a ∧ L.defect b < 0 ∧ M.Adj a b := by
  by_contra none
  obtain ⟨i,j,hi,hj,ij⟩ := G.distinct mass (L.zero_sum H) hu hv uv
  obtain ⟨ind,sep⟩ := G.separation mass (L.zero_sum H) (fun _ _ => M.adj_symm)
    M.adj_irrefl hu hv uv none
  have bound : (∑ x ∈ ({u,v} : Finset V), L.defect x) -
      (∑ x ∈ ({i,j} : Finset V), L.defect x) ≤ 3 := by
    have p (x) (hx : x ∈ ({u,v} : Finset V)) : 0 < L.defect x := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    have q (x) (hx : x ∈ ({i,j} : Finset V)) : L.defect x < 0 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    apply L.independent_negative H
    · exact fun x hx y hy => ind x y (p _ hx) (p _ hy)
    · exact fun x hx y hy h => none ⟨x,y,p _ hx,q _ hy,h⟩
    intro e l r
    have hr := M.adj_dst (M.right e)
    rw [M.dst_right] at hr
    exact sep _ _ _ (q _ l) (q _ r) (M.opposite_ne e)
      (M.adj_symm (M.adj_src (M.left e))) (M.adj_symm hr)
  rw [Finset.sum_pair uv,Finset.sum_pair ij] at bound
  omega

#print axioms Walls.paired_touch

/-- A row description is needed only on a critical flip for which the
reduced signs touch. -/
def TouchRows (L : Walls M) : Prop :=
  ∀ (F : Move L) u v, 0 < F.d u → 0 < F.d v → u ≠ v → F.Touch →
    Nonempty (Rows F u v)

theorem Walls.strip_of_cuts (H : L.Tight) (hp : posExcess L.defect = 4)
    (cuts : ∀ F : Move L, Cuts F.d F.Adj) (rows : TouchRows L) :
    StripModel L where
  distinct := fun F _ _ hu hv ne =>
    (cuts F).distinct (F.mass hp) (F.balanced H) hu hv ne
  separation := fun F _ _ hu hv ne =>
    (cuts F).separation (F.mass hp) (F.balanced H) (fun _ _ => F.adj_symm)
      F.simple hu hv ne
  develop := rows

#print axioms Walls.strip_of_cuts

theorem Developed.three_of_cuts (D : Developed z K listed A B M L)
    (cuts : posExcess L.defect = 4 → ∀ F : Move L, Cuts F.d F.Adj)
    (rows : posExcess L.defect = 4 → TouchRows L)
    (geo : posExcess L.defect = 4 → LocalPlacements L) :
    posExcess L.defect ≤ 3 :=
  D.toRealized.three_local D.pair D.triple
    (fun hp => Walls.strip_of_cuts D.tight hp (cuts hp) (rows hp)) geo

#print axioms Developed.three_of_cuts
end ErdosOlerCore.Delaunay
