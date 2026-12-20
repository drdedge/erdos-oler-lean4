import HighRealized
import FourPath
import FourPairs
import FourSquare
import FourStar
import AfterFlip

/-! Reduction of §7.4 to the remaining two-unit strip placements.
All references to adjacency before a flip use the actual physical mesh. -/

namespace ErdosOlerCore.HighDefect
open Delaunay Delaunay.Walls
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- Inputs from the geometry of a two-unit complex, used only when the
two positive sites after a critical flip are known to be distinct. -/
structure ReducedFacts (L : Walls M) : Prop where
  distinct : ∀ (F : Move L) u v, 0 < F.d u → 0 < F.d v → u ≠ v →
    ∃ i j, F.d i < 0 ∧ F.d j < 0 ∧ i ≠ j
  separation : ∀ (F : Move L) u v, 0 < F.d u → 0 < F.d v → u ≠ v → F.Separated
  no_opposite : ∀ (F : Move L) u v z w, 0 < F.d u → 0 < F.d v → u ≠ v →
    F.Adj z w → F.Adj z u → F.Adj z v → F.Adj w u → F.Adj w v →
    M.Opposite z w u v → False
  regular_tip : ∀ (F : Move L) u v z, 0 < F.d u → 0 < F.d v → u ≠ v →
    F.Adj u v → F.Adj z u → F.Adj z v → F.d z = 0

namespace Move
variable (F : Move L)

omit [Fintype V] [Fintype I] [Fintype W] in
theorem away {u : V} (hu : 0 < L.defect u) (ha : u ≠ F.a) (hb : u ≠ F.b) :
    0 < F.d u := by
  have := (F.losses u).1
  rw [hit,ite_eq_right (not_or.mpr ⟨ha,hb⟩)] at this
  omega

#print axioms away

omit [Fintype V] [Fintype I] [Fintype W] in
theorem keep {u v : V} (hv : v ≠ F.a) (hv' : v ≠ F.b) (h : M.Adj u v) :
    F.Adj u v := .inl ⟨h,by unfold same; grind⟩

#print axioms keep

omit [Fintype V] [Fintype I] [Fintype W] in
theorem adj_symm {u v : V} (h : F.Adj u v) : F.Adj v u := by
  rcases h with ⟨e,k⟩|k
  · exact .inl ⟨M.adj_symm e,by unfold same at *; grind⟩
  · exact .inr (by unfold same at *; grind)

#print axioms adj_symm

omit [Fintype V] [Fintype I] [Fintype W] in
theorem still_negative {v : V} (h : L.defect v = -2) : F.d v < 0 := by
  have := (F.losses v).2
  unfold hit at this
  split at this <;> omega

#print axioms still_negative

theorem reaches (H : L.Tight) (facts : ReducedFacts L)
    {u v : V} (hu : 0 < F.d u) (hv : 0 < F.d v) (uv : u ≠ v)
    (persist : M.Adj u v → F.Adj u v) : F.Touch := by
  have sep := facts.separation F u v hu hv uv
  obtain ⟨i,j,hi,hj,ij⟩ := facts.distinct F u v hu hv uv
  by_cases he : M.Adj u v
  · by_contra hn
    exact (sep hn).1 u v hu hv (persist he)
  exact F.touch H sep hu hv hi hj uv ij he

#print axioms reaches
end Move

theorem star_excluded (H : L.Tight) (hp : posExcess L.defect = 4)
    (facts : ReducedFacts L) (S : StarGap L) : False := by
  obtain ⟨pa,pb,pc,pd⟩ := S.units
  obtain ⟨ab,ac,ad⟩ := S.spokes
  obtain ⟨bc,bd,cd⟩ := S.leaves
  obtain ⟨F,fa,fb⟩ := Move.of_cr (by omega : 0 < L.defect S.a)
    (by omega : 0 < L.defect S.b) S.critical
  have ca' : S.c ≠ F.a := by rw [fa]; exact (ne_adj ac).symm
  have cb' : S.c ≠ F.b := by rw [fb]; exact bc.symm
  have da' : S.d ≠ F.a := by rw [fa]; exact (ne_adj ad).symm
  have db' : S.d ≠ F.b := by rw [fb]; exact bd.symm
  have hc := F.away (by omega : 0 < L.defect S.c) ca' cb'
  have hd := F.away (by omega : 0 < L.defect S.d) da' db'
  obtain ⟨_,_,cz,_,dz⟩ := opposite_incidence S.opposite
  have az : M.Adj S.a S.z := by obtain ⟨i,h,_⟩ := S.opposite; exact ⟨_,h⟩
  have zb : S.z ≠ S.b := by
    intro h
    exact L.triangle_free H hp.ge (by omega : 0 < L.defect S.a)
      (by omega : 0 < L.defect S.c) (by omega : 0 < L.defect S.b)
      ac (h ▸ cz) (M.adj_symm ab)
  exact facts.no_opposite F _ _ _ _ hc hd cd
    (F.keep (by rw [fa]; exact (ne_adj az).symm) (by rw [fb]; exact zb) az)
    (F.keep ca' cb' ac) (F.keep da' db' ad)
    (F.keep ca' cb' (M.adj_symm cz)) (F.keep da' db' (M.adj_symm dz)) S.opposite

#print axioms star_excluded

theorem square_case_excluded (H : L.Tight) (hp : posExcess L.defect = 4)
    (centers : QuadCenters L) (facts : ReducedFacts L) (pat : Pattern L false c₄) : False := by
  obtain ⟨a,b,_,_,pa,pb,_,_,crit,_⟩ := (square_of_pattern pat).many H centers hp
  obtain ⟨F,fa,fb⟩ := Move.of_cr pa pb crit
  obtain ⟨p,l,e⟩ := pat
  obtain ⟨i,rfl⟩ := l.all a pa
  obtain ⟨j,rfl⟩ := l.all b pb
  have ab : M.Adj (p i) (p j) := by rw [← fa,← fb]; exact F.original
  have aux : ∀ i j, linked c₄ i j = true → ∃ k r,
      k ≠ i ∧ k ≠ j ∧ r ≠ i ∧ r ≠ j ∧
      linked c₄ j k = true ∧ linked c₄ k r = true ∧ linked c₄ r i = true := by decide
  obtain ⟨k,r,ki,kj,ri,rj,jk,kr,ri'⟩ := aux i j ((e i j).mp ab)
  have ca : p k ≠ F.a := by rw [fa]; exact l.inj.ne ki
  have cb : p k ≠ F.b := by rw [fb]; exact l.inj.ne kj
  have da : p r ≠ F.a := by rw [fa]; exact l.inj.ne ri
  have db : p r ≠ F.b := by rw [fb]; exact l.inj.ne rj
  have bc := (e _ _).mpr jk
  have cd := (e _ _).mpr kr
  have ds := (e _ _).mpr ri'
  obtain ⟨q,qa,qb,qc,qd⟩ := centers.positive H hp.ge _ _ _ _
    pa pb (l.pos k) (l.pos r) ab bc cd ds (l.inj.ne ki.symm) (l.inj.ne rj.symm)
  have hq := (center_degree H ab bc cd ds (l.inj.ne ki.symm) (l.inj.ne rj.symm)
    qa qb qc qd).1
  have h := facts.regular_tip F _ _ _ (F.away (l.pos k) ca cb)
    (F.away (l.pos r) da db) (ne_adj cd) (F.keep da db cd)
    (F.keep ca cb qc) (F.keep da db qd)
  exact (F.still_negative hq).ne h

#print axioms square_case_excluded

namespace Path
variable {a b c d : V} (P : Path L a b c d)

include P in
theorem far_tip (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (facts : ReducedFacts L) (crit : Cr L a b)
    {x y : V} (o : M.Opposite c d x y) :
    ∃ z, 0 ≤ L.defect z ∧ M.Adj z c ∧ M.Adj z d ∧ ¬ M.Adj z a := by
  obtain ⟨F,fa,fb⟩ := Move.of_cr P.pa P.pb crit
  have ca : c ≠ F.a := by rw [fa]; exact P.ac.symm
  have cb : c ≠ F.b := by rw [fb]; exact (ne_adj P.bc).symm
  have da : d ≠ F.a := by rw [fa]; exact P.ad.symm
  have db : d ≠ F.b := by rw [fb]; exact P.bd.symm
  have reg (z : V) (zc : M.Adj z c) (zd : M.Adj z d) (za : ¬M.Adj z a) :
      0 ≤ L.defect z := by
    have hz := facts.regular_tip F _ _ _ (F.away P.pc ca cb) (F.away P.pd da db)
      (ne_adj P.cd) (F.keep da db P.cd) (F.keep ca cb zc) (F.keep da db zd)
    by_contra! h
    obtain ⟨_,fx,_,fy,_⟩ := opposite_incidence F.edge
    rw [fa] at fx fy
    rcases (F.gains z h hz.ge).2 with rfl|rfl
    · exact za fx
    · exact za fy
  obtain ⟨xy,xc,xd,yc,yd⟩ := opposite_incidence o
  by_cases xa : M.Adj x a
  · by_cases ya : M.Adj y a
    · have nxy : ¬M.Adj x y := fun h =>
        ring_triangle H P.cd (M.adj_symm xc) (M.adj_symm yc) (M.adj_symm xd) h yd
      obtain ⟨q,qx,qa,qy,qc⟩ := quadrilateral_center H cycle xa (M.adj_symm ya)
        yc (M.adj_symm xc) xy P.ac nxy P.nac
      have qd : q ≠ d := fun h => P.nad (h ▸ M.adj_symm qa)
      exact (no_square_link H (by have := P.pc; omega : -1 ≤ L.defect c)
        (M.adj_symm xc) (M.adj_symm qc) (M.adj_symm yc) P.cd
        (M.adj_symm qx) qy yd (M.adj_symm xd) xy qd).elim
    · exact ⟨y,reg y yc yd ya,yc,yd,ya⟩
  · exact ⟨x,reg x xc xd xa,xc,xd,xa⟩

#print axioms far_tip

/- The boundary case needs no virtual witness. When cd is not an
interior edge it cannot be one of the two failed incidences. -/
include P in
theorem end_force (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (facts : ReducedFacts L) (crit : Cr L a b) : Cr L b c := by
  by_cases h : ∃ j k, M.Opposite c d j k
  · obtain ⟨j,k,ho⟩ := h
    obtain ⟨q,hq,qc,qd,nqa⟩ := P.far_tip H cycle facts crit ho
    exact P.end_bridge H crit hq qc qd nqa
  by_contra hm
  obtain ⟨y,sy⟩ := support_exists P.pc P.bc
  let X : Finset V := {a,b,c,d,y}
  have mass : 4 ≤ ∑ v ∈ X, L.defect v := by
    apply four_mass (by simp [X]) (by simp [X]) (by simp [X]) (by simp [X])
      (ne_adj P.ab) P.ac P.ad (ne_adj P.bc) P.bd (ne_adj P.cd) _ P.pa P.pb P.pc P.pd
    intro v hv
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact P.pa.le
    · exact P.pb.le
    · exact P.pc.le
    · exact P.pd.le
    · exact sy.nonneg
  have only (i : I) (hi : i ∈ M.unsupported X) :
      same (M.src (M.left i)) (M.dst (M.left i)) a b := by
    let u := M.src (M.left i)
    let v := M.dst (M.left i)
    have hu : u ∈ X := (Finset.mem_filter.mp hi).2.1
    have hv : v ∈ X := (Finset.mem_filter.mp hi).2.2.1
    have e : M.Adj u v := M.adj_side _
    have f : Failed L X u v := ⟨hu,hv,e,fun _ hz => L.unsupported_no_triangle H hi hz,
      fun hn => witness hn i (.inl ⟨rfl,rfl⟩)⟩
    have g := local_support sy P.bc (by simp [X]) (by simp [X]) (by simp [X]) f
    have n : ¬same u v c d := fun he => h ⟨_,_,i,he,.inl ⟨rfl,rfl⟩⟩
    have bno := f.no b (by simp [X])
    have cno := f.no c (by simp [X])
    have by' := M.adj_symm sy.first
    have cy : y = c ∨ M.Adj c y := sy.second.imp_right M.adj_symm
    have ba := M.adj_symm P.ab
    have cd := P.cd
    have e' := M.adj_symm e
    have nac := P.nac
    have nad := P.nad
    have nbd := P.nbd
    have ne := ne_adj e
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hu hv
    change same u v a b
    unfold same at *
    grind (splits := 18) only
  obtain ⟨i,hi,j,hj,ne⟩ := two_fail H mass
  have h₁ := only i hi
  have h₂ := only j hj
  unfold same at h₁ h₂
  exact ne (L.edge_unique H (by grind))

#print axioms end_force

end Path

/-- These five placements retain the local information on the original
physical mesh needed to identify the reduced strips. The independent
edges and short path are numbered as in the positive mask tables. -/
inductive Placement (L : Walls M) : V → V → V → V → Prop where
  | double (Q : EndDoubleCase L) : Placement L (Q.p 0) (Q.p 1) (Q.p 0) (Q.p 2)
  | matching (Q : MatchCase L) : Placement L (Q.p 0) (Q.p 1) (Q.p 2) (Q.p 3)
  | isolated (Q : ShortCase L) : Placement L (Q.p 0) (Q.p 1) (Q.p 2) (Q.p 3)
  | endpoint {a b c d : V} (P : Path L a b c d) (first : Cr L a b) (mid : Cr L b c) :
      Placement L a b c d
  | middle {a b c d : V} (P : Path L a b c d)
      (left : ¬Cr L a b) (mid : Cr L b c) (right : ¬Cr L c d)
      (deep : ∃ z, L.defect z = -2) : Placement L b c a d

structure StripInput (L : Walls M) where
  flip : Move L
  u : V
  v : V
  shape : Placement L flip.a flip.b u v
  left : 0 < flip.d u
  right : 0 < flip.d v
  ne : u ≠ v
  total : posExcess flip.d = 2
  zero : ∑ z, flip.d z = 0
  negatives : ∃ i j, flip.d i < 0 ∧ flip.d j < 0 ∧ i ≠ j
  touch : flip.Touch

theorem reach_strip (H : L.Tight) (hp : posExcess L.defect = 4) (facts : ReducedFacts L)
    {a b u v : V} (P : Placement L a b u v) (cr : Cr L a b)
    (pa : 0 < L.defect a) (pb : 0 < L.defect b) (pu : 0 < L.defect u)
    (pv : 0 < L.defect v) (ua : u ≠ a ∨ L.defect u = 2) (ub : u ≠ b)
    (va : v ≠ a) (vb : v ≠ b) (uv : u ≠ v) : Nonempty (StripInput L) := by
  obtain ⟨F,fa,fb⟩ := Move.of_cr pa pb cr
  have hu : 0 < F.d u := by
    rcases ua with h|h
    · exact F.away pu (by rw [fa]; exact h) (by rw [fb]; exact ub)
    have h' := (F.losses u).1
    unfold hit at h'
    split at h' <;> omega
  have va' : v ≠ F.a := by rw [fa]; exact va
  have vb' : v ≠ F.b := by rw [fb]; exact vb
  have hv := F.away pv va' vb'
  exact ⟨⟨F,u,v,by rw [fa,fb]; exact P,hu,hv,uv,F.mass hp,F.balanced H,
    facts.distinct F _ _ hu hv uv,F.reaches H facts hu hv uv (F.keep va' vb')⟩⟩

#print axioms reach_strip

theorem path_strip (H : L.Tight) (hp : posExcess L.defect = 4)
    (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (facts : ReducedFacts L) {a b c d : V} (P : Path L a b c d) :
    Nonempty (StripInput L) := by
  have endpoint {i j k l : V} (Q : Path L i j k l) (cr : Cr L i j) :
      Nonempty (StripInput L) := by
    exact reach_strip H hp facts (.endpoint Q cr (Q.end_force H cycle facts cr)) cr
      Q.pa Q.pb Q.pc Q.pd (.inl Q.ac.symm) (ne_adj Q.bc).symm Q.ad.symm Q.bd.symm (ne_adj Q.cd)
  by_cases h : Cr L a b
  · exact endpoint P h
  by_cases k : Cr L c d
  · exact endpoint P.rev (cr_symm k)
  obtain ⟨crit,deep⟩ := P.middle H (quad_centers H cycle) h k
  exact reach_strip H hp facts (.middle P h crit k deep) crit P.pb P.pc P.pa P.pd
    (.inl (ne_adj P.ab)) P.ac P.bd.symm (ne_adj P.cd).symm P.ad

#print axioms path_strip

theorem four_strip (H : L.Tight) (hp : posExcess L.defect = 4)
    (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (pair : PairLower L) (facts : ReducedFacts L) : Nonempty (StripInput L) := by
  have centers := quad_centers H cycle
  rcases four_shapes H hp with h|h|h|h|h|h|h
  · obtain ⟨Q⟩ := matching_case H centers h
    have pos := Q.labels.pos
    have ne := Q.labels.inj
    exact reach_strip H hp facts (.matching Q) Q.critical (pos 0) (pos 1) (pos 2) (pos 3)
      (.inl (ne.ne (by decide))) (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne (by decide))
      (ne.ne (by decide))
  · obtain ⟨Q⟩ := short_case H centers h
    have pos := Q.labels.pos
    have ne := Q.labels.inj
    exact reach_strip H hp facts (.isolated Q) Q.critical (pos 0) (pos 1) (pos 2) (pos 3)
      (.inl (ne.ne (by decide))) (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne (by decide))
      (ne.ne (by decide))
  · obtain ⟨p,l,e⟩ := h
    have pos := l.pos
    exact path_strip H hp cycle facts (a:=p 0) (b:=p 1) (c:=p 2) (d:=p 3)
      ⟨pos 0,pos 1,pos 2,pos 3,(e _ _).mpr (by decide),(e _ _).mpr (by decide),
        (e _ _).mpr (by decide),l.inj.ne (by decide),l.inj.ne (by decide),l.inj.ne (by decide),
        by rw [e]; decide,by rw [e]; decide,by rw [e]; decide⟩
  · exact (square_case_excluded H hp centers facts h).elim
  · obtain ⟨S⟩ := pattern_gap H hp h
    exact (star_excluded H hp facts S).elim
  · obtain ⟨Q⟩ := double_case H h
    have pos := Q.labels.pos
    have ne := Q.labels.inj
    exact reach_strip H hp facts (.double Q) Q.first (pos 0) (pos 1) (pos 0) (pos 2)
      (.inr (Q.labels.val 0)) (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne (by decide))
      (ne.ne (by decide))
  · exact (middle_excluded H pair h).elim

#print axioms four_strip

/-- It remains to realize the signed assignments, or exclude the
placement by the reduced strip geometry. -/
def StripTests (L : Walls M) : Prop :=
  StripInput L → Nonempty (Thirds L) ∨ Nonempty (Sixths L)

theorem four_excluded (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (pair : PairLower L) (facts : ReducedFacts L) (tests : StripTests L) :
    posExcess L.defect ≠ 4 := by
  intro hp
  obtain ⟨s⟩ := four_strip H hp cycle pair facts
  rcases tests s with Q|Q
  · exact Q.some.exclude H
  · exact Q.some.exclude H

#print axioms four_excluded
end
end ErdosOlerCore.HighDefect

namespace ErdosOlerCore.Delaunay
open HighDefect
variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Realized.three_bound (R : Realized z K listed A B M L)
    (pair : PairLower L) (triple : TripleLower L) (facts : posExcess L.defect = 4 → ReducedFacts L)
    (tests : posExcess L.defect = 4 → StripTests L) : posExcess L.defect ≤ 3 := by
  have := R.high_bound pair triple
  have h : posExcess L.defect ≠ 4 := fun hp =>
    four_excluded R.tight R.cycle pair (facts hp) (tests hp) hp
  omega

#print axioms Realized.three_bound

end ErdosOlerCore.Delaunay
