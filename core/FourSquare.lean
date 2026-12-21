import FourGeometry

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- A nonnegative site opposite a rim edge of a positive square. -/
def Outer (L : Walls M) (x : V) : Prop :=
  0 ≤ L.defect x ∧ ∃ a b, 0 < L.defect a ∧ 0 < L.defect b ∧
    M.Adj a b ∧ M.Adj x a ∧ M.Adj x b

structure Square (L : Walls M) : Prop where
  dominates : ∀ a b v, 0 < L.defect a → 0 < L.defect b → 0 < L.defect v →
    M.Adj a b → M.Adj a v ∨ M.Adj b v
  cyclic : ∀ a b c d, 0 < L.defect a → 0 < L.defect b → 0 < L.defect c → 0 < L.defect d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → M.Adj a b → M.Adj c d →
    (M.Adj b c ∧ M.Adj d a) ∨ (M.Adj b d ∧ M.Adj c a)

open Delaunay.Walls
omit [Fintype V] [Fintype I] [Fintype W] in
theorem square_of_pattern (h : Pattern L false c₄) : Square L := by
  obtain ⟨p,l,e⟩ := h
  constructor
  · intro a b v ha hb hv ab
    obtain ⟨i,rfl⟩ := l.all a ha
    obtain ⟨j,rfl⟩ := l.all b hb
    obtain ⟨k,rfl⟩ := l.all v hv
    have aux : ∀ i j k, linked c₄ i j = true →
        linked c₄ i k = true ∨ linked c₄ j k = true := by decide
    exact (aux i j k ((e i j).mp ab)).imp (e i k).mpr (e j k).mpr
  · intro a b c d ha hb hc hd ac ad bc bd ab cd
    obtain ⟨i,rfl⟩ := l.all a ha
    obtain ⟨j,rfl⟩ := l.all b hb
    obtain ⟨k,rfl⟩ := l.all c hc
    obtain ⟨r,rfl⟩ := l.all d hd
    have aux : ∀ i j k r, i ≠ k → i ≠ r → j ≠ k → j ≠ r →
        linked c₄ i j = true → linked c₄ k r = true →
        (linked c₄ j k = true ∧ linked c₄ r i = true) ∨
        (linked c₄ j r = true ∧ linked c₄ k i = true) := by decide
    simp only [e]
    exact aux i j k r (ne_of_apply_ne p ac) (ne_of_apply_ne p ad) (ne_of_apply_ne p bc)
      (ne_of_apply_ne p bd) ((e i j).mp ab) ((e k r).mp cd)

#print axioms square_of_pattern

/-- Disjoint opposite rim edges with touching exterior witnesses
force a second center across the intervening side. -/
theorem bridge_square (H : L.Tight) (centers : QuadCenters L) (hp : posExcess L.defect = 4)
    {a b c d x y : V} (ha : 0 < L.defect a) (hb : 0 < L.defect b)
    (hc : 0 < L.defect c) (hd : 0 < L.defect d)
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (da : M.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) (hx : 0 ≤ L.defect x) (hy : 0 ≤ L.defect y)
    (xa : M.Adj x a) (xb : M.Adj x b) (yc : M.Adj y c) (yd : M.Adj y d)
    (xy : M.Adj x y) (nxc : ¬M.Adj x c) (nby : ¬M.Adj b y) :
    Cr L b c := by
  obtain ⟨q,qa,qb,qc,qd⟩ := centers.positive H hp.ge a b c d ha hb hc hd ab bc cd da ac bd
  have px : ¬0 < L.defect x := fun h => L.triangle_free H hp.ge h ha hb xa ab (M.adj_symm xb)
  have xc : x ≠ c := fun he => px (he.symm ▸ hc)
  have by' : b ≠ y := by
    intro he
    exact L.triangle_free H hp.ge (he ▸ hb) hc hd yc cd (M.adj_symm yd)
  obtain ⟨r,rx,rb,rc,ry⟩ := centers _ _ _ _ hx hb.le hc.le hy xb bc (M.adj_symm yc)
    (M.adj_symm xy) xc by' nxc nby
  obtain ⟨hq,nq⟩ := center_degree H ab bc cd da ac bd qa qb qc qd
  obtain ⟨hr,_⟩ := center_degree H xb bc (M.adj_symm yc) (M.adj_symm xy)
    xc by' rx rb rc ry
  have ne : q ≠ r := by
    rintro rfl
    have hm := mem_neighbors.mpr rx
    rw [nq] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    grind
  exact ⟨q,r,two_common H bc qb qc rb rc ne,by omega,by omega⟩

#print axioms bridge_square

def Many (L : Walls M) := ∃ a b c d,
  0 < L.defect a ∧ 0 < L.defect b ∧ 0 < L.defect c ∧ 0 < L.defect d ∧
  Cr L a b ∧ Cr L c d ∧ ¬same a b c d

theorem Square.many (S : Square L) (H : L.Tight) (centers : QuadCenters L)
    (hp : posExcess L.defect = 4) : Many L := by
  classical
  let X := Finset.univ.filter fun v => 0 < L.defect v ∨ Outer L v
  have marked {v : V} (hv : 0 < L.defect v) : v ∈ X :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl hv⟩
  have hm : 4 ≤ ∑ v ∈ X, L.defect v := by
    rw [← hp]
    unfold posExcess
    apply le_of_eq
    have eq : ∑ v ∈ X, max (L.defect v) 0 = ∑ v, max (L.defect v) 0 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      exact max_eq_right (le_of_not_gt fun h => hv (marked h))
    rw [← eq]
    apply Finset.sum_congr rfl
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with h|h
    · exact max_eq_left h.le
    · exact max_eq_left h.1
  by_contra bad
  have clash {x y a b c d : V} (f : Failed L X x y) (pa : 0 < L.defect a)
      (pb : 0 < L.defect b) (pc : 0 < L.defect c) (pd : 0 < L.defect d)
      (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (da : M.Adj d a)
      (px : 0 ≤ L.defect x) (py : 0 ≤ L.defect y)
      (xa : M.Adj x a) (xb : M.Adj x b) (yc : M.Adj y c) (yd : M.Adj y d) : False := by
    have nxc : ¬M.Adj x c := fun h => f.no c (marked pc) (M.adj_symm h) (M.adj_symm yc)
    have nxd : ¬M.Adj d x := fun h => f.no d (marked pd) h (M.adj_symm yd)
    have nya : ¬M.Adj y a := fun h => f.no a (marked pa) (M.adj_symm xa) (M.adj_symm h)
    have nyb : ¬M.Adj b y := fun h => f.no b (marked pb) (M.adj_symm xb) h
    have ac : a ≠ c := fun e => nxc (e ▸ xa)
    have bd : b ≠ d := fun e => nyb (e.symm ▸ M.adj_symm yd)
    have h₁ := bridge_square H centers hp pa pb pc pd ab bc cd da ac bd px py
      xa xb yc yd f.edge nxc nyb
    have h₂ := bridge_square H centers hp pc pd pa pb cd da ab bc ac.symm bd.symm py px
      yc yd xa xb (M.adj_symm f.edge) nya nxd
    exact bad ⟨b,c,d,a,pb,pc,pd,pa,h₁,h₂,by
      have := ne_adj ab
      unfold same
      grind⟩
  have both {x y : V} (f : Failed L X x y) (ox : Outer L x) (oy : Outer L y) : False := by
    obtain ⟨px,a,b,pa,pb,ab,xa,xb⟩ := ox
    obtain ⟨py,c,d,pc,pd,cd,yc,yd⟩ := oy
    have ac : a ≠ c := fun h => f.no a (marked pa) (M.adj_symm xa) (h.symm ▸ M.adj_symm yc)
    have ad : a ≠ d := fun h => f.no a (marked pa) (M.adj_symm xa) (h.symm ▸ M.adj_symm yd)
    have bc : b ≠ c := fun h => f.no b (marked pb) (M.adj_symm xb) (h.symm ▸ M.adj_symm yc)
    have bd : b ≠ d := fun h => f.no b (marked pb) (M.adj_symm xb) (h.symm ▸ M.adj_symm yd)
    rcases S.cyclic _ _ _ _ pa pb pc pd ac ad bc bd ab cd with ⟨e,g⟩|⟨e,g⟩
    · exact clash f pa pb pc pd ab e cd g px py xa xb yc yd
    · exact clash f pa pb pd pc ab e (M.adj_symm cd) g px py xa xb yd yc
  have inner {x y : V} (f : Failed L X x y) : 0 < L.defect x := by
    rcases (Finset.mem_filter.mp f.left).2 with h|h
    · exact h
    rcases (Finset.mem_filter.mp f.right).2 with py|oy
    · obtain ⟨_,a,b,pa,pb,ab,xa,xb⟩ := h
      rcases S.dominates _ _ _ pa pb py ab with g|g
      · exact (f.no a (marked pa) (M.adj_symm xa) g).elim
      · exact (f.no b (marked pb) (M.adj_symm xb) g).elim
    · exact (both f h oy).elim
  have crit {x y : V} (f : Failed L X x y) : Cr L x y := by
    by_contra hn
    obtain ⟨z,hz,zx,zy⟩ := f.regular hn
    have ho : Outer L z := ⟨hz,x,y,inner f,inner f.symm,f.edge,zx,zy⟩
    exact f.no z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ho⟩) zx zy
  obtain ⟨a,b,c,d,f,g,ne⟩ := two_failed H hm
  exact bad ⟨a,b,c,d,inner f,inner f.symm,inner g,inner g.symm,crit f,crit g,ne⟩

#print axioms Square.many

end
end ErdosOlerCore.HighDefect
