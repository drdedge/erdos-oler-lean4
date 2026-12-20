import FourGeometry

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- Use the endpoint itself when the edge is already critical, or when
the physical edge lies on the boundary and cannot fail a marked test. -/
structure Support (L : Walls M) (a b x : V) : Prop where
  nonneg : 0 ≤ L.defect x
  first : M.Adj x a
  second : x = b ∨ M.Adj x b
  blocks : ∀ X, x ∈ X → Failed L X a b → Cr L a b

omit [Fintype V] [Fintype I] [Fintype W] in
theorem support_exists {a b : V} (hb : 0 < L.defect b) (ab : M.Adj a b) :
    ∃ x, Support L a b x := by
  by_cases h : ∃ X, Failed L X a b ∧ ¬ Cr L a b
  · obtain ⟨X,h,hn⟩ := h
    obtain ⟨x,hx,xa,xb⟩ := h.regular hn
    exact ⟨x,hx,xa,.inr xb,fun _ hm hf => (hf.no _ hm xa xb).elim⟩
  · exact ⟨b,hb.le,M.adj_symm ab,.inl rfl,fun X _ hf =>
      by by_contra hn; exact h ⟨X,hf,hn⟩⟩

#print axioms support_exists

structure Path (L : Walls M) (a b c d : V) : Prop where
  pa : 0 < L.defect a
  pb : 0 < L.defect b
  pc : 0 < L.defect c
  pd : 0 < L.defect d
  ab : M.Adj a b
  bc : M.Adj b c
  cd : M.Adj c d
  ac : a ≠ c
  ad : a ≠ d
  bd : b ≠ d
  nac : ¬ M.Adj a c
  nad : ¬ M.Adj a d
  nbd : ¬ M.Adj b d

namespace Path
variable {a b c d x y z : V} (P : Path L a b c d)

omit [Fintype V] [Fintype I] [Fintype W] in
theorem rev (h : Path L a b c d) : Path L d c b a :=
  ⟨h.pd,h.pc,h.pb,h.pa,M.adj_symm h.cd,M.adj_symm h.bc,M.adj_symm h.ab,
    h.bd.symm,h.ad.symm,h.ac.symm,fun e => h.nbd (M.adj_symm e),
    fun e => h.nad (M.adj_symm e),fun e => h.nac (M.adj_symm e)⟩

#print axioms rev

omit [Fintype V] [Fintype I] [Fintype W] in
theorem local_support {X : Finset V} {u v : V} (s : Support L a b x)
    (hab : M.Adj a b) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X)
    (h : Failed L X u v)
    (hu : u = a ∨ u = b ∨ u = x) (hv : v = a ∨ v = b ∨ v = x) :
    same u v a b ∧ Cr L a b := by
  rcases s.second with eq|xb
  · subst x
    have e : same u v a b := by
      have := ne_adj h.edge
      unfold same
      grind
    refine ⟨e,s.blocks X hb ?_⟩
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  · exact (failed_triangle h ha hb hx hab s.first xb hu hv).elim

#print axioms local_support

set_option maxHeartbeats 1200000 in
include P in
theorem two (H : L.Tight) (sx : Support L a b x) (sy : Support L b c y)
    (sz : Support L d c z) :
    ∃ X : Finset V, a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ x ∈ X ∧ y ∈ X ∧ z ∈ X ∧
    (∀ u v, Failed L X u v →
      (same u v a b ∧ Cr L a b) ∨ (same u v b c ∧ Cr L b c) ∨
      (same u v d c ∧ Cr L d c) ∨ same u v x d ∨ same u v z a ∨ same u v x z) ∧
    ∃ u v w t, Failed L X u v ∧ Failed L X w t ∧ ¬same u v w t := by
  let X : Finset V := {a,b,c,d,x,y,z}
  have am : a ∈ X := by simp [X]
  have bm : b ∈ X := by simp [X]
  have cm : c ∈ X := by simp [X]
  have dm : d ∈ X := by simp [X]
  have xm : x ∈ X := by simp [X]
  have ym : y ∈ X := by simp [X]
  have zm : z ∈ X := by simp [X]
  have hm : 4 ≤ ∑ v ∈ X, L.defect v := by
    apply four_mass am bm cm dm (ne_adj P.ab) P.ac P.ad (ne_adj P.bc) P.bd
      (ne_adj P.cd) _ P.pa P.pb P.pc P.pd
    intro v hv
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hv
    have := sx.nonneg
    have := sy.nonneg
    have := sz.nonneg
    have := P.pa
    have := P.pb
    have := P.pc
    have := P.pd
    grind
  refine ⟨X,am,bm,cm,dm,xm,ym,zm,?_,two_failed H hm⟩
  intro u v h
  have hu := h.left
  have hv := h.right
  simp only [X,Finset.mem_insert,Finset.mem_singleton] at hu hv
  have e := h.edge
  have e' := M.adj_symm e
  have nab := P.nac
  have nad := P.nad
  have nbd := P.nbd
  have ab := P.ab
  have bc := P.bc
  have cd := P.cd
  have ba := M.adj_symm ab
  have cb := M.adj_symm bc
  have dc := M.adj_symm cd
  have f := local_support sx ab am bm xm h
  have g := local_support sy bc bm cm ym h
  have k := local_support sz dc dm cm zm h
  have bno := h.no b bm
  have cno := h.no c cm
  have bx : x = b ∨ M.Adj b x := sx.second.imp_right M.adj_symm
  have by' := M.adj_symm sy.first
  have cy : y = c ∨ M.Adj c y := sy.second.imp_right M.adj_symm
  have cz : z = c ∨ M.Adj c z := sz.second.imp_right M.adj_symm
  unfold same at *
  clear hm am bm cm dm xm ym zm
  grind (splits := 22) only

#print axioms two

omit [Fintype V] [Fintype I] [Fintype W] in
theorem reorient {X : Finset V} {u v : V} (f : Failed L X u v)
    (e : same u v a b) : Failed L X a b := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  · exact f.symm

#print axioms reorient

include P in
theorem detour (H : L.Tight) (centers : QuadCenters L) (sx : Support L a b x)
    {X : Finset V} (cm : c ∈ X) (f : Failed L X x d) :
    ∃ q, L.defect q = -2 ∧ M.Adj q b ∧ M.Adj q c ∧ M.Adj q d ∧ ¬ M.Adj q a := by
  have xb : M.Adj x b := sx.second.resolve_left (fun h => P.nbd (h ▸ f.edge))
  have xc : x ≠ c := by
    intro h
    exact P.nac (M.adj_symm (h ▸ sx.first))
  have nxc : ¬ M.Adj x c := fun h => f.no c cm (M.adj_symm h) P.cd
  obtain ⟨q,qx,qb,qc,qd⟩ := centers _ _ _ _ sx.nonneg P.pb.le P.pc.le P.pd.le
    xb P.bc P.cd (M.adj_symm f.edge) xc P.bd nxc P.nbd
  obtain ⟨hq,hn⟩ := center_degree H xb P.bc P.cd (M.adj_symm f.edge) xc P.bd qx qb qc qd
  refine ⟨q,hq,qb,qc,qd,?_⟩
  intro he
  have hm := mem_neighbors.mpr he
  rw [hn] at hm
  simp [(ne_adj sx.first).symm,ne_adj P.ab,P.ac,P.ad] at hm

#print axioms detour

include P in
theorem cross (H : L.Tight) (centers : QuadCenters L) (sx : Support L a b x)
    (sz : Support L d c z) {X : Finset V} (bm : b ∈ X) (cm : c ∈ X)
    (f : Failed L X x z) (hne : ¬same x z b c) : ∃ q, L.defect q = -2 := by
  have xc : x ≠ c := fun h => P.nac (M.adj_symm (h ▸ sx.first))
  have zb : z ≠ b := fun h => P.nbd (h ▸ sz.first)
  have bx : M.Adj b x := by
    rcases sx.second with h|h
    · subst x
      rcases sz.second with h|h
      · subst z
        exact (hne (.inl ⟨rfl,rfl⟩)).elim
      · exact (f.no c cm (M.adj_symm P.bc) (M.adj_symm h)).elim
    · exact M.adj_symm h
  have zc : M.Adj z c := sz.second.resolve_left (by
    rintro rfl
    exact f.no b bm bx P.bc)
  have nxc : ¬M.Adj x c := fun h => f.no c cm (M.adj_symm h) (M.adj_symm zc)
  have nbz : ¬M.Adj b z := fun h => f.no b bm bx h
  obtain ⟨q,qx,qb,qc,qz⟩ := centers _ _ _ _ sx.nonneg P.pb.le P.pc.le sz.nonneg
    (M.adj_symm bx) P.bc (M.adj_symm zc) (M.adj_symm f.edge) xc zb.symm nxc nbz
  exact ⟨q,(center_degree H (M.adj_symm bx) P.bc (M.adj_symm zc) (M.adj_symm f.edge)
    xc zb.symm qx qb qc qz).1⟩

#print axioms cross

include P in
theorem middle (H : L.Tight) (centers : QuadCenters L)
    (na : ¬Cr L a b) (nd : ¬Cr L c d) : Cr L b c ∧ ∃ q, L.defect q = -2 := by
  obtain ⟨x,sx⟩ := support_exists P.pb P.ab
  obtain ⟨y,sy⟩ := support_exists P.pc P.bc
  obtain ⟨z,sz⟩ := support_exists P.pc (M.adj_symm P.cd)
  obtain ⟨X,am,bm,cm,dm,_,_,_,cases,ex⟩ := P.two H sx sy sz
  have nd' : ¬Cr L d c := fun h => nd (cr_symm h)
  have basic {u v : V} (f : Failed L X u v) :
      (same u v b c ∧ Cr L b c) ∨ same u v x d ∨ same u v z a ∨ same u v x z := by
    specialize cases u v f
    tauto
  obtain ⟨u,v,w,t,fu,fw,hne⟩ := ex
  have deep {i j : V} (f : Failed L X i j) (h : ¬same i j b c) :
      ∃ q, L.defect q = -2 := by
    rcases basic f with k|k|k|k
    · exact (h k.1).elim
    · obtain ⟨q,hq,_⟩ := P.detour H centers sx cm (reorient f k)
      exact ⟨q,hq⟩
    · obtain ⟨q,hq,_⟩ := P.rev.detour H centers sz bm (reorient f k)
      exact ⟨q,hq⟩
    · exact P.cross H centers sx sz bm cm (reorient f k) (by unfold same at *; grind)
  have either : ¬same u v b c ∨ ¬same w t b c := by unfold same at *; grind
  refine ⟨?_,either.elim (deep fu) (deep fw)⟩
  by_contra h
  have simple {i j : V} (f : Failed L X i j) :
      (same i j x d ∧ Failed L X x d) ∨ (same i j z a ∧ Failed L X z a) ∨
      (same i j x z ∧ Failed L X x z) := by
    rcases basic f with k|k|k|k
    · exact (h k.2).elim
    · exact .inl ⟨k,reorient f k⟩
    · exact .inr (.inl ⟨k,reorient f k⟩)
    · exact .inr (.inr ⟨k,reorient f k⟩)
  have e₁ (h₁ : Failed L X x d) (e : Failed L X x z) : False :=
    e.no d dm (M.adj_symm h₁.edge) (M.adj_symm sz.first)
  have e₂ (h₂ : Failed L X z a) (e : Failed L X x z) : False :=
    e.no a am (M.adj_symm sx.first) (M.adj_symm h₂.edge)
  have both : Failed L X x d ∧ Failed L X z a := by
    have hu := simple fu
    have hw := simple fw
    unfold same at hu hw hne
    grind
  obtain ⟨i,hi,ib,ic,_,ia⟩ := P.detour H centers sx cm both.1
  obtain ⟨j,hj,jc,jb,ja,_⟩ := P.rev.detour H centers sz bm both.2
  have ne : i ≠ j := by rintro rfl; contradiction
  exact h ⟨i,j,two_common H P.bc ib ic jb jc ne,by omega,by omega⟩

#print axioms middle


/- At the critical end, any nonnegative witness on the far edge
missing the first endpoint forces the middle edge to be critical. -/
include P in
theorem end_bridge (H : L.Tight) (hab : Cr L a b) {q : V} (hq : 0 ≤ L.defect q)
    (qc : M.Adj q c) (qd : M.Adj q d) (nqa : ¬ M.Adj q a) : Cr L b c := by
  have sx : Support L a b b := ⟨P.pb.le,M.adj_symm P.ab,.inl rfl,fun _ _ _ => hab⟩
  obtain ⟨y,sy⟩ := support_exists P.pc P.bc
  have sz : Support L d c q := ⟨hq,qd,.inr qc,fun _ m f => (f.no q m qd qc).elim⟩
  obtain ⟨X,_,_,cm,_,_,_,qm,cases,u,v,w,t,f,g,hn⟩ := P.two H sx sy sz
  by_contra h
  have sole {i j : V} (k : Failed L X i j) : same i j a b := by
    rcases cases i j k with l|l|l|l|l|l
    · exact l.1
    · exact (h l.2).elim
    · exact ((reorient k l.1).no q qm qd qc).elim
    · exact (P.nbd (reorient k l).edge).elim
    · exact (nqa (reorient k l).edge).elim
    · exact ((reorient k l).no c cm (M.adj_symm P.bc) (M.adj_symm qc)).elim
  have hu := sole f
  have hw := sole g
  unfold same at hn hu hw
  grind

#print axioms end_bridge
end Path
end
end ErdosOlerCore.HighDefect
