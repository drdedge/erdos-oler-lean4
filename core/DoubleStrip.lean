import ReducedRows

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

namespace Rows
variable {F : Move L} {u v : V}

def Central (R : Rows F u v) (x : V) : Prop :=
  R.row x = 0 ∧ R.idx x = 1

def Bottom (R : Rows F u v) (x : V) (i : ℤ) : Prop :=
  R.row x = -1 ∧ R.idx x = i

/- A negative opposite of the second critical edge either remains
negative on the lower bank or is the common tip of the two positives. -/
omit [Fintype V] [Fintype I] [Fintype W] in
theorem second_tip (R : Rows F u v) (hu : u = F.a) (hs : 2 ≤ R.s)
    {z : V} (hz : L.defect z < 0) (zv : M.Adj z v) :
    F.Adj z v ∧ (R.Bottom z R.s ∨ (R.s = 2 ∧ R.Central z ∧ (z = F.x ∨ z = F.y))) := by
  have adj : F.Adj z v := by
    have := F.pa
    have := F.pb
    exact .inl ⟨zv,by unfold same; grind⟩
  refine ⟨adj,?_⟩
  by_cases h : F.d z < 0
  · left
    rcases R.negatives z h with ⟨rz,iz⟩|eq
    · obtain ⟨rv,iv⟩ := R.last
      have := R.upper v z (F.adj_symm adj) rv rz (by omega)
      omega
    · exact eq
  right
  have tip := (F.gains _ hz (le_of_not_gt h)).2
  obtain ⟨_,xa,_,ya,_⟩ := opposite_incidence F.edge
  have zu : M.Adj z u := by grind
  have adj' : F.Adj z u := by
    have := F.pa
    have := F.pb
    exact .inl ⟨zu,by unfold same; grind⟩
  have d := R.common adj' adj
  unfold Central
  exact ⟨by omega,by omega,tip⟩

#print axioms second_tip

omit [Fintype V] [Fintype I] [Fintype W] in
theorem lower_site (R : Rows F u v) (hs : R.s = 2)
    {b j k : V} (bv : F.Adj b v) (bj : F.Adj b j) (bk : F.Adj b k)
    (hj : R.Central j) (hk : R.Bottom k R.s) : R.Bottom b 1 := by
  obtain ⟨rv,iv⟩ := R.last
  obtain ⟨rj,ij⟩ := hj
  obtain ⟨rk,ik⟩ := hk
  have vb := R.vertical _ _ bv
  have kb := R.vertical _ _ bk
  have ib := R.along _ _ bj (by omega) (by omega)
  have ib' := R.along _ _ bk (by omega) (by omega)
  have h₁ : R.row b ≠ 0 := by
    intro h
    by_cases e : R.idx b < R.s
    · have := R.lower _ _ bk h rk e
      omega
    have eq := R.distinct b v (by omega) (by omega)
    exact (F.simple _ (eq ▸ bv))
  have h₂ : R.idx b ≤ 1 := R.lower j b (F.adj_symm bj) rj (by omega) (by omega) |>
    fun h => h.trans ij.le
  unfold Bottom
  omega

#print axioms lower_site

omit [Fintype V] [Fintype I] [Fintype W] in
theorem second_lower_tip (R : Rows F u v) (hs : R.s = 2)
    {b j k : V} (bu : F.Adj b u) (bk : F.Adj b k)
    (hj : R.Central j) (hk : R.Bottom k 1) (ne : b ≠ j) : R.Bottom b 0 := by
  obtain ⟨ru,iu⟩ := R.first
  obtain ⟨rj,ij⟩ := hj
  obtain ⟨rk,ik⟩ := hk
  have ub := R.vertical _ _ bu
  have kb := R.vertical _ _ bk
  have ib := R.along _ _ bu (by omega) (by omega)
  have ib' := R.along _ _ bk (by omega) (by omega)
  have h₁ : R.row b ≠ 0 := by
    intro h
    by_cases e : R.idx b = R.idx j
    · exact ne (R.distinct b j (by omega) e)
    have eq := R.distinct b u (by omega) (by omega)
    exact F.simple u (eq ▸ bu)
  have h₂ := R.lower _ _ (F.adj_symm bu) ru (by omega) (by omega)
  unfold Bottom
  omega

#print axioms second_lower_tip

def DoublePosition (R : Rows F u v) : Prop :=
  R.s = 2 ∧ R.Bottom F.b 1 ∧
    ((R.Central F.x ∧ R.Bottom F.y 0) ∨ (R.Central F.y ∧ R.Bottom F.x 0))

omit [Fintype V] [Fintype I] [Fintype W] in
theorem double_position (R : Rows F u v) (hs : 2 ≤ R.s) (hu : u = F.a)
    (va : v ≠ F.a) (bv : M.Adj F.b v) (cr : Cr L F.b v) :
    R.DoublePosition := by
  obtain ⟨j,k,o,hj,hk⟩ := cr
  obtain ⟨jk,jb,jv,kb,kv⟩ := opposite_incidence o
  obtain ⟨_,tj⟩ := R.second_tip hu hs hj jv
  obtain ⟨_,tk⟩ := R.second_tip hu hs hk kv
  have alt : ∃ c d, R.s = 2 ∧ R.Central c ∧ R.Bottom d R.s ∧
      (c = F.x ∨ c = F.y) ∧ F.Adj F.b c ∧ F.Adj F.b d := by
    have bj' : F.Adj F.b j := by
      have := F.pa
      have := F.pb
      exact .inl ⟨M.adj_symm jb,by unfold same; grind⟩
    have bk' : F.Adj F.b k := by
      have := F.pa
      have := F.pb
      exact .inl ⟨M.adj_symm kb,by unfold same; grind⟩
    rcases tj with ⟨rj,ij⟩|⟨s,hc,ht⟩ <;> rcases tk with ⟨rk,ik⟩|⟨s',hc',ht'⟩
    · exact (jk (R.distinct _ _ (rj.trans rk.symm) (ij.trans ik.symm))).elim
    · exact ⟨k,j,s',hc',⟨rj,ij⟩,ht',bk',bj'⟩
    · exact ⟨j,k,s,hc,⟨rk,ik⟩,ht,bj',bk'⟩
    · exact (jk (R.distinct _ _ (hc.1.trans hc'.1.symm) (hc.2.trans hc'.2.symm))).elim
  obtain ⟨c,d,s,hc,hd,t,bc,bd⟩ := alt
  have bpos := R.lower_site s (F.keep va (ne_adj bv).symm bv) bc bd hc hd
  refine ⟨s,bpos,?_⟩
  obtain ⟨xy,xa,xb,ya,yb⟩ := opposite_incidence F.edge
  have keep (z : V) (hz : L.defect z < 0) (za : M.Adj z F.a) (zb : M.Adj z F.b) :
      F.Adj z u ∧ F.Adj z F.b := by
    have := F.pa
    have := F.pb
    rw [hu]
    exact ⟨.inl ⟨za,by unfold same; grind⟩,.inl ⟨zb,by unfold same; grind⟩⟩
  rcases t with rfl|rfl
  · have h := keep F.y F.ny ya yb
    exact .inl ⟨hc,R.second_lower_tip s h.1 h.2 hc bpos xy.symm⟩
  · have h := keep F.x F.nx xa xb
    exact .inr ⟨hc,R.second_lower_tip s h.1 h.2 hc bpos xy⟩

#print axioms double_position
end Rows

namespace Rows
variable {F : Move L} {u v : V}

def ShortPosition (R : Rows F u v) : Prop :=
  (Cr L F.a u ∧ ∃ i j, M.Opposite F.a u i j ∧
    R.row i = 1 ∧ R.idx i = 0 ∧ F.d i < 0 ∧ (j = F.x ∨ j = F.y)) ∨
  (¬Cr L F.a u ∧ R.s = 2 ∧
    ∃ z, 0 ≤ L.defect z ∧ M.Adj z F.a ∧ M.Adj z u ∧ R.Central z)

theorem short_position (H : L.Tight) (R : Rows F u v) (hs : 2 ≤ R.s)
    (ua : u ≠ F.a) (ub : u ≠ F.b) (va : v ≠ F.a) (vb : v ≠ F.b)
    (au : M.Adj F.a u) (other : ∃ j k, M.Opposite F.a u j k)
    (block : ∀ z, 0 ≤ L.defect z → M.Adj z F.a → M.Adj z u → M.Adj z v) :
    R.ShortPosition := by
  by_cases h : Cr L F.a u
  · left
    refine ⟨h,?_⟩
    obtain ⟨i,j,o,hi,hj⟩ := h
    obtain ⟨ij,ia,iu,ja,ju⟩ := opposite_incidence o
    have loc (z : V) (zu : M.Adj z u) (hz : F.d z < 0) : R.row z = 1 ∧ R.idx z = 0 := by
      rcases R.negatives _ hz with ht|⟨r,i⟩
      · exact ht
      obtain ⟨r₀,i₀⟩ := R.first
      have := R.along _ _ (F.keep ua ub zu) (by omega) (by omega)
      omega
    have uniq (a : F.d i < 0) (b : F.d j < 0) : False := by
      obtain ⟨r₁,i₁⟩ := loc i iu a
      obtain ⟨r₂,i₂⟩ := loc j ju b
      exact ij (R.distinct _ _ (r₁.trans r₂.symm) (i₁.trans i₂.symm))
    by_cases li : F.d i < 0
    · have tip := (F.gains j hj (le_of_not_gt (uniq li))).2
      exact ⟨i,j,o,(loc _ iu li).1,(loc _ iu li).2,li,tip⟩
    have ti := (F.gains i hi (le_of_not_gt li)).2
    by_cases lj : F.d j < 0
    · have o' : M.Opposite F.a u j i := by
        obtain ⟨e,h₁,h₂⟩ := o
        exact ⟨e,h₁,by grind⟩
      exact ⟨j,i,o',(loc _ ju lj).1,(loc _ ju lj).2,lj,ti⟩
    have tj := (F.gains j hj (le_of_not_gt lj)).2
    obtain ⟨_,_,xb,_,yb⟩ := opposite_incidence F.edge
    have ib : M.Adj i F.b := by grind
    have jb : M.Adj j F.b := by grind
    exact (no_square_link H (by have := F.pa; omega : -1 ≤ L.defect F.a)
      F.original (M.adj_symm ia) au (M.adj_symm ja) (M.adj_symm ib) iu
      (M.adj_symm ju) jb ub.symm ij).elim
  · right
    obtain ⟨i,j,o⟩ := other
    obtain ⟨_,ia,iu,ja,ju⟩ := opposite_incidence o
    obtain ⟨z,hz,za,zu⟩ : ∃ z, 0 ≤ L.defect z ∧ M.Adj z F.a ∧ M.Adj z u := by
      by_cases hi : L.defect i < 0
      · exact ⟨j,le_of_not_gt (fun hj => h ⟨i,j,o,hi,hj⟩),ja,ju⟩
      · exact ⟨i,le_of_not_gt hi,ia,iu⟩
    have hc := R.common (F.keep ua ub zu) (F.keep va vb (block _ hz za zu))
    exact ⟨h,by omega,z,hz,za,zu,by unfold Central; omega⟩

#print axioms short_position

end Rows

/-- The surviving signed placements have explicit index constraints
for both types of independent positive pairs. -/
structure LocalPlacements (L : Walls M) : Prop where
  double : ∀ (S : StripInput L) (Q : EndDoubleCase L),
    S.flip.a = Q.p 0 → S.flip.b = Q.p 1 → S.u = Q.p 0 → S.v = Q.p 2 →
    ∀ R : Rows S.flip S.u S.v, R.DoublePosition → Nonempty (Buffer L {Q.p 0,Q.p 2})
  isolated : ∀ (S : StripInput L) (Q : ShortCase L),
    S.flip.a = Q.p 0 → S.flip.b = Q.p 1 → S.u = Q.p 2 → S.v = Q.p 3 →
    ∀ R : Rows S.flip S.u S.v, 2 ≤ R.s → R.ShortPosition →
    Nonempty (Buffer L {Q.p 1,Q.p 2,Q.p 3})
  endpoint : ∀ S : StripInput L, Path L S.flip.a S.flip.b S.u S.v →
    Cr L S.flip.b S.u → ∀ R : Rows S.flip S.u S.v, R.s = 1 → Nonempty (HexLayout S)

theorem LocalPlacements.reduce (H : L.Tight) (geo : LocalPlacements L) :
    StripPlacements L where
  double := by
    intro S Q ha hb hu hv R hs
    apply geo.double S Q ha hb hu hv R
    apply R.double_position hs
    · exact hu.trans ha.symm
    · rw [hv,ha]
      exact Q.labels.inj.ne (by decide)
    · rw [hb,hv,Q.edges]
      decide
    · rw [hb,hv]
      exact Q.last
  isolated := by
    intro S Q ha hb hu hv R hs
    apply geo.isolated S Q ha hb hu hv R hs
    apply R.short_position H hs
    · rw [hu,ha]
      exact Q.labels.inj.ne (by decide)
    · rw [hu,hb]
      exact Q.labels.inj.ne (by decide)
    · rw [hv,ha]
      exact Q.labels.inj.ne (by decide)
    · rw [hv,hb]
      exact Q.labels.inj.ne (by decide)
    · rw [ha,hu,Q.edges]
      decide
    · rw [ha,hu]
      exact Q.other
    · rw [ha,hu,hv]
      exact Q.blocked
  endpoint := geo.endpoint

#print axioms LocalPlacements.reduce

end
end ErdosOlerCore.HighDefect

namespace ErdosOlerCore.Delaunay
open HighDefect
variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Realized.three_local (R : Realized z K listed A B M L)
    (pair : PairLower L) (triple : TripleLower L)
    (model : posExcess L.defect = 4 → StripModel L)
    (geo : posExcess L.defect = 4 → LocalPlacements L) : posExcess L.defect ≤ 3 :=
  R.three_from_rows pair triple model (fun hp => (geo hp).reduce R.tight)

#print axioms Realized.three_local
end ErdosOlerCore.Delaunay
