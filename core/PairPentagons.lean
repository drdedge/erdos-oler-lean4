import FourReduction

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- Two length-at-most-three paths in a positive link, with the
same prescribed endpoints, must have the same first step. -/
theorem link_arc (H : L.Tight) {v a b x y u w : V}
    (hv : 0 < L.defect v) (av : M.Adj v a) (bv : M.Adj v b)
    (xv : M.Adj v x) (yv : M.Adj v y) (uv : M.Adj v u) (wv : M.Adj v w)
    (ax : M.Adj a x) (yb : M.Adj y b) (au : M.Adj a u) (wb : M.Adj w b)
    (xy : x = y ∨ M.Adj x y) (uw : u = w ∨ M.Adj u w)
    (ab : a ≠ b) (ay : a ≠ y) (aw : a ≠ w) (bx : b ≠ x) (bu : b ≠ u) :
    x = u := by
  by_contra xu
  by_cases yw : y = w
  · subst w
    rcases xy with ex|xy
    · subst x
      exact ring_triangle H av yv uv ax (M.adj_symm (uw.resolve_left (Ne.symm xu))) (M.adj_symm au)
    rcases uw with eu|uw
    · subst y
      exact ring_triangle H av xv uv ax xy (M.adj_symm au)
    exact no_square_link H (by omega : -1 ≤ L.defect v) av xv yv uv ax xy
      (M.adj_symm uw) (M.adj_symm au) ay xu
  let X : Finset V := {a,b,x,y,u,w}
  have hs : X ⊆ neighbors M v := by
    intro i hi
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hi
    rw [mem_neighbors]
    grind
  have card : X.card ≤ 6 := by
    have h₁ := Finset.card_insert_le a ({b,x,y,u,w} : Finset V)
    have h₂ := Finset.card_insert_le b ({x,y,u,w} : Finset V)
    have h₃ : ({x,y,u,w} : Finset V).card ≤ 4 := Finset.card_le_four
    unfold X
    omega
  obtain ⟨i,hi,h⟩ := link_leaf H (by simp [X] : X.Nonempty) hs (by omega)
  simp only [X,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact xu (h _ (by simp [X]) _ (by simp [X]) ax au)
  · exact yw (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm yb) (M.adj_symm wb))
  · rcases xy with rfl|e
    · exact ab (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm ax) yb)
    · exact ay (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm ax) e)
  · rcases xy with rfl|e
    · exact ab (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm ax) yb)
    · exact bx (h _ (by simp [X]) _ (by simp [X]) yb (M.adj_symm e))
  · rcases uw with rfl|e
    · exact ab (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm au) wb)
    · exact aw (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm au) e)
  · rcases uw with rfl|e
    · exact ab (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm au) wb)
    · exact bu (h _ (by simp [X]) _ (by simp [X]) wb (M.adj_symm e))

#print axioms link_arc

/-- Closing a pair of short link arcs by one more edge contradicts
the nonnegative defect of the hub. -/
theorem link_close (H : L.Tight) {v a b x y z : V} (hv : 0 ≤ L.defect v)
    (av : M.Adj v a) (bv : M.Adj v b) (xv : M.Adj v x) (yv : M.Adj v y) (zv : M.Adj v z)
    (ab : M.Adj a b) (ax : M.Adj a x) (by' : M.Adj b y)
    (xz : x = z ∨ M.Adj x z) (yz : y = z ∨ M.Adj y z)
    (az : a ≠ z) (bz : b ≠ z) (ay : a ≠ y) (bx : b ≠ x) : False := by
  by_cases xy : x = y
  · subst y
    exact ring_triangle H av bv xv ab by' (M.adj_symm ax)
  rcases xz with ex|xz
  · subst x
    exact no_square_link H (by omega : -1 ≤ L.defect v) av bv yv zv ab by'
      (yz.resolve_left (Ne.symm xy)) (M.adj_symm ax) ay bz
  rcases yz with ey|yz
  · subst y
    exact no_square_link H (by omega : -1 ≤ L.defect v) bv av xv zv (M.adj_symm ab)
      ax xz (M.adj_symm by') bx az
  have := (ring_five H av bv yv zv xv ab by' yz (M.adj_symm xz) (M.adj_symm ax)
    ay bz (Ne.symm xy) az.symm bx.symm).1
  omega

#print axioms link_close

structure Arc (M : Mesh V T I W) (a b c d j : V) where
  x : V
  y : V
  z : V
  cx : M.Adj c x
  jx : M.Adj j x
  jy : M.Adj j y
  ay : M.Adj a y
  az : M.Adj a z
  bz : M.Adj b z
  xy : x = y ∨ M.Adj x y
  yz : y = z ∨ M.Adj y z
  xd : x ≠ d
  yc : y ≠ c
  yb : y ≠ b
  zj : z ≠ j

theorem rim_arc (H : L.Tight) (cyc : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    {a b c d j k : V} (hd : 0 < L.defect d)
    (cd : M.Adj c d) (jd : M.Adj j d) (kd : M.Adj k d)
    (nad : ¬M.Adj a d) (nbd : ¬M.Adj b d)
    (jk : j ≠ k) (inj : Function.Injective (![c,j,a,b,k] : Fin 5 → V))
    (adj : ∀ i l : Fin 5, M.Adj (![c,j,a,b,k] i) (![c,j,a,b,k] l) ↔ i+1 = l ∨ l+1 = i) :
    Nonempty (Arc M a b c d j) := by
  let p : Fin 5 → V := ![c,j,a,b,k]
  obtain ⟨x,q,hq,hx,lo,cost,step⟩ := rim_sites H cyc (by decide : 4 ≤ 5) p inj adj
  have total : q 0 + (q 1 + (q 2 + (q 3 + (q 4 + 0)))) ≤ 12 := by
    simpa [Fin.sum_univ_succ] using hq
  have c₀ : x 4 ≠ x 0 → 3 ≤ q 0 := cost 4
  have c₁ : x 0 ≠ x 1 → 3 ≤ q 1 := cost 0
  have c₂ : x 1 ≠ x 2 → 3 ≤ q 2 := cost 1
  have c₃ : x 2 ≠ x 3 → 3 ≤ q 3 := cost 2
  have c₄ : x 3 ≠ x 4 → 3 ≤ q 4 := cost 3
  have l₀ := lo 0
  have l₁ := lo 1
  have l₂ := lo 2
  have l₃ := lo 3
  have l₄ := lo 4
  have e₁ : x 0 = x 1 ∨ M.Adj (x 0) (x 1) := by
    by_cases h : x 0 = x 1
    · exact .inl h
    have h' : 3 ≤ q 0 ∨ 3 ≤ q 2 ∨ 3 ≤ q 3 ∨ 3 ≤ q 4 := by
      by_contra! g
      have t : x 4 = x 0 := by by_contra e; have := c₀ e; omega
      have u : x 1 = x 2 := by by_contra e; have := c₂ e; omega
      have v : x 2 = x 3 := by by_contra e; have := c₃ e; omega
      have w : x 3 = x 4 := by by_contra e; have := c₄ e; omega
      grind
    exact .inr (step 0 h (by change q 1 ≤ 3; omega))
  have e₂ : x 1 = x 2 ∨ M.Adj (x 1) (x 2) := by
    by_cases h : x 1 = x 2
    · exact .inl h
    have h' : 3 ≤ q 0 ∨ 3 ≤ q 1 ∨ 3 ≤ q 3 ∨ 3 ≤ q 4 := by
      by_contra! g
      have t : x 4 = x 0 := by by_contra e; have := c₀ e; omega
      have u : x 0 = x 1 := by by_contra e; have := c₁ e; omega
      have v : x 2 = x 3 := by by_contra e; have := c₃ e; omega
      have w : x 3 = x 4 := by by_contra e; have := c₄ e; omega
      grind
    exact .inr (step 1 h (by change q 2 ≤ 3; omega))
  refine ⟨⟨x 0,x 1,x 2,(hx 0).1,(hx 0).2.1,(hx 1).1,(hx 1).2.1,
    (hx 2).1,(hx 2).2.1,e₁,e₂,?_,(hx 1).2.2 0,(hx 1).2.2 3,(hx 2).2.2 1⟩⟩
  intro hd'
  have ax : M.Adj a (x 1) := (hx 1).2.1
  have bx : M.Adj b (x 3) := (hx 3).1
  have n₁ : x 0 ≠ x 1 := fun h => nad ((h.symm.trans hd') ▸ ax)
  have m₁ := c₁ n₁
  have m₄ : x 4 = d := by
    by_contra h
    have m₀ := c₀ (by grind)
    have h₄ := step 4 (by change x 4 ≠ x 0; grind) (by change q 0 ≤ 3; omega)
    have h₄' : M.Adj (x 4) d := hd' ▸ (show M.Adj (x 4) (x 0) from h₄)
    have ck : M.Adj c k := (adj 0 4).mpr (by decide)
    exact ring_triangle H cd ck (show M.Adj c (x 4) from (hx 4).2.1)
      (M.adj_symm kd) (hx 4).1 h₄'
  have m₃ := c₄ (by intro h; exact nbd ((h.trans m₄) ▸ bx))
  have hj : x 1 = x 2 := by by_contra e; have := c₂ e; omega
  have hk : x 2 = x 3 := by by_contra e; have := c₃ e; omega
  have d₁ : M.Adj d (x 1) := hd' ▸ (e₁.resolve_left n₁)
  have k₁ : M.Adj k (x 1) :=
    (hj.trans hk).symm ▸ (show M.Adj k (x 3) from (hx 3).2.1)
  exact no_square_link H (by omega : -1 ≤ L.defect d) (M.adj_symm cd)
    (M.adj_symm jd) d₁ (M.adj_symm kd) ((adj 0 1).mpr (by decide)) (hx 1).1
    (M.adj_symm k₁) ((adj 4 0).mpr (by decide)) ((hx 1).2.2 0).symm jk

#print axioms rim_arc

theorem double_arc (H : L.Tight) (cyc : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    {a b c d j k : V} (pa : 0 < L.defect a) (pc : 0 < L.defect c) (pd : 0 < L.defect d)
    (pj : 0 ≤ L.defect j)
    (ab : M.Adj a b) (cd : M.Adj c d) (ja : M.Adj j a) (kb : M.Adj k b)
    (jc : M.Adj j c) (jd : M.Adj j d) (kc : M.Adj k c) (kd : M.Adj k d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (jk : j ≠ k)
    (nac : ¬M.Adj a c) (nad : ¬M.Adj a d) (nbc : ¬M.Adj b c) (nbd : ¬M.Adj b d)
    (njk : ¬M.Adj j k) (njb : ¬M.Adj j b) (nka : ¬M.Adj k a) : False := by
  have jb : j ≠ b := by rintro rfl; contradiction
  have ka : k ≠ a := by rintro rfl; contradiction
  have aux (u v : V) (pv : 0 < L.defect v) (uv : M.Adj u v)
      (ju : M.Adj j u) (jv : M.Adj j v) (ku : M.Adj k u) (kv : M.Adj k v)
      (au : a ≠ u) (bu : b ≠ u) (nau : ¬M.Adj a u) (nav : ¬M.Adj a v)
      (nbu : ¬M.Adj b u) (nbv : ¬M.Adj b v) : Nonempty (Arc M a b u v j) := by
    apply rim_arc H cyc pv uv jv kv nav nbv jk
    · intro i l h
      have := ne_adj ab
      have := ne_adj ja
      have := ne_adj kb
      have := ne_adj ju
      have := ne_adj ku
      fin_cases i <;> fin_cases l <;> simp at h ⊢ <;> grind
    · have n (x y : V) (h : ¬M.Adj x y) : ¬M.Adj y x := fun e => h (M.adj_symm e)
      intro i l
      fin_cases i <;> fin_cases l <;>
        simp [M.adj_irrefl,ab,ja,kb,ju,ku,M.adj_symm ab,M.adj_symm ja,M.adj_symm kb,
          M.adj_symm ju,M.adj_symm ku,nau,nbu,njk,njb,nka,n _ _ nau,n _ _ nbu,n _ _ njk,
          n _ _ njb,n _ _ nka]
  obtain ⟨F⟩ := aux c d pd cd jc jd kc kd ac bc nac nad nbc nbd
  obtain ⟨G⟩ := aux d c pc (M.adj_symm cd) jd jc kd kc ad bd nad nac nbd nbc
  have eq := link_arc H pa (M.adj_symm ja) ab F.ay F.az G.ay G.az F.jy (M.adj_symm F.bz)
    G.jy (M.adj_symm G.bz) F.yz G.yz jb F.zj.symm G.zj.symm F.yb.symm G.yb.symm
  have gz : G.x = F.y ∨ M.Adj G.x F.y := eq.symm ▸ G.xy
  exact link_close H pj jc jd F.jx G.jx F.jy cd F.cx G.cx F.xy gz F.yc.symm
    (by rw [eq]; exact G.yc.symm) G.xd.symm F.xd.symm

#print axioms double_arc

theorem match_missing (H : L.Tight) (cyc : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    {a c d j k : V} (pc : 0 < L.defect c) (ac : a ≠ c)
    (nac : ¬M.Adj a c) (nad : ¬M.Adj a d) (jk : j ≠ k)
    (cd : M.Adj c d) (jc : M.Adj j c) (kc : M.Adj k c) (jd : M.Adj j d) (kd : M.Adj k d)
    (njk : ¬M.Adj j k) (ja : M.Adj j a) (ka : M.Adj k a) : False := by
  obtain ⟨q,qj,qa,qk,qc⟩ := quadrilateral_center H cyc ja (M.adj_symm ka)
    kc (M.adj_symm jc) jk ac njk nac
  have qd : q ≠ d := fun h => nad (h ▸ M.adj_symm qa)
  exact no_square_link H (by omega : -1 ≤ L.defect c)
    (M.adj_symm jc) (M.adj_symm qc) (M.adj_symm kc) cd
    (M.adj_symm qj) qk kd (M.adj_symm jd) jk qd

#print axioms match_missing

theorem match_excluded (H : L.Tight) (cyc : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (facts : ReducedFacts L) (Q : MatchCase L) : False := by
  let a := Q.p 0
  let b := Q.p 1
  let c := Q.p 2
  let d := Q.p 3
  have pa : 0 < L.defect a := Q.labels.pos 0
  have pb : 0 < L.defect b := Q.labels.pos 1
  have pc : 0 < L.defect c := Q.labels.pos 2
  have pd : 0 < L.defect d := Q.labels.pos 3
  have ab : M.Adj a b := (Q.edges 0 1).mpr (by decide)
  have cd : M.Adj c d := (Q.edges 2 3).mpr (by decide)
  have ac : a ≠ c := Q.labels.inj.ne (by decide)
  have ad : a ≠ d := Q.labels.inj.ne (by decide)
  have bc : b ≠ c := Q.labels.inj.ne (by decide)
  have bd : b ≠ d := Q.labels.inj.ne (by decide)
  have nac : ¬M.Adj a c := by unfold a c; rw [Q.edges]; decide
  have nad : ¬M.Adj a d := by unfold a d; rw [Q.edges]; decide
  have nbc : ¬M.Adj b c := by unfold b c; rw [Q.edges]; decide
  have nbd : ¬M.Adj b d := by unfold b d; rw [Q.edges]; decide
  obtain ⟨F,fa,fb⟩ := Move.of_cr pa pb Q.critical
  have ca : c ≠ F.a := by rw [fa]; exact ac.symm
  have cb : c ≠ F.b := by rw [fb]; exact bc.symm
  have da : d ≠ F.a := by rw [fa]; exact ad.symm
  have db : d ≠ F.b := by rw [fb]; exact bd.symm
  obtain ⟨j,k,o⟩ := Q.other
  obtain ⟨jk,jc,jd,kc,kd⟩ := opposite_incidence o
  have njk : ¬M.Adj j k := fun h =>
    ring_triangle H cd (M.adj_symm jc) (M.adj_symm kc) (M.adj_symm jd) h kd
  have blocked (z : V) (zc : M.Adj z c) (zd : M.Adj z d) :
      (M.Adj z a ∨ M.Adj z b) ∧ (L.defect z < 0 → M.Adj z a ∧ M.Adj z b) := by
    have hz := facts.regular_tip F _ _ _ (F.away pc ca cb) (F.away pd da db)
      (ne_adj cd) (F.keep da db cd) (F.keep ca cb zc) (F.keep da db zd)
    by_cases h : L.defect z < 0
    · obtain ⟨_,xa,xb,ya,yb⟩ := opposite_incidence F.edge
      rw [fa] at xa ya
      rw [fb] at xb yb
      rcases (F.gains z h hz.ge).2 with rfl|rfl
      · exact ⟨.inl xa,fun _ => ⟨xa,xb⟩⟩
      · exact ⟨.inl ya,fun _ => ⟨ya,yb⟩⟩
    · exact ⟨Q.blocked z (le_of_not_gt h) zc zd,fun g => (h g).elim⟩
  obtain ⟨j₁,j₂⟩ := blocked j jc jd
  obtain ⟨k₁,k₂⟩ := blocked k kc kd
  have m := match_missing H cyc pc ac nac nad jk cd jc kc jd kd njk
  have n := match_missing H cyc pc bc nbc nbd jk cd jc kc jd kd njk
  have pj : 0 ≤ L.defect j := by grind
  have pk : 0 ≤ L.defect k := by grind
  rcases j₁ with ja|jb
  · exact double_arc H cyc pa pc pd pj ab cd ja (k₁.resolve_left (m ja))
      jc jd kc kd ac ad bc bd jk nac nad nbc nbd njk (by grind) (m ja)
  · exact double_arc H cyc pa pc pd pk ab cd (k₁.resolve_right (n jb)) jb
      kc kd jc jd ac ad bc bd jk.symm nac nad nbc nbd
      (fun h => njk (M.adj_symm h)) (n jb) (by grind)

#print axioms match_excluded

end
end ErdosOlerCore.HighDefect
