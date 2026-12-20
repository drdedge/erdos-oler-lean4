import FourReduction

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/- Equality in the two-unit counting bound. -/
omit [Fintype T] [Fintype I] [Fintype W] in
theorem two_units (d : V → ℤ) (hm : posExcess d = 2) {u v : V} (hu : 0 < d u)
    (hv : 0 < d v) (hn : u ≠ v) (z : V) : max (d z) 0 = hit u v z := by
  have hle (w : V) : hit u v w ≤ max (d w) 0 := by
    unfold hit
    split
    · rename_i h
      rcases h with rfl|rfl <;> omega
    · omega
  by_contra h
  have ht := Finset.sum_lt_sum (s:=Finset.univ) (fun w _ => hle w)
    ⟨z,Finset.mem_univ z,lt_of_le_of_ne (hle z) (Ne.symm h)⟩
  have hs := Move.hit_sum u v hn (fun _ => 1)
  simp only [one_mul] at hs
  unfold posExcess at hm
  rw [hs,hm] at ht
  omega

#print axioms two_units

namespace StripInput
variable (S : StripInput L)

omit [Fintype I] [Fintype W] in
theorem accounting {i j : V} (hi : S.flip.d i < 0) (hj : S.flip.d j < 0)
    (ij : i ≠ j) (z : V) :
    S.flip.d z = hit S.u S.v z - hit i j z := by
  have hn : posExcess (fun w => -S.flip.d w) = 2 := by
    have he (w : V) : max (-S.flip.d w) 0 = max (S.flip.d w) 0 - S.flip.d w := by omega
    unfold posExcess
    simp only [he,Finset.sum_sub_distrib,S.zero,sub_zero]
    exact S.total
  have a := two_units _ S.total S.left S.right S.ne z
  have b := two_units _ hn (u:=i) (v:=j) (by omega) (by omega) ij z
  omega

#print axioms accounting

omit [Fintype I] [Fintype W] in
theorem reduced_lower (z : V) : -1 ≤ S.flip.d z := by
  obtain ⟨i,j,hi,hj,ij⟩ := S.negatives
  rw [S.accounting hi hj ij]
  unfold hit
  split_ifs <;> omega

#print axioms reduced_lower

omit [Fintype I] [Fintype W] in
theorem deep_tip {z : V} (hz : L.defect z = -2) :
    (z = S.flip.x ∨ z = S.flip.y) ∧ S.flip.d z = -1 := by
  have h := (S.flip.losses z).2
  have hl := S.reduced_lower z
  unfold hit at h
  split at h <;> grind

#print axioms deep_tip

omit [Fintype I] [Fintype W] in
theorem no_deep (hx : 0 ≤ S.flip.d S.flip.x) (hy : 0 ≤ S.flip.d S.flip.y)
    (deep : ∃ z, L.defect z = -2) : False := by
  obtain ⟨z,hz⟩ := deep
  obtain ⟨h,h'⟩ := S.deep_tip hz
  rcases h with rfl|rfl <;> omega

#print axioms no_deep
end StripInput

/-- Neighbors used for a third-weight assignment. A marked neighbor
has a marked companion in the high site's link. Any physical spoke
next to the negative site has a marked neighbor on its other side. -/
structure Buffer (L : Walls M) (U : Finset V) where
  marks : Finset V
  neg : V
  low : L.defect neg = -1
  disjoint : neg ∉ marks
  cost : ∑ v ∈ marks, L.defect v = 0
  adjacent : ∀ v ∈ marks, ∃ u ∈ U, M.Adj u v
  separated : ∀ u ∈ U, M.Adj u neg → ∀ v ∈ marks, M.Adj u v → ¬ M.Adj neg v
  paired : ∀ u ∈ U, ∀ v ∈ marks, M.Adj u v →
    ∃ z ∈ marks, M.Adj z u ∧ M.Adj z v
  side : ∀ u ∈ U, ∀ v, M.Adj u neg → M.Adj neg v →
    (∃ j k, M.Opposite u v j k) → ∃ z ∈ marks, M.Adj z u ∧ M.Adj z v

theorem Buffer.exclude (H : L.Tight) {U : Finset V} (B : Buffer L U)
    (pos : ∀ v ∈ U, 0 < L.defect v)
    (ind : ∀ u ∈ U, ∀ v ∈ U, ¬M.Adj u v)
    (mass : (∑ v ∈ U, L.defect v) = 3) : False := by
  have dis : Disjoint U B.marks := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    obtain ⟨u,hu,h⟩ := B.adjacent v hm
    exact ind u hu v hv h
  have hn : B.neg ∉ U := by
    intro h
    have := pos _ h
    have := B.low
    omega
  have Q : Nonempty (Thirds L) := by
    refine ⟨⟨U,B.marks,B.neg,dis,hn,B.disjoint,mass,B.cost,B.low,ind,?_⟩⟩
    intro u hu v j k ho
    have he : M.Adj u v := by obtain ⟨i,h,_⟩ := ho; exact ⟨M.left i,h⟩
    obtain ⟨_,ju,jv,ku,kv⟩ := opposite_incidence ho
    constructor
    · intro hm
      obtain ⟨z,hz,zu,zv⟩ := B.paired u hu v hm he
      have no := fun h => B.separated u hu h v hm he
      refine ⟨?_,?_,?_⟩
      · intro h
        exact no (h ▸ M.adj_symm ju) (h ▸ jv)
      · intro h
        exact no (h ▸ M.adj_symm ku) (h ▸ kv)
      · rcases opposite_full H ho zu zv with rfl|rfl
        · exact .inl hz
        · exact .inr hz
    · intro _
      have aux (h₁ : M.Adj u B.neg) (h₂ : M.Adj B.neg v) :
          j ∈ B.marks ∨ k ∈ B.marks := by
        obtain ⟨z,hz,zu,zv⟩ := B.side _ hu _ h₁ h₂ ⟨j,k,ho⟩
        rcases opposite_full H ho zu zv with rfl|rfl
        · exact .inl hz
        · exact .inr hz
      constructor
      · rintro rfl
        exact (aux (M.adj_symm ju) jv).resolve_left B.disjoint
      · rintro rfl
        exact (aux (M.adj_symm ku) kv).resolve_right B.disjoint
  exact Q.some.exclude H

#print axioms Buffer.exclude

/-- Positions of the physical neighbors in the seven-step cyclic list.
Missing positions may correspond to exterior triangles. -/
structure OrderSeven (M : Mesh V T I W) (x : V) (a : V → ℤ) (r : Fin 7 → ℤ) where
  label : V → Fin 7
  weight : ∀ y, M.Adj x y → a y = r (label y)
  inj : ∀ y z, M.Adj x y → M.Adj x z → label y = label z → y = z
  step : ∀ y z, M.Adj x y → M.Adj x z → M.Adj y z →
    label z = label y - 1 ∨ label z = label y + 1

namespace OrderSeven
variable {x : V} {a : V → ℤ} {r : Fin 7 → ℤ} (F : OrderSeven M x a r)

omit [Fintype V] [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] in
theorem spoke (v j k : V) (h : M.Opposite x v j k) (G : OrderSeven M x a r) :
    spokePattern r (a v) (a j) (a k) := by
  have hv : M.Adj x v := by obtain ⟨i,hi,_⟩ := h; exact ⟨M.left i,hi⟩
  obtain ⟨ne,jx,jv,kx,kv⟩ := opposite_incidence h
  have hxj := M.adj_symm jx
  have hxk := M.adj_symm kx
  have lj := G.step v j hv hxj (M.adj_symm jv)
  have lk := G.step v k hv hxk (M.adj_symm kv)
  have hne : G.label j ≠ G.label k := fun e => ne (G.inj j k hxj hxk e)
  refine ⟨G.label v,G.weight v hv,?_⟩
  rw [G.weight j hxj,G.weight k hxk]
  grind

#print axioms spoke

omit [Fintype V] [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] in
theorem near (G : OrderSeven M x a r) (loc : r = rimC ∨ r = rimD)
    {u v : V} (hu : M.Adj x u) (hv : M.Adj x v) (e : M.Adj u v) (neg : a u < 0) :
    a v ≤ 1 := by
  rw [G.weight u hu] at neg
  rw [G.weight v hv]
  have small : ∀ i j : Fin 7, r i < 0 → j = i-1 ∨ j = i+1 → r j ≤ 1 := by
    rcases loc with rfl|rfl <;> decide
  exact small _ _ neg (G.step u v hu hv e)

#print axioms near
end OrderSeven

/-- In the end-flip placement all positive weights outside the three
large sites are at most one, except at the single site P. -/
def sixthWeight (A C D K J P : V) (marks : Finset V) (z : V) : ℤ :=
  if z = A then 6 else if z = C then 3 else if z = D then 5 else
    if z = K ∨ z = J then -3 else if z = P then 2 else if z ∈ marks then 1 else 0

structure HexLayout (S : StripInput L) where
  K : V
  J : V
  P : V
  marks : Finset V
  nk : S.flip.d K < 0
  nj : S.flip.d J < 0
  distinct : K ≠ J
  no_common : ∀ z, M.Adj z K → ¬M.Adj z J
  X : V
  Y : V
  tips : same X Y S.flip.x S.flip.y
  weights :
    let a := sixthWeight S.flip.a S.u S.v K J P marks
    a S.flip.b = 1 ∧ a X = 1 ∧ a Y = 0
  linkC : OrderSeven M S.u (sixthWeight S.flip.a S.u S.v K J P marks) rimC
  linkD : OrderSeven M S.v (sixthWeight S.flip.a S.u S.v K J P marks) rimD
  around : ∀ z, M.Adj S.flip.a z → z = S.flip.b ∨ z = X ∨
    sixthWeight S.flip.a S.u S.v K J P marks z = 0

namespace HexLayout
variable {S : StripInput L} (Q : HexLayout S)

def a : V → ℤ := sixthWeight S.flip.a S.u S.v Q.K Q.J Q.P Q.marks

omit [Fintype I] [Fintype W] in
theorem low (z : V) (h : Q.a z < 0) : z = Q.K ∨ z = Q.J := by
  unfold a sixthWeight at h
  split_ifs at h <;> grind

#print axioms low

omit [Fintype I] [Fintype W] in
theorem small (z : V) (ha : z ≠ S.flip.a) (hc : z ≠ S.u) (hd : z ≠ S.v) :
    -3 ≤ Q.a z ∧ Q.a z ≤ 2 ∧ (1 < Q.a z → z = Q.P) := by
  unfold a sixthWeight
  split_ifs <;> grind

#print axioms small

omit [Fintype I] [Fintype W] in
theorem separated {x y z : V} (xy : M.Adj x y) (xz : M.Adj x z) (yz : y ≠ z) :
    0 ≤ Q.a y ∨ 0 ≤ Q.a z := by
  by_contra! h
  have hy := Q.low _ h.1
  have hz := Q.low _ h.2
  have := Q.no_common x
  grind

#print axioms separated

omit [Fintype I] [Fintype W] in
theorem first_neighbor {z : V} (h : M.Adj S.flip.a z) :
    0 ≤ Q.a z ∧ (Q.a z = 0 ∨ (Q.a z = 1 ∧ (z = S.flip.b ∨ z = Q.X))) := by
  have weights : Q.a S.flip.b = 1 ∧ Q.a Q.X = 1 ∧ Q.a Q.Y = 0 := Q.weights
  have hz : z = S.flip.b ∨ z = Q.X ∨ Q.a z = 0 := Q.around z h
  grind

#print axioms first_neighbor

omit [Fintype I] [Fintype W] in
theorem negative_face {x y z : V} (neg : Q.a x < 0)
    (xy : M.Adj x y) (xz : M.Adj x z) (yz : M.Adj y z) : Q.a y + Q.a z ≤ 6 := by
  have side (u v : V) (xu : M.Adj x u) (xv : M.Adj x v) (uv : M.Adj u v) :
      Q.a u ≤ 2 ∨ (Q.a u ≤ 5 ∧ Q.a v ≤ 1) := by
    by_cases ha : u = S.flip.a
    · subst u
      exact (neg.not_ge (Q.first_neighbor (M.adj_symm xu)).1).elim
    have hi : Q.a u ≤ 5 := by
      unfold a sixthWeight
      split_ifs <;> grind
    by_cases hc : u = S.u
    · subst u
      exact .inr ⟨hi,Q.linkC.near (.inl rfl) (M.adj_symm xu) uv xv neg⟩
    by_cases hd : u = S.v
    · subst u
      exact .inr ⟨hi,Q.linkD.near (.inr rfl) (M.adj_symm xu) uv xv neg⟩
    exact .inl (Q.small u ha hc hd).2.1
  have := side y z xy xz yz
  have := side z y xz xy (M.adj_symm yz)
  omega

#print axioms negative_face

theorem link_first (H : L.Tight) (v j k : V) (ho : M.Opposite S.flip.a v j k) :
    0 ≤ Q.a j ∧ 0 ≤ Q.a k ∧ (Q.a v = 0 ∨ (Q.a v = 1 ∧ (Q.a j = 1 ∨ Q.a k = 1))) := by
  obtain ⟨_,ja,_,ka,_⟩ := opposite_incidence ho
  refine ⟨(Q.first_neighbor (M.adj_symm ja)).1,(Q.first_neighbor (M.adj_symm ka)).1,?_⟩
  have av : M.Adj S.flip.a v := by obtain ⟨i,h,_⟩ := ho; exact ⟨M.left i,h⟩
  rcases (Q.first_neighbor av).2 with h|⟨h,t⟩
  · exact .inl h
  refine .inr ⟨h,?_⟩
  obtain ⟨_,xa,xb,ya,yb⟩ := opposite_incidence S.flip.edge
  have xt := Q.tips
  unfold same at xt
  have xa' : M.Adj Q.X S.flip.a := by grind
  have xb' : M.Adj Q.X S.flip.b := by grind
  have weights : Q.a S.flip.b = 1 ∧ Q.a Q.X = 1 ∧ Q.a Q.Y = 0 := Q.weights
  rcases t with rfl|rfl
  · have := opposite_full H ho xa' xb'
    grind
  · have := opposite_full H ho (M.adj_symm S.flip.original) (M.adj_symm xb')
    grind

#print axioms link_first

omit [Fintype T] [Fintype I] [Fintype W] [Fintype V] in
theorem hit_pair {x y : V} (h : x ≠ y) (z : V) :
    hit x y z = (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
  unfold hit
  split_ifs <;> grind

#print axioms hit_pair

omit [Fintype I] [Fintype W] in
theorem reduced (z : V) (R : HexLayout S) :
    L.defect z - (if z = S.flip.a then 1 else 0) - (if z = S.flip.b then 1 else 0)
      + (if z = R.X then 1 else 0) + (if z = R.Y then 1 else 0) =
      (if z = S.u then 1 else 0) + (if z = S.v then 1 else 0) -
      (if z = R.K then 1 else 0) - (if z = R.J then 1 else 0) := by
  have h := S.accounting R.nk R.nj R.distinct z
  unfold Move.d at h
  rw [hit_pair (ne_adj S.flip.original),hit_pair (opposite_incidence S.flip.edge).1,
    hit_pair S.ne,hit_pair R.distinct] at h
  rcases R.tips with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> omega

#print axioms reduced

theorem realize (H : L.Tight) (p : Path L S.flip.a S.flip.b S.u S.v)
    (R : HexLayout S) : Nonempty (Sixths L) := by
  refine ⟨⟨S.flip.a,S.flip.b,S.u,S.v,R.K,R.J,R.X,R.Y,R.a,R.reduced,?_,?_,
    R.linkC.spoke,R.linkD.spoke,R.link_first H,?_,?_,?_⟩⟩
  · have k := S.flip.neg R.nk
    have j := S.flip.neg R.nj
    have pa := S.flip.pa
    have pc := p.pc
    have pd := p.pd
    have hA : R.a S.flip.a = 6 := by simp [a,sixthWeight]
    have c : R.a S.u = 3 := by simp [a,sixthWeight,p.ac.symm]
    have d : R.a S.v = 5 := by simp [a,sixthWeight,p.ad.symm,(ne_adj p.cd).symm]
    have low (i : V) (hi : L.defect i < 0) (he : i = R.K ∨ i = R.J) : R.a i = -3 := by
      unfold a sixthWeight
      split_ifs <;> grind
    have w : R.a S.flip.b = 1 ∧ R.a R.X = 1 ∧ R.a R.Y = 0 := R.weights
    exact ⟨hA,w.1,c,d,low _ k (.inl rfl),low _ j (.inr rfl),w.2⟩
  · intro z ha hc hd
    exact ⟨(R.small z ha hc hd).1,(R.small z ha hc hd).2.1⟩
  · intro i
    dsimp only
    intro h₁ h₂ h₃ h₄ h₅ h₆
    constructor
    · by_contra! h
      have e := (R.small _ h₁ h₂ h₃).2.2 h.1
      have f := (R.small _ h₄ h₅ h₆).2.2 h.2
      exact M.src_ne_dst _ (e.trans f.symm)
    · have hr := M.adj_dst (M.right i)
      rw [M.dst_right] at hr
      exact R.separated (M.adj_symm (M.adj_src _)) (M.adj_symm hr) (M.opposite_ne i)
  · intro c h
    exact R.negative_face h (M.adj_src c) (M.adj_dst c) (M.adj_side c)
  · intro i _
    have next := M.adj_wall i
    have prev := M.adj_prev i
    refine ⟨R.separated next prev (fun h => L.next_ne_prev H i (M.distinct h)),?_⟩
    intro he
    rw [he] at next prev
    exact ⟨(R.first_neighbor next).1,(R.first_neighbor prev).1⟩

#print axioms realize
end HexLayout

end
end ErdosOlerCore.HighDefect
