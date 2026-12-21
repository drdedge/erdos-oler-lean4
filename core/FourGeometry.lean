import HighBound

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- Lemma 5.3 for a pair of distinct critical edges. The two pairs of
triangles are disjoint, since the opposite vertices have negative defect. -/
def PairLower (L : Walls M) : Prop :=
  ∀ a b c d j k l m, ¬same a b c d →
    0 < L.defect a → 0 < L.defect b → 0 < L.defect c → 0 < L.defect d →
    M.Opposite a b j k → M.Opposite c d l m →
    L.defect j < 0 → L.defect k < 0 → L.defect l < 0 → L.defect m < 0 →
    2 ≤ posExcess (fun v => L.defect v - hit a b v - hit c d v + hit j k v + hit l m v)

omit [Fintype I] [Fintype W] in
theorem PairLower.disjoint (h : PairLower L) : DoubleLower L := by
  intro _ a b c d j k l m hac had _ _
  exact h a b c d j k l m (by unfold same; tauto)

#print axioms PairLower.disjoint

open Delaunay.Walls

theorem middle_excluded (H : L.Tight) (pair : PairLower L) :
    ¬ Pattern L true middleDouble := by
  rintro ⟨p,lab,adj⟩
  let a := p 0
  let b := p 1
  let c := p 2
  have ab : M.Adj a b := (adj 0 1).mpr (by decide)
  have ac : M.Adj a c := (adj 0 2).mpr (by decide)
  have bc : b ≠ c := lab.inj.ne (by decide)
  have pa : L.defect a = 2 := lab.val 0
  have pb : L.defect b = 1 := lab.val 1
  have pc : L.defect c = 1 := lab.val 2
  obtain ⟨⟨j,k,o₁,hj,hk⟩,⟨l,m,o₂,hl,hm⟩⟩ := two_spokes H (lab.pos 0) (lab.pos 1)
    (lab.pos 2) ab ac bc (by change 4 ≤ L.defect a + L.defect b + L.defect c; omega)
  have low := pair a b a c j k l m (by
    have := ne_adj ac
    unfold same
    grind) (lab.pos 0) (lab.pos 1) (lab.pos 0) (lab.pos 2) o₁ o₂ hj hk hl hm
  obtain ⟨jk,ja,jb,ka,kb⟩ := opposite_incidence o₁
  obtain ⟨_,la,lc,ma,mc⟩ := opposite_incidence o₂
  have meet : ¬ ((j = l ∨ j = m) ∧ (k = l ∨ k = m)) := by
    rintro ⟨u,v⟩
    have jc : M.Adj j c := by grind
    have kc : M.Adj k c := by grind
    exact no_square_link H (by omega : -1 ≤ L.defect a)
      ab (M.adj_symm ja) ac (M.adj_symm ka) (M.adj_symm jb) jc
      (M.adj_symm kc) kb bc jk
  have small (v : V) : L.defect v - hit a b v - hit a c v ≤ 0 := by
    by_cases hv : 0 < L.defect v
    · obtain ⟨i,rfl⟩ := lab.all v hv
      have := ne_adj ab
      have := ne_adj ac
      have h : p i = a ∨ p i = b ∨ p i = c := by fin_cases i <;> simp [a,b,c]
      unfold hit
      split_ifs <;> grind
    · unfold hit
      split_ifs <;> omega
  obtain ⟨z,hz⟩ : ∃ z, ∀ v, (v = j ∨ v = k) → (v = l ∨ v = m) → v = z := by
    by_cases h : j = l ∨ j = m
    · exact ⟨j,by grind⟩
    · exact ⟨k,by grind⟩
  have bound (v : V) : max (L.defect v - hit a b v - hit a c v + hit j k v + hit l m v) 0 ≤
      (if v = z then 1 else 0) := by
    have r : L.defect v - hit a b v - hit a c v ≤ L.defect v := by
      unfold hit
      split_ifs <;> omega
    have u : v = j ∨ v = k → L.defect v < 0 := by grind
    have w : v = l ∨ v = m → L.defect v < 0 := by grind
    have s := small v
    specialize hz v
    generalize hit a b v = i at *
    generalize hit a c v = r' at *
    unfold hit
    split_ifs <;> grind
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => bound v)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at sum
  unfold posExcess at low
  exact (by decide : ¬(2:ℤ) ≤ 1) (le_trans low sum)

#print axioms middle_excluded

/-- Four positive sites and a nonnegative opposite of the last edge.
Their placement rules out both the isolated-edge witness and the
path-plus-isolated witness used in Lemma 7.4. -/
theorem stray_witness (H : L.Tight) {a b c d z : V}
    (ha : 0 < L.defect a) (hb : 0 < L.defect b)
    (hc : 0 < L.defect c) (hd : 0 < L.defect d) (hz : 0 ≤ L.defect z)
    (ab : a ≠ b) (cd : M.Adj c d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (nad : ¬M.Adj a d) (nbc : ¬M.Adj b c) (nbd : ¬M.Adj b d)
    (zc : M.Adj z c) (zd : M.Adj z d) (nzb : ¬M.Adj z b)
    (connect : M.Adj z a → M.Adj a c)
    (alt : ¬M.Adj a b ∨ (M.Adj a c → M.Adj z a)) : False := by
  classical
  let t := if M.Adj a b then b else c
  let X : Finset V := {a,b,c,d,z}
  have hm : 4 ≤ ∑ v ∈ X, L.defect v := by
    apply four_mass (by simp [X]) (by simp [X]) (by simp [X]) (by simp [X])
      ab ac ad bc bd (ne_adj cd) _ ha hb hc hd
    intro v hv
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  have am : a ∈ X := by simp [X]
  have bm : b ∈ X := by simp [X]
  have cm : c ∈ X := by simp [X]
  have dm : d ∈ X := by simp [X]
  have zm : z ∈ X := by simp [X]
  have only {u v : V} (h : Failed L X u v) : same u v a t := by
    have hu := h.left
    have hv := h.right
    have he := h.edge
    have ne := ne_adj he
    have es := M.adj_symm he
    have missing := failed_triangle h cm dm zm cd zc zd
    have no₁ := h.no c cm
    have no₂ := h.no z zm
    have sym := M.adj_symm zc
    have rev : M.Adj a c → M.Adj c a := M.adj_symm
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hu hv
    unfold same t
    split <;> grind
  obtain ⟨u,v,w,t,h,k,hne⟩ := two_failed H hm
  have h₁ := only h
  have h₂ := only k
  unfold same at h₁ h₂
  grind

#print axioms stray_witness

/-- Distinct common neighbors of an edge are its two physical opposites. -/
theorem two_common (H : L.Tight) {a b x y : V} (ab : M.Adj a b)
    (xa : M.Adj x a) (xb : M.Adj x b) (ya : M.Adj y a) (yb : M.Adj y b)
    (hxy : x ≠ y) : M.Opposite a b x y := by
  obtain ⟨i,hi,hi'⟩ := L.triangle_facial H xa ab (M.adj_symm xb)
  obtain ⟨j,hj,hj'⟩ := L.triangle_facial H ya ab (M.adj_symm yb)
  have int : ∃ k l, M.Opposite a b k l := by
    rcases M.side_cases i with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
    · exact ⟨_,_,u,hi',.inl ⟨rfl,rfl⟩⟩
    · rw [M.src_right,M.dst_right] at hi'
      exact ⟨_,_,u,by grind,.inl ⟨rfl,rfl⟩⟩
    rcases M.side_cases j with ⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩
    · exact ⟨_,_,w,hj',.inl ⟨rfl,rfl⟩⟩
    · rw [M.src_right,M.dst_right] at hj'
      exact ⟨_,_,w,by grind,.inl ⟨rfl,rfl⟩⟩
    rw [M.src_link,M.dst_link] at hi' hj'
    have ne : M.w u ≠ M.w w := by
      intro he
      have e := M.distinct he
      subst w
      exact hxy (hi.symm.trans hj)
    have h₁ := M.distinct (show M.w (M.s u) = M.w w by grind)
    have h₂ := M.distinct (show M.w (M.s w) = M.w u by grind)
    exact (L.next_ne_prev H u (h₁.trans (M.s.eq_symm_apply.mpr h₂))).elim
  obtain ⟨k,l,h⟩ := int
  have hx := opposite_full H h xa xb
  have hy := opposite_full H h ya yb
  obtain ⟨u,hu,hu'⟩ := h
  exact ⟨u,hu,by grind⟩

#print axioms two_common

end
end ErdosOlerCore.HighDefect
