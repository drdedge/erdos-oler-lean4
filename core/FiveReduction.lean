import FiveGeometry

/-! The two-edge flip and the five-unit obstructions of §7.2. -/

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

def Cr (L : Walls M) (a b : V) : Prop :=
  ∃ j k, M.Opposite a b j k ∧ L.defect j < 0 ∧ L.defect k < 0

def hit (a b v : V) : ℤ := if v = a ∨ v = b then 1 else 0

def DoubleLower (L : Walls M) : Prop :=
  posExcess L.defect = 5 → ∀ a b c d j k l m,
    a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    0 < L.defect a → 0 < L.defect b → 0 < L.defect c → 0 < L.defect d →
    M.Opposite a b j k → M.Opposite c d l m →
    L.defect j < 0 → L.defect k < 0 → L.defect l < 0 → L.defect m < 0 →
    2 ≤ posExcess (fun v => L.defect v - hit a b v - hit c d v + hit j k v + hit l m v)

omit [Fintype V] [Fintype I] [Fintype W] in
theorem cr_symm {a b : V} (h : Cr L a b) : Cr L b a := by
  obtain ⟨j,k,ho,hj,hk⟩ := h
  exact ⟨j,k,opposite_swap ho,hj,hk⟩

#print axioms cr_symm

omit [Fintype V] [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] in
theorem ne_adj {a b : V} (h : M.Adj a b) : a ≠ b := by
  rintro rfl
  exact M.adj_irrefl _ h

#print axioms ne_adj

omit [Fintype I] [Fintype W] in
theorem shared_five (hp : posExcess L.defect = 5) (lower : DoubleLower L)
    {a b c d : V} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ha : 0 < L.defect a) (hb : 0 < L.defect b) (hc : 0 < L.defect c) (hd : 0 < L.defect d)
    (h₁ : Cr L a b) (h₂ : Cr L c d) :
    ∃ v, L.defect v = -1 ∧ M.Adj v a ∧ M.Adj v b ∧ M.Adj v c ∧ M.Adj v d := by
  obtain ⟨j,k,hjk,hj,hk⟩ := h₁
  obtain ⟨l,m,hlm,hl,hm⟩ := h₂
  have low := lower hp a b c d j k l m hac had hbc hbd ha hb hc hd hjk hlm hj hk hl hm
  obtain ⟨_,ja,jb,ka,kb⟩ := opposite_incidence hjk
  obtain ⟨_,lc,ld,mc,md⟩ := opposite_incidence hlm
  obtain ⟨i,hi,_⟩ := hjk
  obtain ⟨u,hu,_⟩ := hlm
  have hab := ne_adj (show M.Adj a b from ⟨_,hi⟩)
  have hcd := ne_adj (show M.Adj c d from ⟨_,hu⟩)
  by_contra! bad
  have hm' (v : V) (h : v = j ∨ v = k) (k' : v = l ∨ v = m) : L.defect v ≤ -2 := by
    have hn : L.defect v < 0 := by grind
    by_contra! h'
    have he : L.defect v = -1 := by omega
    exact bad v he (by grind) (by grind) (by grind) (by grind)
  have point (v : V) :
      max (L.defect v - hit a b v - hit c d v + hit j k v + hit l m v) 0 =
      max (L.defect v) 0 - hit a b v - hit c d v := by
    have p : v = a ∨ v = b → 0 < L.defect v := by grind
    have q : v = c ∨ v = d → 0 < L.defect v := by grind
    have r : v = j ∨ v = k → L.defect v < 0 := by grind
    have s : v = l ∨ v = m → L.defect v < 0 := by grind
    have t := hm' v
    unfold hit
    split_ifs <;> grind
  have count (x y : V) (h : x ≠ y) : (∑ v, hit x y v) = 2 := by
    have he (v : V) : hit x y v =
        (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
      unfold hit
      split_ifs <;> grind
    simp [he,Finset.sum_add_distrib]
  unfold posExcess at low hp
  simp_rw [point] at low
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,count a b hab,count c d hcd,hp] at low
  omega

#print axioms shared_five

/-- Four nonnegative marked units force a pair of different unsupported
interior edges. -/
theorem two_fail (H : L.Tight) {X : Finset V} (hm : 4 ≤ ∑ v ∈ X, L.defect v) :
    ∃ i ∈ M.unsupported X, ∃ j ∈ M.unsupported X, i ≠ j := by
  have h := L.indicator_bound H X
  exact Finset.one_lt_card.mp (by omega : 1 < (M.unsupported X).card)

#print axioms two_fail

omit [Fintype V] [Fintype I] [Fintype W] in
theorem four_mass {X : Finset V} {a b c d : V} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hd : d ∈ X) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hn : ∀ v ∈ X, 0 ≤ L.defect v)
    (ha' : 0 < L.defect a) (hb' : 0 < L.defect b)
    (hc' : 0 < L.defect c) (hd' : 0 < L.defect d) : 4 ≤ ∑ v ∈ X, L.defect v := by
  have hs : ({a,b,c,d} : Finset V) ⊆ X := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := L.defect) hs (fun v hv _ => hn v hv)
  simp [hab,hac,had,hbc,hbd,hcd] at h
  omega

#print axioms four_mass

/- Noncritical interior edges have a physical nonnegative opposite.
Boundary edges do not occur among the failures. -/
omit [Fintype V] [Fintype I] [Fintype W] in
theorem witness {a b : V} (h : ¬Cr L a b) (i : I)
    (hi : (M.src (M.left i) = a ∧ M.dst (M.left i) = b) ∨
      (M.src (M.left i) = b ∧ M.dst (M.left i) = a)) :
    ∃ x, 0 ≤ L.defect x ∧ M.Adj x a ∧ M.Adj x b := by
  have ho : M.Opposite a b (M.p (M.left i)) (M.p (M.right i)) := ⟨i,hi,.inl ⟨rfl,rfl⟩⟩
  have hj := opposite_incidence ho
  by_cases hm : L.defect (M.p (M.left i)) < 0
  · exact ⟨_,le_of_not_gt (fun hn => h ⟨_,_,ho,hm,hn⟩),hj.2.2.2⟩
  · exact ⟨_,le_of_not_gt hm,hj.2.1,hj.2.2.1⟩

#print axioms witness

structure Failed (L : Walls M) (X : Finset V) (u v : V) : Prop where
  left : u ∈ X
  right : v ∈ X
  edge : M.Adj u v
  no : ∀ z ∈ X, M.Adj z u → M.Adj z v → False
  regular : ¬Cr L u v → ∃ z, 0 ≤ L.defect z ∧ M.Adj z u ∧ M.Adj z v

omit [Fintype V] [Fintype I] [Fintype W] in
theorem Failed.symm {X : Finset V} {u v : V} (h : Failed L X u v) : Failed L X v u where
  left := h.right
  right := h.left
  edge := M.adj_symm h.edge
  no := fun z hz a b => h.no z hz b a
  regular := by
    intro hn
    obtain ⟨z,hz,ha,hb⟩ := h.regular (fun h => hn (cr_symm h))
    exact ⟨z,hz,hb,ha⟩

#print axioms Failed.symm

theorem two_failed (H : L.Tight) {X : Finset V} (hm : 4 ≤ ∑ v ∈ X, L.defect v) :
    ∃ a b c d, Failed L X a b ∧ Failed L X c d ∧
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  have hf (i : I) (hi : i ∈ M.unsupported X) :
      Failed L X (M.src (M.left i)) (M.dst (M.left i)) :=
    ⟨(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hi).2.2.1,M.adj_side _,
      fun _ hz => L.unsupported_no_triangle H hi hz,
      fun h => witness h i (.inl ⟨rfl,rfl⟩)⟩
  obtain ⟨i,hi,j,hj,hne⟩ := two_fail H hm
  exact ⟨_,_,_,_,hf i hi,hf j hj,fun h => hne (L.edge_unique H h)⟩

#print axioms two_failed

/-- Every star carrying four units has two critical spokes. -/
theorem critical_star (H : L.Tight) {S : Finset V} {p : V} (hp : 0 < L.defect p)
    (hs : ∀ v ∈ S, 0 < L.defect v ∧ M.Adj p v)
    (hm : 4 ≤ ∑ v ∈ insert p S, L.defect v) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Cr L p x ∧ Cr L p y := by
  classical
  let R := Finset.univ.filter fun z =>
    0 ≤ L.defect z ∧ M.Adj p z ∧ ∃ v ∈ S, M.Adj z v
  let X := insert p (S ∪ R)
  have hsx : S ⊆ X := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have hpx : p ∈ X := Finset.mem_insert_self _ _
  have hrx : R ⊆ X := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have positive (v : V) (hv : v ∈ X) : 0 ≤ L.defect v := by
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact hp.le
    rcases Finset.mem_union.mp h with h|h
    · exact (hs v h).1.le
    · exact (Finset.mem_filter.mp h).2.1
  have hmass : 4 ≤ ∑ v ∈ X, L.defect v :=
    hm.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hpx hsx) (fun v h _ => positive v h))
  have adj (v : V) (hv : v ∈ X) (hn : v ≠ p) : M.Adj p v := by
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp hv).resolve_left hn) with h|h
    · exact (hs v h).2
    · exact (Finset.mem_filter.mp h).2.2.1
  have spoke {v : V} (h : Failed L X p v) : v ∈ S ∧ Cr L p v := by
    have hv : v ∈ S := by
      have h₁ := (Finset.mem_insert.mp h.right).resolve_left (ne_adj h.edge).symm
      rcases Finset.mem_union.mp h₁ with g|g
      · exact g
      obtain ⟨z,hz,hz'⟩ := (Finset.mem_filter.mp g).2.2.2
      exact (h.no z (hsx hz) (M.adj_symm (hs z hz).2) (M.adj_symm hz')).elim
    refine ⟨hv,?_⟩
    by_contra hn
    obtain ⟨z,hz,h₁,h₂⟩ := h.regular hn
    have hr : z ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hz,M.adj_symm h₁,v,hv,h₂⟩
    exact h.no _ (hrx hr) h₁ h₂
  have orient {u v : V} (h : Failed L X u v) :
      ∃ x ∈ S, Cr L p x ∧ ((u = p ∧ v = x) ∨ (u = x ∧ v = p)) := by
    by_cases hu : u = p
    · subst u
      exact ⟨v,(spoke h).1,(spoke h).2,.inl ⟨rfl,rfl⟩⟩
    by_cases hv : v = p
    · subst v
      exact ⟨u,(spoke h.symm).1,(spoke h.symm).2,.inr ⟨rfl,rfl⟩⟩
    exact (h.no p hpx (adj u h.left hu) (adj v h.right hv)).elim
  obtain ⟨a,b,c,d,h₁,h₂,hne⟩ := two_failed H hmass
  obtain ⟨x,hx,kx,ex⟩ := orient h₁
  obtain ⟨y,hy,ky,ey⟩ := orient h₂
  exact ⟨x,hx,y,hy,by grind,kx,ky⟩

#print axioms critical_star

end
end ErdosOlerCore.HighDefect
