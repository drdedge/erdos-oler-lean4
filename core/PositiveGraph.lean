import DiskMetricBridge

/-! Positive graph for §7.1 of Wang, Yue and Zeng. The labeling puts a
possible double defect first and maximizes the adjacency word. -/
namespace ErdosOlerCore.Delaunay
noncomputable section
namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {n : ℕ} {δ : Bool}

def bit (M : Mesh V T I W) (x y : V) : Bool := by
  classical
  exact decide (M.Adj x y)

theorem bit_iff (x y : V) : bit M x y = true ↔ M.Adj x y := by
  classical
  simp [bit]

#print axioms bit_iff

theorem bit_symm (x y : V) : bit M x y = bit M y x := by
  apply Bool.eq_iff_iff.mpr
  rw [bit_iff,bit_iff]
  exact ⟨M.adj_symm,M.adj_symm⟩

#print axioms bit_symm

theorem bit_diag (x : V) : bit M x x = false := by
  simp [← Bool.not_eq_true,bit_iff,M.adj_irrefl]

#print axioms bit_diag

def wt (δ : Bool) (i : Fin n) : ℤ := if i.val = 0 then 1 + δ.toNat else 1

variable [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
structure Labels (L : Walls M) (n : ℕ) (δ : Bool) (g : Fin n → V) : Prop where
  inj : Function.Injective g
  all : ∀ v, 0 < L.defect v → ∃ i, g i = v
  val : ∀ i, L.defect (g i) = wt δ i

omit [Fintype V] [Fintype I] [Fintype W] in
theorem Labels.pos {g : Fin n → V} (h : Labels L n δ g) (i : Fin n) :
    0 < L.defect (g i) := by rw [h.val]; unfold wt; split <;> omega

#print axioms Labels.pos

variable (H : L.Tight)

def oriented (M : Mesh V T I W) (x : I × Bool) : V × V :=
  if x.2 then (M.src (M.left x.1),M.dst (M.left x.1))
  else (M.dst (M.left x.1),M.src (M.left x.1))

include H in
theorem oriented_inj : Function.Injective (oriented M) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have h : i = j := by
    apply edge_unique H
    cases u <;> cases v <;> simp [oriented] at he <;> grind
  subst j
  have hn := M.src_ne_dst (M.left i)
  cases u <;> cases v <;> simp [oriented] at he ⊢ <;> grind

#print axioms oriented_inj

include H in
theorem twice_edges (X : Finset V) :
    4*(∑ v ∈ X, L.defect v) ≤ 12 + ∑ x ∈ X, ∑ y ∈ X, ((bit M x y).toNat : ℤ) := by
  classical
  let Y := (X ×ˢ X).filter (fun p => M.Adj p.1 p.2)
  have hm : Set.MapsTo (oriented M)
      (↑(M.unsupported X ×ˢ (Finset.univ : Finset Bool))) (↑Y) := by
    rintro ⟨i,b⟩ hi
    have h := (Finset.mem_product.mp hi).1
    obtain ⟨_,hs,ht,_⟩ := Finset.mem_filter.mp h
    cases b
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht,hs⟩,M.adj_symm (M.adj_side _)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,ht⟩,M.adj_side _⟩
  have hc := Finset.card_le_card_of_injOn _ hm (oriented_inj H).injOn
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hc
  have he : (Y.card : ℤ) = ∑ x ∈ X, ∑ y ∈ X, ((bit M x y).toNat : ℤ) := by
    unfold Y
    rw [← Finset.sum_boole, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases h : M.Adj x y <;> simp [bit,h]
  rw [← he]
  have hd := indicator_bound H X
  omega

#print axioms twice_edges

include H in
theorem Labels.subset {g : Fin n → V} (h : Labels L n δ g) (A : List (Fin n)) (ha : A.Nodup) :
    4*(A.map (wt δ)).sum ≤ 12 +
      (A.map (fun i => (A.map (fun j => ((bit M (g i) (g j)).toNat : ℤ))).sum)).sum := by
  have t := twice_edges H (A.map g).toFinset
  simpa only [List.sum_toFinset _ (ha.map h.inj),List.map_map,Function.comp_def,h.val] using t

#print axioms Labels.subset


omit [Fintype I] [Fintype W] in
theorem Labels.mass {g : Fin n → V} (h : Labels L n δ g) (hn : 0 < n) :
    posExcess L.defect = n + (δ.toNat : ℤ) := by
  have hs : posExcess L.defect = ∑ i, wt δ (i : Fin n) := by
    unfold posExcess
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))
      (fun v _ hv => max_eq_right (le_of_not_gt (fun e => hv (by
        obtain ⟨i,hi⟩ := h.all v e
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))))]
    rw [Finset.sum_image h.inj.injOn]
    exact Finset.sum_congr rfl fun i _ => (max_eq_left (h.pos i).le).trans (h.val i)
  let : NeZero n := ⟨hn.ne'⟩
  have hi (i : Fin n) : wt δ i = (1 : ℤ) + if i = 0 then (δ.toNat : ℤ) else 0 := by
    simp only [wt,Fin.ext_iff,Fin.val_zero]; split <;> simp
  rw [hs]
  simp [hi,Finset.sum_add_distrib]

#print axioms Labels.mass

include H in
theorem labels_exist (hp : 4 ≤ posExcess L.defect) :
    ∃ n : ℕ, ∃ δ : Bool, ∃ g : Fin n → V,
      Labels L n δ g ∧ 0 < n ∧ posExcess L.defect = n + (δ.toNat : ℤ) := by
  classical
  let X := {v : V // 0 < L.defect v}
  have hp' : Nonempty X := by
    obtain ⟨v,_,h⟩ := positive_outside (X := ∅) hp (by simp) (by simp)
    exact ⟨⟨v,h⟩⟩
  let n := Fintype.card X
  have hn : 0 < n := Fintype.card_pos
  let : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ≃ X := (Fintype.equivFin X).symm
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => L.defect (e i)) Finset.univ_nonempty
  let f := (Equiv.swap 0 i).trans e
  let g : Fin n → V := fun j => (f j).val
  have hg : Function.Injective g := Subtype.val_injective.comp f.injective
  have hmax (j : Fin n) : L.defect (g j) ≤ L.defect (g 0) := by
    have he : f 0 = e i := by simp [f]
    change L.defect (f j).val ≤ L.defect (f 0).val
    rw [he]
    exact hi _ (Finset.mem_univ _)
  let δ := decide (L.defect (g 0) = 2)
  have lab : Labels L n δ g := by
    refine ⟨hg,?_,?_⟩
    · intro v hv
      obtain ⟨j,hj⟩ := f.surjective ⟨v,hv⟩
      exact ⟨j,congrArg Subtype.val hj⟩
    intro j
    have h1 : 0 < L.defect (g j) := (f j).property
    have h2 := no_triple H hp (g j)
    by_cases hj : j = 0
    · subst j
      by_cases h : L.defect (g 0) = 2 <;> simp [wt,δ,h] ; omega
    · have hne : j.val ≠ 0 := fun e => hj (Fin.ext e)
      have hb := pair_bound H (hg.ne hj)
      simp [wt,hne]
      have := hmax j
      omega
  exact ⟨n,δ,g,lab,hn,lab.mass hn⟩

#print axioms labels_exist


def rank : List Bool → ℕ
  | [] => 0
  | b::l => b.toNat * 2^l.length + rank l

theorem rank_bound (l : List Bool) : rank l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp [rank,pow_succ] <;> omega

#print axioms rank_bound

theorem rank_append (x y : List Bool) :
    rank (x++y) = rank x * 2^y.length + rank y := by
  induction x with
  | nil => simp [rank]
  | cons b x ih => simp only [List.cons_append,rank,List.length_append,pow_add,ih]; ring

#print axioms rank_append

theorem rank_prefix {x y : List Bool} (he : x.length = y.length) (h : rank x ≤ rank y)
    (k : ℕ) : rank (x.take k) ≤ rank (y.take k) := by
  have hx := rank_append (x.take k) (x.drop k)
  have hy := rank_append (y.take k) (y.drop k)
  rw [List.take_append_drop] at hx hy
  rw [hx,hy,List.length_drop,List.length_drop,he] at h
  have hb := rank_bound (y.drop k)
  rw [List.length_drop] at hb
  by_contra! e
  have hm := Nat.mul_le_mul_right (2^(y.length-k)) (show rank (y.take k)+1 ≤ rank (x.take k) from e)
  rw [add_mul,one_mul] at hm
  omega

#print axioms rank_prefix

def adjBit (M : Mesh V T I W) (g : Fin n → V) (i j : Fin n) : Bool :=
  if i < j then bit M (g i) (g j) else if j < i then bit M (g j) (g i) else false

omit [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V] in
theorem adjBit_eq (g : Fin n → V) (i j : Fin n) :
    adjBit M g i j = bit M (g i) (g j) := by
  unfold adjBit
  split
  · rfl
  split
  · exact bit_symm _ _
  · have : i = j := by omega
    subst j
    exact (bit_diag _).symm

#print axioms adjBit_eq

def word (M : Mesh V T I W) (g : Fin n → V) (E : List (Fin n × Fin n)) : List Bool :=
  E.map (fun p => adjBit M g p.1 p.2)

def Best (L : Walls M) (δ : Bool) (g : Fin n → V) (E : List (Fin n × Fin n)) : Prop :=
  Labels L n δ g ∧ ∀ f, Labels L n δ f → rank (word M f E) ≤ rank (word M g E)

omit [Fintype I] [Fintype W] in
theorem Labels.best {g : Fin n → V} (h : Labels L n δ g) (E : List (Fin n × Fin n)) :
    ∃ f, Best L δ f E := by
  classical
  let X := Finset.univ.filter (Labels L n δ)
  have hx : X.Nonempty := ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image X (fun f => rank (word M f E)) hx
  exact ⟨f,(Finset.mem_filter.mp hf).2,fun x hx => hm x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)⟩

#print axioms Labels.best

variable {g : Fin n → V} {E : List (Fin n × Fin n)}

omit [Fintype V] [Fintype I] [Fintype W] in
theorem Best.swap (h : Best L δ g E) (i j : Fin n)
    (hw : wt δ i = wt δ j) (k : ℕ) :
    rank ((E.map (fun p => adjBit M g (Equiv.swap i j p.1) (Equiv.swap i j p.2))).take k) ≤
      rank ((word M g E).take k) := by
  let f := g ∘ Equiv.swap i j
  have hf : Labels L n δ f := by
    refine ⟨h.1.inj.comp (Equiv.swap i j).injective,?_,?_⟩
    · intro v hv
      obtain ⟨l,rfl⟩ := h.1.all v hv
      exact ⟨Equiv.swap i j l,by simp [f]⟩
    intro l
    by_cases hi : l = i
    · subst l; simp [f,h.1.val,hw]
    by_cases hj : l = j
    · subst l; simp [f,h.1.val,hw]
    simp [f,Equiv.swap_apply_of_ne_of_ne hi hj,h.1.val]
  have t := rank_prefix (by simp [word]) (h.2 f hf) k
  simpa only [word,adjBit_eq,f,Function.comp_apply] using t

#print axioms Best.swap


/-- The geometric exclusion of three independent common neighbors is
needed only on the induced positive graph. -/
def NoBiclique (L : Walls M) : Prop :=
  ∀ a b x y z : V, 0 < L.defect a → 0 < L.defect b →
    0 < L.defect x → 0 < L.defect y → 0 < L.defect z →
    a ≠ b → x ≠ y → x ≠ z → y ≠ z →
    M.Adj a x → M.Adj a y → M.Adj a z →
    M.Adj b x → M.Adj b y → M.Adj b z → False

omit [Fintype V] [Fintype I] [Fintype W] in
theorem Labels.biclique (h : Labels L n δ g) (hb : NoBiclique L)
    (a b x y z : Fin n) (hd : a ≠ b ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (adjBit M g a x && adjBit M g a y && adjBit M g a z &&
     adjBit M g b x && adjBit M g b y && adjBit M g b z) = false := by
  rw [← Bool.not_eq_true]
  simp only [Bool.and_eq_true,adjBit_eq,bit_iff]
  rintro ⟨⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩,e₅⟩,e₆⟩
  exact hb _ _ _ _ _ (h.pos a) (h.pos b) (h.pos x) (h.pos y) (h.pos z)
    (h.inj.ne hd.1) (h.inj.ne hd.2.1) (h.inj.ne hd.2.2.1) (h.inj.ne hd.2.2.2)
    e₁ e₂ e₃ e₄ e₅ e₆

#print axioms Labels.biclique

include H in
theorem Labels.triple (h : Labels L n δ g) (hp : 4 ≤ posExcess L.defect)
    (i j k : Fin n) :
    (adjBit M g i j && adjBit M g j k && adjBit M g k i) = false := by
  rw [← Bool.not_eq_true]
  simp only [Bool.and_eq_true,adjBit_eq,bit_iff]
  exact fun ⟨⟨a,b⟩,c⟩ => triangle_free H hp (h.pos i) (h.pos j) (h.pos k) a b c

#print axioms Labels.triple

def density (A : List (List Bool)) : ℤ :=
  (A.map (fun l => (l.map (fun b => (b.toNat : ℤ))).sum)).sum

include H in
theorem Labels.density_bound (h : Labels L n δ g) (A : List (Fin n)) (ha : A.Nodup) :
    4*(A.map (wt δ)).sum ≤ 12 + density (A.map (fun i => A.map (adjBit M g i))) := by
  simpa only [density,List.map_map,Function.comp_def,adjBit_eq] using h.subset H A ha

#print axioms Labels.density_bound

end Walls
end
end ErdosOlerCore.Delaunay
