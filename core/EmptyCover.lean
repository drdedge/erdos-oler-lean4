import DelaunayBoundary

/-! Construction of the empty-circle cover of a finite noncollinear point set.

Lift each site to height x²+y². For a point p of the convex hull, raise an
affine minorant at p until three sites are tight. Only finitely many such
planes exist. At a maximizing plane the convex hull of its tight sites must
contain p, since a strict separator would raise the plane further.
Carathéodory's theorem then gives an empty-circumcircle triangle covering p.
This constructs a cover without choosing diagonals in cocircular cells. -/

namespace ErdosOlerCore.Delaunay

noncomputable section

/-- Affine functions on the coordinate plane. -/
structure Lift where
  a : ℝ
  b : ℝ
  c : ℝ

def height (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

namespace Lift

def val (l : Lift) (p : Point) := l.a * p.1 + l.b * p.2 + l.c

def shift (l d : Lift) (t : ℝ) : Lift := ⟨l.a+t*d.a, l.b+t*d.b, l.c+t*d.c⟩

def center (l : Lift) : Point := (l.a/2,l.b/2)

def radiusSq (l : Lift) := height l.center + l.c

theorem power (l : Lift) (p : Point) :
    ds p l.center - l.radiusSq = height p - l.val p := by
  simp only [ds, radiusSq, height, val, center]
  ring

#print axioms power

theorem shift_val (l d : Lift) (t : ℝ) (p : Point) :
    (l.shift d t).val p = l.val p + t * d.val p := by
  unfold shift val
  ring

#print axioms shift_val

/-- An affine function is determined by its values at three noncollinear sites. -/
theorem unique {l k : Lift} {A B C : Point} (ht : turn A B C ≠ 0)
    (ha : l.val A = k.val A) (hb : l.val B = k.val B) (hc : l.val C = k.val C) :
    l = k := by
  unfold val at ha hb hc
  have hx : l.a = k.a := by
    apply mul_left_cancel₀ ht
    unfold turn
    linear_combination 2 * (B.2-C.2) * ha + 2 * (C.2-A.2) * hb + 2 * (A.2-B.2) * hc
  have hy : l.b = k.b := by
    apply mul_left_cancel₀ ht
    unfold turn
    linear_combination 2 * (C.1-B.1) * ha + 2 * (A.1-C.1) * hb + 2 * (B.1-A.1) * hc
  rw [hx,hy] at ha
  have hz : l.c = k.c := by linarith
  cases l
  cases k
  congr

#print axioms unique

def turnLift (A B : Point) : Lift :=
  ⟨2 * (A.2-B.2), 2 * (B.1-A.1), 2 * (A.1*B.2-B.1*A.2)⟩

theorem turnLift_val (A B P : Point) : (turnLift A B).val P = turn A B P := by
  simp only [val,turnLift,turn]
  ring

#print axioms turnLift_val

def feasible (S : Finset Point) (l : Lift) : Prop := ∀ p ∈ S, l.val p ≤ height p

def tight (S : Finset Point) (l : Lift) : Finset Point :=
  S.filter fun p => l.val p = height p

theorem mem_tight {S : Finset Point} {l : Lift} {p : Point} :
    p ∈ tight S l ↔ p ∈ S ∧ l.val p = height p := Finset.mem_filter

#print axioms mem_tight

def candidate (S : Finset Point) (l : Lift) : Prop :=
  feasible S l ∧ 3 ≤ (tight S l).card

def spans (S : Finset Point) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, turn A B C ≠ 0

variable {S : Finset Point} {p : Point} {l d : Lift}

/-- A nonzero direction on the sites vanishing at every current contact,
provided there are at most two contacts. -/
theorem free_direction (hs : spans S) (ht : (tight S l).card ≤ 2) :
    ∃ d : Lift, (∀ x ∈ tight S l, d.val x = 0) ∧ ∃ x ∈ S, d.val x ≠ 0 := by
  obtain ⟨A,hA,B,hB,C,hC,h⟩ := hs
  have hn : A ≠ B := by rintro rfl; simp [turn] at h
  have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨A,hA,B,hB,hn⟩
  obtain ⟨s,hsub,_,hcard⟩ := Finset.exists_subsuperset_card_eq
    (show tight S l ⊆ S from Finset.filter_subset _ _) ht h2
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
  refine ⟨turnLift x y, ?_, ?_⟩
  · intro z hz
    have hm := hsub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [turnLift_val]
    rcases hm with rfl|rfl <;> unfold turn <;> ring
  · by_contra! hall
    have he : turnLift x y = ⟨0,0,0⟩ :=
      unique h (by simpa [val] using hall A hA) (by simpa [val] using hall B hB)
        (by simpa [val] using hall C hC)
    have h1 := congrArg Lift.a he
    have h2' := congrArg Lift.b he
    simp only [turnLift] at h1 h2'
    exact hxy (Prod.ext (by linarith) (by linarith))

#print axioms free_direction

/-- A direction positive at p must be positive at some site. -/
theorem positive_site (hp : p ∈ convexHull ℝ (S : Set Point)) (hd : 0 < d.val p) :
    ∃ x ∈ S, 0 < d.val x := by
  by_contra! hn
  have hconv : Convex ℝ {x | d.val x ≤ 0} := by
    intro x hx y hy a b ha hb hab
    change d.val x ≤ 0 at hx
    change d.val y ≤ 0 at hy
    change d.val (a • x + b • y) ≤ 0
    simp only [val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    unfold val at hx hy
    linarith only [mul_nonpos_of_nonneg_of_nonpos ha hx, mul_nonpos_of_nonneg_of_nonpos hb hy,
      congrArg (fun t => t * d.c) hab]
  exact hd.not_ge (convexHull_min (fun x hx => hn x hx) hconv hp)

#print axioms positive_site


/-- Take the first positive step where a new site becomes tight. -/
theorem pivot (hl : feasible S l) (hd : ∀ x ∈ tight S l, d.val x ≤ 0)
    (up : ∃ x ∈ S, 0 < d.val x) :
    ∃ t : ℝ, 0 < t ∧ feasible S (l.shift d t) ∧
      ∃ a ∈ tight S (l.shift d t), 0 < d.val a := by
  let P := S.filter (fun x => 0 < d.val x)
  let rate (x : Point) := (height x - l.val x) / d.val x
  have hne : P.Nonempty := by
    obtain ⟨x,hx,h⟩ := up
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨a,ha,hmin⟩ := P.exists_min_image rate hne
  obtain ⟨ha,hpos⟩ := Finset.mem_filter.mp ha
  have hlt : l.val a < height a :=
    (hl a ha).lt_of_ne (fun h => hpos.not_ge (hd a (mem_tight.mpr ⟨ha,h⟩)))
  have ht : 0 < rate a := div_pos (sub_pos.mpr hlt) hpos
  refine ⟨rate a,ht,?_,a,mem_tight.mpr ⟨ha,?_⟩,hpos⟩
  · intro x hx
    rw [shift_val]
    rcases le_or_gt (d.val x) 0 with h|h
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le h)).trans (hl x hx)
    have hstep := hmin x (Finset.mem_filter.mpr ⟨hx,h⟩)
    exact le_sub_iff_add_le'.mp ((le_div_iff₀ h).mp hstep)
  · rw [shift_val]
    unfold rate
    rw [div_mul_cancel₀ _ hpos.ne']
    ring

#print axioms pivot

theorem choose_direction (hs : spans S) (hp : p ∈ convexHull ℝ (S : Set Point))
    (ht : (tight S l).card ≤ 2) :
    ∃ d : Lift, 0 ≤ d.val p ∧ (∀ x ∈ tight S l, d.val x = 0) ∧ ∃ x ∈ S, 0 < d.val x := by
  obtain ⟨d,hd,x,hx,hne⟩ := free_direction hs ht
  let e : Lift := ⟨-d.a,-d.b,-d.c⟩
  have he (q : Point) : e.val q = -d.val q := by simp only [e,val]; ring
  have hzero : ∀ y ∈ tight S l, e.val y = 0 := fun y hy => by rw [he,hd y hy, neg_zero]
  rcases lt_trichotomy (d.val p) 0 with h|h|h
  · have h' : 0 < e.val p := by rw [he]; linarith
    exact ⟨e,h'.le,hzero,positive_site hp h'⟩
  · rcases hne.lt_or_gt with k|k
    · exact ⟨e,by rw [he,h,neg_zero],hzero,x,hx,by rw [he]; linarith⟩
    · exact ⟨d,h.ge,hd,x,hx,k⟩
  · exact ⟨d,h.le,hd,positive_site hp h⟩

#print axioms choose_direction

/-- Successive pivots can retain every old contact until there are at
least three contacts, without decreasing the value at the query point. -/
theorem to_candidate (hs : spans S) (hp : p ∈ convexHull ℝ (S : Set Point))
    (hl : feasible S l) : ∃ k : Lift, candidate S k ∧ l.val p ≤ k.val p := by
  suffices aux : ∀ n : ℕ, ∀ l : Lift, feasible S l → 3 ≤ (tight S l).card + n →
      ∃ k : Lift, candidate S k ∧ l.val p ≤ k.val p from aux 3 l hl (by omega)
  intro n
  induction n with
  | zero =>
    intro l h hcard
    exact ⟨l,⟨h,by omega⟩,le_rfl⟩
  | succ n ih =>
    intro l h hcard
    by_cases hc : 3 ≤ (tight S l).card
    · exact ⟨l,⟨h,hc⟩,le_rfl⟩
    obtain ⟨d,hd,hz,hu⟩ := choose_direction hs hp (l := l) (by omega)
    obtain ⟨t,ht,hk,a,ha,ha'⟩ := pivot h (fun x hx => (hz x hx).le) hu
    have hsub : tight S l ⊂ tight S (l.shift d t) := by
      constructor
      · intro x hx
        obtain ⟨h₁,h₂⟩ := mem_tight.mp hx
        exact mem_tight.mpr ⟨h₁,by rw [shift_val,hz x hx,h₂,mul_zero,add_zero]⟩
      · intro he
        exact ha'.ne' (hz a (he ha))
    have hlt := Finset.card_lt_card hsub
    obtain ⟨q,hq,hv⟩ := ih _ hk (by omega)
    rw [shift_val] at hv
    exact ⟨q,hq,(le_add_of_nonneg_right (mul_nonneg ht.le hd)).trans hv⟩

#print axioms to_candidate


theorem ds_pos {A B : Point} (hne : A ≠ B) : 0 < ds A B := by
  unfold ds
  by_contra! h
  exact hne (Prod.ext (by nlinarith [sq_nonneg (A.2 - B.2)])
    (by nlinarith [sq_nonneg (A.1 - B.1)]))

#print axioms ds_pos

theorem contact_circle (hx : p ∈ tight S l) : ds p l.center = l.radiusSq := by
  linarith only [l.power p, (mem_tight.mp hx).2]

#print axioms contact_circle

/-- Three distinct contacts on a circle are noncollinear. -/
theorem noncollinear {A B C : Point} (ha : A ∈ tight S l) (hb : B ∈ tight S l)
    (hc : C ∈ tight S l) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    turn A B C ≠ 0 := by
  intro h
  have he := chord_power C ((contact_circle ha).trans (contact_circle hb).symm)
  rw [contact_circle ha,contact_circle hc,sub_self,mul_zero,h,zero_mul,sub_zero] at he
  have hh := (mul_eq_zero.mp he.symm).resolve_left (ds_pos hab).ne'
  have hd := chord_components A B C
  rw [h,← sub_eq_zero.mp hh] at hd
  linarith only [hd,mul_pos (ds_pos hac) (ds_pos hbc)]

#print axioms noncollinear

/-- A finite family of possible supporting planes, including all
cocircular degeneracies without special tie breaking. -/
theorem finite_candidates (S : Finset Point) : {k : Lift | candidate S k}.Finite := by
  let fiber (A B C : Point) := {k : Lift |
    A ∈ tight S k ∧ B ∈ tight S k ∧ C ∈ tight S k ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C}
  have hf (A B C : Point) : (fiber A B C).Subsingleton := by
    rintro l ⟨ha,hb,hc,hab,hac,hbc⟩ k ⟨ha',hb',hc',_⟩
    exact unique (noncollinear ha hb hc hab hac hbc)
      ((mem_tight.mp ha).2.trans (mem_tight.mp ha').2.symm)
      ((mem_tight.mp hb).2.trans (mem_tight.mp hb').2.symm)
      ((mem_tight.mp hc).2.trans (mem_tight.mp hc').2.symm)
  have hs : (S : Set Point).Finite := S.finite_toSet
  have hu : (⋃ A ∈ (S : Set Point), ⋃ B ∈ (S : Set Point), ⋃ C ∈ (S : Set Point),
      fiber A B C).Finite :=
    hs.biUnion (fun A _ => hs.biUnion (fun B _ => hs.biUnion (fun C _ => (hf A B C).finite)))
  refine hu.subset ?_
  rintro k ⟨_,hcard⟩
  obtain ⟨A,ha,B,hb,C,hc,h⟩ := Finset.two_lt_card.mp hcard
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨A,(mem_tight.mp ha).1,B,(mem_tight.mp hb).1,C,(mem_tight.mp hc).1,ha,hb,hc,h⟩

#print axioms finite_candidates

/-- Represent a continuous separating functional minus a constant by a lift. -/
theorem separator (hp : p ∉ convexHull ℝ (tight S l : Set Point)) :
    ∃ d : Lift, 0 < d.val p ∧ ∀ x ∈ tight S l, d.val x < 0 := by
  have hcl := ((tight S l).finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hp
  let d : Lift := ⟨f (1,0),f (0,1),-u⟩
  have hd (x : Point) : d.val x = f x - u := by
    have hx : x.1 • ((1,0) : Point) + x.2 • ((0,1) : Point) = x := by ext <;> simp
    have he := congrArg f hx
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
    simp only [d,val]
    linarith
  refine ⟨d, by rw [hd]; linarith, fun x hx => ?_⟩
  rw [hd]
  exact sub_neg.mpr (hf x (subset_convexHull ℝ _ hx))

#print axioms separator

/-- The tight sites of an optimal plane span the query point. -/
theorem support (hs : spans S) (hp : p ∈ convexHull ℝ (S : Set Point)) :
    ∃ l : Lift, candidate S l ∧ p ∈ convexHull ℝ (tight S l : Set Point) := by
  classical
  let T := (finite_candidates S).toFinset
  have hT (k : Lift) : k ∈ T ↔ candidate S k := Set.Finite.mem_toFinset _
  have h0 : feasible S ⟨0,0,0⟩ := by
    intro q _
    simp only [val, zero_mul, add_zero, height]
    positivity
  obtain ⟨k,hk,_⟩ := to_candidate hs hp h0
  obtain ⟨l,hl,hm⟩ := T.exists_max_image (fun l => l.val p) ⟨k,(hT k).mpr hk⟩
  have hc := (hT l).mp hl
  refine ⟨l,hc,?_⟩
  by_contra h
  obtain ⟨d,hd,hn⟩ := separator h
  obtain ⟨t,ht,hu,_⟩ := pivot hc.1 (fun q hq => (hn q hq).le) (positive_site hp hd)
  obtain ⟨v,hv,he⟩ := to_candidate hs hp hu
  rw [shift_val] at he
  linarith only [he,mul_pos ht hd,hm v ((hT v).mpr hv)]

#print axioms support


/-- The planar Carathéodory bound, padded to exactly three contacts if
the point lies on a lower-dimensional face. -/
theorem three_contacts (hc : candidate S l) (hp : p ∈ convexHull ℝ (tight S l : Set Point)) :
    ∃ A ∈ tight S l, ∃ B ∈ tight S l, ∃ C ∈ tight S l,
      0 < turn A B C ∧ p ∈ convexHull ℝ ({A,B,C} : Set Point) := by
  classical
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨t,ht,hi,hp⟩ := hp
  have h3 : t.card ≤ 3 := by
    have h := hi.card_le_finrank_succ
    have hd := (vectorSpan ℝ (Set.range ((↑) : t → Point))).finrank_le
    have he : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
    rw [he] at hd
    rw [Fintype.card_coe] at h
    exact h.trans (Nat.succ_le_succ hd)
  obtain ⟨u,htu,hu,hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.coe_subset.mp ht) h3 hc.2
  obtain ⟨A,B,C,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hcard
  have ha : A ∈ tight S l := hu (by simp)
  have hb : B ∈ tight S l := hu (by simp)
  have hc' : C ∈ tight S l := hu (by simp)
  have hv := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr htu) hp
  simp only [Finset.coe_insert, Finset.coe_singleton] at hv
  rcases (noncollinear ha hb hc' hab hac hbc).lt_or_gt with h|h
  · exact ⟨B,hb,A,ha,C,hc',by rw [turn_swap]; linarith,
      by rw [Set.insert_comm B A]; exact hv⟩
  · exact ⟨A,ha,B,hb,C,hc',h,hv⟩

#print axioms three_contacts

/-- Oriented triples from all lower supporting planes. -/
def good (S : Finset Point) (f : Face) : Prop :=
  0 < turn f.a f.b f.c ∧ ∃ l : Lift, candidate S l ∧ f.o = l.center ∧
    f.a ∈ tight S l ∧ f.b ∈ tight S l ∧ f.c ∈ tight S l

theorem finite_good (S : Finset Point) : {f : Face | good S f}.Finite := by
  have hs := S.finite_toSet
  let pack : Point × Point × Point × Lift → Face :=
    fun q => ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.center⟩
  refine ((hs.prod (hs.prod (hs.prod (finite_candidates S)))).image pack).subset ?_
  rintro ⟨a,b,c,o⟩ ⟨_,k,hk,he,ha,hb,hc⟩
  change o = k.center at he
  subst o
  exact ⟨(a,b,c,k),⟨(mem_tight.mp ha).1,(mem_tight.mp hb).1,(mem_tight.mp hc).1,hk⟩,rfl⟩

#print axioms finite_good

def faces (S : Finset Point) : Finset Face := (finite_good S).toFinset

theorem mem_faces {f : Face} : f ∈ faces S ↔ good S f := Set.Finite.mem_toFinset _

#print axioms mem_faces

theorem oriented {f : Face} (hf : f ∈ faces S) : 0 < turn f.a f.b f.c :=
  (mem_faces.mp hf).1

#print axioms oriented

theorem rotate {f : Face} (hf : f ∈ faces S) : f.rot ∈ faces S := by
  obtain ⟨ht,k,hk,ho,ha,hb,hc⟩ := mem_faces.mp hf
  refine mem_faces.mpr ⟨?_,k,hk,ho,hb,hc,ha⟩
  change 0 < turn f.b f.c f.a
  unfold turn at *
  linarith only [ht]

#print axioms rotate

/-- Construct the finite empty-circumcircle cover, with all cyclic
orders of the positively oriented faces. -/
theorem empty_cover (hs : spans S) : EmptyCover (S : Set Point) (faces S) := by
  constructor
  · intro p hp
    obtain ⟨l,hl,hp⟩ := support hs hp
    obtain ⟨a,ha,b,hb,c,hc,ht,hv⟩ := three_contacts hl hp
    exact ⟨⟨a,b,c,l.center⟩,mem_faces.mpr ⟨ht,l,hl,rfl,ha,hb,hc⟩,hv⟩
  · intro f hf p hp
    obtain ⟨_,l,_,_,ha,hb,hc⟩ := mem_faces.mp hf
    rcases (show p = f.a ∨ p = f.b ∨ p = f.c from hp) with rfl|rfl|rfl
    · exact (mem_tight.mp ha).1
    · exact (mem_tight.mp hb).1
    · exact (mem_tight.mp hc).1
  · intro f hf p hp
    obtain ⟨_,l,_,ho,ha,hb,hc⟩ := mem_faces.mp hf
    rw [ho,contact_circle ha]
    rcases (show p = f.a ∨ p = f.b ∨ p = f.c from hp) with rfl|rfl|rfl
    · exact contact_circle ha
    · exact contact_circle hb
    · exact contact_circle hc
  · intro f hf p hp
    obtain ⟨_,l,hl,ho,ha,_⟩ := mem_faces.mp hf
    rw [ho,contact_circle ha]
    linarith only [l.power p,hl.1 p hp]

#print axioms empty_cover


/-- Three contacts in counterclockwise order are a face, irrespective
of any additional sites on the same circle. -/
theorem face_of_contacts {A B C : Point} (hl : feasible S l)
    (ha : A ∈ tight S l) (hb : B ∈ tight S l) (hc : C ∈ tight S l)
    (ht : 0 < turn A B C) :
    (⟨A,B,C,l.center⟩ : Face) ∈ faces S := by
  have hab : A ≠ B := by rintro rfl; simp [turn] at ht
  have hac : A ≠ C := by
    rintro rfl
    exact ht.ne' (by unfold turn; ring)
  have hbc : B ≠ C := by
    rintro rfl
    exact ht.ne' (by unfold turn; ring)
  have hcard : 3 ≤ (tight S l).card :=
    Finset.two_lt_card.mpr ⟨A,ha,B,hb,C,hc,hab,hac,hbc⟩
  exact mem_faces.mpr ⟨ht,l,⟨hl,hcard⟩,rfl,ha,hb,hc⟩

#print axioms face_of_contacts

/-- An edge has a reverse incidence if any site is strictly on its
right. Pivot the supporting plane about the lifted edge. -/
theorem neighbor {f : Face} (hf : f ∈ faces S)
    (hex : ∃ q ∈ S, turn f.a f.b q < 0) :
    ∃ g ∈ faces S, g.a = f.b ∧ g.b = f.a := by
  obtain ⟨_,l,hl,_,ha,hb,_⟩ := mem_faces.mp hf
  let d := turnLift f.b f.a
  have he (q : Point) : d.val q = turn f.b f.a q := turnLift_val _ _ _
  by_cases h : ∃ q ∈ tight S l, 0 < d.val q
  · obtain ⟨q,hq,hpos⟩ := h
    rw [he] at hpos
    exact ⟨_,face_of_contacts hl.1 hb ha hq hpos,rfl,rfl⟩
  push Not at h
  obtain ⟨q,hq,hneg⟩ := hex
  have hup : 0 < d.val q := by rw [he,turn_swap]; exact neg_pos.mpr hneg
  obtain ⟨t,_,hk,z,hz,hpos⟩ := pivot hl.1 h ⟨q,hq,hup⟩
  have keep (x : Point) (hx : x ∈ tight S l) (ht : turn f.b f.a x = 0) :
      x ∈ tight S (l.shift d t) := by
    obtain ⟨hs,hx⟩ := mem_tight.mp hx
    exact mem_tight.mpr ⟨hs,by rw [shift_val,he,ht,mul_zero,add_zero,hx]⟩
  rw [he] at hpos
  exact ⟨_,face_of_contacts hk (keep _ hb (by unfold turn; ring))
    (keep _ ha (by unfold turn; ring)) hz hpos,rfl,rfl⟩

#print axioms neighbor

/-- A finite configuration with specified coordinates. -/
def siteSet {I : Type*} [Fintype I] (z : I → Point) := Finset.univ.image z

theorem sites_coe {I : Type*} [Fintype I] (z : I → Point) :
    (siteSet z : Set Point) = Set.range z := by
  simp [siteSet]

#print axioms sites_coe

theorem cover_range {I : Type*} [Fintype I] (z : I → Point) (hs : spans (siteSet z)) :
    EmptyCover (Set.range z) (faces (siteSet z)) := by
  have h := empty_cover hs
  rw [sites_coe] at h
  exact h

#print axioms cover_range

end Lift
end
end ErdosOlerCore.Delaunay

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore.Delaunay
open ErdosOlerCore.Delaunay.Lift

variable {m n k : ℕ} {L : ℝ} (P : Normalized m L)

/-- The three occupied corners already give noncollinearity. -/
theorem spans_sites : spans (siteSet P.coord) := by
  obtain ⟨a,hax,hay⟩ := P.left
  obtain ⟨b,hbx,hby⟩ := P.right
  obtain ⟨c,hcx,hcy⟩ := P.top
  have hm (i : Fin m) : P.coord i ∈ siteSet P.coord :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨_,hm a,_,hm b,_,hm c,?_⟩
  simp only [coord,turn,hax,hay,hbx,hby,hcx,hcy,sub_zero,zero_mul]
  have hl := P.pos
  positivity

#print axioms spans_sites

theorem spans_copies : spans (siteSet P.copyCoord) := by
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := P.spans_sites
  have hs : siteSet P.coord ⊆ siteSet P.copyCoord := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _,rfl⟩
  exact ⟨a,hs ha,b,hs hb,c,hs hc,h⟩

#print axioms spans_copies

theorem triangle_cover : EmptyCover (Set.range P.coord) (faces (siteSet P.coord)) :=
  cover_range _ P.spans_sites

#print axioms triangle_cover

theorem rhombus_cover : EmptyCover (Set.range P.copyCoord) (faces (siteSet P.copyCoord)) :=
  cover_range _ P.spans_copies

#print axioms rhombus_cover

/-- Only physical-face membership, rotation and boundary incidence
remain as disk data in the triangle. -/
theorem triangle_subdisk {F : Finset Face} (physical : F ⊆ faces (siteSet P.coord))
    (rot : ∀ f ∈ F, f.rot ∈ F)
    (boundary : ∀ f ∈ F, Listed P f ∨ ∃ g ∈ F, g.a = f.b ∧ g.b = f.a) :
    Disk (region L) (Set.range P.coord) F :=
  P.disk_of_listed P.triangle_cover physical rot (fun _ hf => oriented (physical hf)) boundary

#print axioms triangle_subdisk

/-- The analogous specialization for the reflected container. -/
theorem reflected_subdisk {F : Finset Face}
    (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1)
    (hc : P.strip.card + 1 = k) (physical : F ⊆ faces (siteSet P.copyCoord))
    (rot : ∀ f ∈ F, f.rot ∈ F)
    (boundary : ∀ f ∈ F, RhombusListed P f ∨ ∃ g ∈ F, g.a = f.b ∧ g.b = f.a) :
    Disk (rhombusRegion L) (Set.range P.copyCoord) F :=
  P.rhombus_disk hk hm hL hc P.rhombus_cover physical rot (fun _ hf => oriented (physical hf)) boundary

#print axioms reflected_subdisk

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
