import DefectClassification
import DiskMetricBridge

/-!
# High positive excess

Finite tests for §7 of Wang, Yue and Zeng, arXiv:2612.21789v1.
The arguments use the embedded disk's actual indicator and weight
inequalities. The local incidence patterns and the topological information
about flips are separate geometric inputs.
-/

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]

/-- The sign weight in units of one third. -/
def sign (d : ℤ) : ℤ := if 0 < d then 1 else if d < 0 then -1 else 0

def erased (d : V → ℤ) (x y v : V) : ℤ :=
  if v = x ∨ v = y then 0 else sign (d v)

omit [Fintype V] in
theorem erased_range (d : V → ℤ) (x y v : V) :
    -1 ≤ erased d x y v ∧ erased d x y v ≤ 1 ∧
    (erased d x y v = 1 → 0 < d v ∧ v ≠ x ∧ v ≠ y) ∧
    (erased d x y v = -1 → d v < 0 ∧ v ≠ x ∧ v ≠ y) := by
  unfold erased sign
  split_ifs <;> grind

#print axioms erased_range

theorem erased_mass (d : V → ℤ) (hz : ∑ i, d i = 0)
    (x y : V) (hx : |d x| ≤ 1) (hy : |d y| ≤ 1) :
    2 * posExcess d - 2 ≤ ∑ v, erased d x y v * d v := by
  rw [abs_le] at hx hy
  have hp (v : V) : 2 * max (d v) 0 - d v ≤
      erased d x y v * d v + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
    unfold erased sign
    by_cases hv : v = x
    · subst v; simp; split_ifs <;> omega
    by_cases hw : v = y
    · subst v; simp [hv]; omega
    simp [hv,hw]
    split_ifs <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hp v)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hz,Finset.sum_add_distrib,
    Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  unfold posExcess
  omega

#print axioms erased_mass

/-- Integer form of the face, edge and wall tests. -/
theorem scaled_weight (G : DefectGraph V) (a : V → ℤ) (s : ℤ) (hs : 0 < s)
    (face : ∀ i j k, G.face i j k →
      a i+a j+a k - 3 * min (a i) (min (a j) (a k)) ≤ 2*s)
    (edge : ∀ i j k l, G.adj i j → G.oppPair i j k l → a i+a j-a k-a l ≤ s)
    (walls : ∀ i u v, 5*(max (a i-a u) 0 + max (a i-a v) 0) ≤ 12*s) :
    3 * (∑ v, a v * G.d v) < 10*s := by
  have h : (0 : ℝ) < s := by exact_mod_cast hs
  have hm (x y : ℤ) : min ((x : ℝ)/s) ((y : ℝ)/s) = ((min x y : ℤ) : ℝ)/s := by
    rw [Int.cast_min, min_div_div_right h.le]
  have hw (x y : ℤ) : max ((x : ℝ)/s - (y : ℝ)/s) 0 = ((max (x-y) 0 : ℤ) : ℝ)/s := by
    rw [← sub_div,Int.cast_max,Int.cast_sub,Int.cast_zero,← max_div_div_right h.le,zero_div]
  have hineq := G.weight_ineq (fun v => (a v : ℝ)/s) (by
    intro i j k hijk
    have h₀ : (a i : ℝ)+a j+a k-3*(min (a i) (min (a j) (a k)) : ℤ) ≤ 2*s := by
      exact_mod_cast face i j k hijk
    rw [hm,hm]
    field_simp
    linarith only [h₀]) (by
    intro i j k l hij hijkl
    have h₀ : (a i : ℝ)+a j-a k-a l ≤ s := by exact_mod_cast edge i j k l hij hijkl
    field_simp
    linarith only [h₀]) (by
    intro i u v
    have h₀ : 5*(((max (a i-a u) 0 : ℤ) : ℝ) + (max (a i-a v) 0 : ℤ)) ≤ 12*s := by
      exact_mod_cast walls i u v
    rw [hw,hw]
    field_simp
    linarith only [h₀])
  simp_rw [div_mul_eq_mul_div] at hineq
  rw [← Finset.sum_div,div_lt_div_iff₀ h (by norm_num),mul_comm _ 3] at hineq
  exact_mod_cast hineq

#print axioms scaled_weight

variable (G : DefectGraph V)

def Critical (i j k l : V) : Prop :=
  G.adj i j ∧ G.oppPair i j k l ∧ 0 < G.d i ∧ 0 < G.d j ∧ G.d k < 0 ∧ G.d l < 0

def touches (v i j k l : V) : Prop := i = v ∨ j = v ∨ k = v ∨ l = v

/-- Lemma 7.3. Erasing two unit defects must leave a critical quadruple. -/
theorem uncovered (hp : posExcess G.d = 6)
    (x y : V) (hx : |G.d x| ≤ 1) (hy : |G.d y| ≤ 1) :
    ∃ i j k l, Critical G i j k l ∧ ¬ touches x i j k l ∧ ¬ touches y i j k l := by
  by_contra! no
  let a := erased G.d x y
  have hr (v : V) := erased_range G.d x y v
  have h := scaled_weight G a 3 (by decide) (by
    intro i j k _
    unfold a
    have hi := hr i
    have hj := hr j
    have hk := hr k
    omega) (by
    intro i j k l hij hijkl
    unfold a
    have hi := hr i
    have hj := hr j
    have hk := hr k
    have hl := hr l
    by_contra! h
    obtain ⟨pi,ix,iy⟩ := hi.2.2.1 (by omega)
    obtain ⟨pj,jx,jy⟩ := hj.2.2.1 (by omega)
    obtain ⟨nk,kx,ky⟩ := hk.2.2.2 (by omega)
    obtain ⟨nl,lx,ly⟩ := hl.2.2.2 (by omega)
    have ht := no i j k l ⟨hij,hijkl,pi,pj,nk,nl⟩
    simp [touches,ix,iy,jx,jy,kx,ky,lx,ly] at ht) (by
    intro i j k
    unfold a
    have hi := hr i
    have hj := hr j
    have hk := hr k
    omega)
  have ha := erased_mass G.d G.sum_d_zero x y hx hy
  unfold a at h
  omega

#print axioms uncovered

/-! ## Matching flips for six units of excess -/

def incidence (tips : Fin 3 → V × V) (i : Fin 3) (x : V) : ℤ :=
  if x = (tips i).1 ∨ x = (tips i).2 then 1 else 0

def uses (tips : Fin 3 → V × V) (x : V) : ℤ := ∑ i, incidence tips i x

def repeated (d : V → ℤ) (tips : Fin 3 → V × V) (v : V) : Prop :=
  d v = -1 ∧ uses tips v = 2

/-- A perfect critical matching removes exactly the positive part of
the old defects. The lower bound is the geometric input from Lemma 5.3. -/
structure MatchingFlip (d : V → ℤ) (tips : Fin 3 → V × V) : Prop where
  negative : ∀ i, d (tips i).1 < 0 ∧ d (tips i).2 < 0
  twice : ∀ v, uses tips v ≤ 2
  lower : 2 ≤ posExcess (fun v => min (d v) 0 + uses tips v)

variable {d : V → ℤ} {tips : Fin 3 → V × V}

theorem MatchingFlip.survivors (f : MatchingFlip d tips) :
    ∃ x y, x ≠ y ∧ repeated d tips x ∧ repeated d tips y := by
  classical
  let A := Finset.univ.filter (repeated d tips)
  have he (v : V) :
      max (min (d v) 0 + uses tips v) 0 = (if v ∈ A then (1 : ℤ) else 0) := by
    have h := f.twice v
    have hv : 0 ≤ d v → uses tips v = 0 := by
      intro hd
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨ha,hb⟩ := f.negative i
      unfold incidence
      split
      next hc => rcases hc with rfl|rfl <;> omega
      rfl
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,repeated]
    split <;> omega
  have h := f.lower
  unfold posExcess at h
  simp_rw [he] at h
  rw [Finset.sum_boole] at h
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at h
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  exact ⟨x,y,hxy,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

#print axioms MatchingFlip.survivors

/-- The theta graph cannot have a perfect critical matching: a degree-four
opposite on each edge leaves at most three degree-five incidences. -/
theorem MatchingFlip.theta (f : MatchingFlip d tips)
    (deep : ∀ i, d (tips i).1 ≤ -2 ∨ d (tips i).2 ≤ -2) : False := by
  obtain ⟨x,y,hxy,⟨hx,hc⟩,⟨hy,hd⟩⟩ := f.survivors
  have h (i : Fin 3) : incidence tips i x + incidence tips i y ≤ 1 := by
    have hi := deep i
    unfold incidence
    split_ifs <;> grind
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib] at ht
  change uses tips x + uses tips y ≤ _ at ht
  rw [hc,hd] at ht
  norm_num at ht

#print axioms MatchingFlip.theta

/-- Cyclic indices 0..5, with index 6 reserved for the theta chord 0--3. -/
def incident (i : Fin 6) (e : Fin 7) : Prop :=
  if e = 6 then i = 0 ∨ i = 3 else e.val = i.val ∨ (e.val + 1) % 6 = i.val

def interval (i : Fin 6) (e : Fin 7) : Prop :=
  e.val = i.val ∨ e.val = (i.val+1)%6 ∨ e.val = (i.val+2)%6

def matching (s : Fin 3) (i : Fin 3) : Fin 7 :=
  (![![0,2,4],![1,3,5],![1,4,6]] : Fin 3 → Fin 3 → Fin 7) s i

instance (i : Fin 6) (e : Fin 7) : Decidable (incident i e) := by unfold incident; infer_instance
instance (i : Fin 6) (e : Fin 7) : Decidable (interval i e) := by unfold interval; infer_instance

/-- The two alternating matchings and the one using the chord exhaust
the possibilities. Missing an edge of each gives a two-vertex cover. -/
theorem missing_edges : ∀ i j k : Fin 3, ∃ a b : Fin 6, ∀ e : Fin 7,
    e = matching 0 i ∨ e = matching 1 j ∨ e = matching 2 k ∨ incident a e ∨ incident b e := by
  decide

#print axioms missing_edges

theorem missing_cycle : ∀ i j : Fin 3, ∃ a b : Fin 6, ∀ e : Fin 7,
    e = matching 0 i ∨ e = matching 1 j ∨ e = 6 ∨ incident a e ∨ incident b e := by
  decide

#print axioms missing_cycle

theorem mixed_cover : ∀ i j k : Fin 6, i ≠ j → i.val%2 = j.val%2 → i.val%2 ≠ k.val%2 →
    ∃ s a : Fin 6, (s = i ∨ s = j) ∧ ∀ e : Fin 7,
      e = 6 ∨ e.val = k.val ∨ interval s e ∨ incident a e := by
  decide

#print axioms mixed_cover

theorem full_cover : ∀ i j k l : Fin 6, i ≠ j → k ≠ l → i.val%2 = 0 → j.val%2 = 0 →
    k.val%2 = 1 → l.val%2 = 1 → ∃ s t : Fin 6, (s = i ∨ s = j) ∧ (t = k ∨ t = l) ∧
      ∀ e : Fin 7, e = 6 ∨ interval s e ∨ interval t e := by
  decide

#print axioms full_cover

def tip (f : Fin 7 → V × V) (e : Fin 7) (v : V) : Prop :=
  v = (f e).1 ∨ v = (f e).2

/-- Positive vertices are numbered cyclically, with an optional long
diagonal. Record the two opposite vertices of each critical edge. -/
structure SixFrame (G : DefectGraph V) where
  p : Fin 6 → V
  tips : Fin 7 → V × V
  active : Fin 7 → Prop
  unit : ∀ i, G.d (p i) = 1
  labels : ∀ i j k l, Critical G i j k l → ∃ e, active e ∧
    (∀ a, incident a e → i = p a ∨ j = p a) ∧
    (∀ a, tip tips e a → k = a ∨ l = a)
  flips : ∀ s, (∀ i, active (matching s i)) → MatchingFlip G.d (tips ∘ matching s)

variable {G}

namespace SixFrame

variable (F : SixFrame G)

def marked (x : V) (e : Fin 7) : Prop :=
  tip F.tips e x ∨ ∃ a, incident a e ∧ x = F.p a

theorem no_cover (hp : posExcess G.d = 6)
    (x y : V) (hx : |G.d x| ≤ 1) (hy : |G.d y| ≤ 1)
    (hc : ∀ e, F.active e → F.marked x e ∨ F.marked y e) : False := by
  obtain ⟨i,j,k,l,h,hn,hm⟩ := uncovered G hp x y hx hy
  obtain ⟨e,he,hp',ht⟩ := F.labels i j k l h
  have h₁ (v : V) (hv : F.marked v e) : touches v i j k l := by
    rcases hv with hv | ⟨a,ha,rfl⟩
    · exact Or.inr (Or.inr (ht _ hv))
    rcases hp' _ ha with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  exact (hc e he).elim (fun h => hn (h₁ _ h)) (fun h => hm (h₁ _ h))

#print axioms no_cover

theorem no_spokes (hp : posExcess G.d = 6) (a b : Fin 6)
    (hc : ∀ e, F.active e → incident a e ∨ incident b e) : False := by
  apply F.no_cover hp (F.p a) (F.p b) (by rw [F.unit]; decide) (by rw [F.unit]; decide)
  intro e he
  exact (hc e he).imp (fun h => Or.inr ⟨a,h,rfl⟩) (fun h => Or.inr ⟨b,h,rfl⟩)

#print axioms no_spokes

def perfect (s : Fin 3) := ∀ i, F.active (matching s i)

theorem theta (hp : posExcess G.d = 6)
    (deep : ∀ e, F.active e → G.d (F.tips e).1 ≤ -2 ∨ G.d (F.tips e).2 ≤ -2) : False := by
  have miss (s : Fin 3) : ∃ i, ¬ F.active (matching s i) := by
    by_contra! h
    exact (F.flips s h).theta (fun i => deep _ (h i))
  obtain ⟨i,hi⟩ := miss 0
  obtain ⟨j,hj⟩ := miss 1
  obtain ⟨k,hk⟩ := miss 2
  obtain ⟨a,b,h⟩ := missing_edges i j k
  apply F.no_spokes hp a b
  intro e he
  rcases h e with rfl|rfl|rfl|h
  · exact (hi he).elim
  · exact (hj he).elim
  · exact (hk he).elim
  · exact h

#print axioms theta

/-- Link information used only for perfect matchings of the six-cycle.
Four positive neighbors of a degree-five vertex occur in a path. The
corresponding three-edge intervals cannot agree for distinct vertices. -/
structure Cycle : Prop where
  no_chord : ¬ F.active 6
  path : ∀ s : Fin 3, s ≠ 2 → F.perfect s → ∃ start : V → Fin 6,
    (∀ x, repeated G.d (F.tips ∘ matching s) x →
      (start x).val % 2 = s.val ∧
      ∀ e, interval (start x) e → tip F.tips e x) ∧
    ∀ x y, repeated G.d (F.tips ∘ matching s) x →
      repeated G.d (F.tips ∘ matching s) y → start x = start y → x = y

def witnessed (a : Fin 6) :=
  ∃ x, G.d x = -1 ∧ ∀ e, interval a e → tip F.tips e x

theorem intervals (C : F.Cycle) (s : Fin 3) (hs : s ≠ 2) (h : F.perfect s) :
    ∃ i j : Fin 6, i ≠ j ∧ i.val%2 = s.val ∧ j.val%2 = s.val ∧
      F.witnessed i ∧ F.witnessed j := by
  obtain ⟨x,y,hne,hx,hy⟩ := (F.flips s h).survivors
  obtain ⟨start,hn,hu⟩ := C.path s hs h
  refine ⟨start x,start y,fun e => hne (hu x y hx hy e),(hn _ hx).1,(hn _ hy).1,
    ⟨x,hx.1,(hn _ hx).2⟩,⟨y,hy.1,(hn _ hy).2⟩⟩

#print axioms intervals

theorem mixed (C : F.Cycle) (hp : posExcess G.d = 6) (s t : Fin 3)
    (hs : s ≠ 2) (ht : t ≠ 2) (hne : s ≠ t) (h : F.perfect s) (h' : ¬ F.perfect t) :
    False := by
  obtain ⟨i,j,hij,hi,hj,wi,wj⟩ := F.intervals C s hs h
  unfold perfect at h'
  push Not at h'
  obtain ⟨k,hk⟩ := h'
  have hmk : (matching t k).val < 6 ∧ (matching t k).val%2 = t.val := by
    revert ht
    fin_cases t <;> fin_cases k <;> decide
  let m : Fin 6 := ⟨_,hmk.1⟩
  obtain ⟨z,a,hz,hcov⟩ := mixed_cover i j m hij (hi.trans hj.symm)
    (by rw [hi]; exact fun e => hne (Fin.ext (e.trans hmk.2)))
  obtain ⟨x,hx,htip⟩ : F.witnessed z := by rcases hz with rfl|rfl <;> assumption
  apply F.no_cover hp x (F.p a) (by rw [hx]; decide) (by rw [F.unit]; decide)
  intro e he
  rcases hcov e with rfl|heq|h₁|h₂
  · exact (C.no_chord he).elim
  · exact (hk ((Fin.ext heq : e = matching t k) ▸ he)).elim
  · exact Or.inl (Or.inl (htip _ h₁))
  · exact Or.inr (Or.inr ⟨a,h₂,rfl⟩)

#print axioms mixed

theorem cycle (C : F.Cycle) (hp : posExcess G.d = 6) : False := by
  by_cases h₀ : F.perfect 0
  · by_cases h₁ : F.perfect 1
    · obtain ⟨i,j,hij,hi,hj,wi,wj⟩ := F.intervals C 0 (by decide) h₀
      obtain ⟨k,l,hkl,hk,hl,wk,wl⟩ := F.intervals C 1 (by decide) h₁
      obtain ⟨s,t,hs,ht,hcov⟩ := full_cover i j k l hij hkl hi hj hk hl
      obtain ⟨x,hx,tx⟩ : F.witnessed s := by rcases hs with rfl|rfl <;> assumption
      obtain ⟨y,hy,ty⟩ : F.witnessed t := by rcases ht with rfl|rfl <;> assumption
      apply F.no_cover hp x y (by rw [hx]; decide) (by rw [hy]; decide)
      intro e he
      rcases hcov e with rfl|h|h
      · exact (C.no_chord he).elim
      · exact Or.inl (Or.inl (tx _ h))
      · exact Or.inr (Or.inl (ty _ h))
    exact F.mixed C hp 0 1 (by decide) (by decide) (by decide) h₀ h₁
  by_cases h₁ : F.perfect 1
  · exact F.mixed C hp 1 0 (by decide) (by decide) (by decide) h₁ h₀
  unfold perfect at h₀ h₁
  push Not at h₀ h₁
  obtain ⟨i,hi⟩ := h₀
  obtain ⟨j,hj⟩ := h₁
  obtain ⟨a,b,h⟩ := missing_cycle i j
  apply F.no_spokes hp a b
  intro e he
  rcases h e with rfl|rfl|rfl|h
  · exact (hi he).elim
  · exact (hj he).elim
  · exact (C.no_chord he).elim
  · exact h

#print axioms cycle

end SixFrame

/-! ## Tests on physical disk incidences -/

variable {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- Keep the cyclic wall test. Replacing it by a test on every triple
would exclude the signed weights at the high vertices. -/
theorem scaled_disk (H : L.Tight) (a : V → ℤ) (s : ℤ) (hs : 0 < s)
    (face : ∀ c, a (M.src c)+a (M.dst c)-2*a (M.p c) ≤ 2*s)
    (edge : ∀ i, a (M.src (M.left i))+a (M.dst (M.left i)) -
      a (M.p (M.left i)) - a (M.p (M.right i)) ≤ s)
    (wall : ∀ i, 0 < L.u i →
      5*(max 0 (a (M.w i)-a (M.w (M.s i))) +
         max 0 (a (M.w i)-a (M.w (M.s.symm i)))) ≤ 12*s) :
    3 * (∑ v, a v * L.defect v) < 10*s := by
  have h : (0 : ℝ) < s := by exact_mod_cast hs
  let b := fun v => (a v : ℝ)/s
  have hf : M.testFace b := by
    intro c
    have h₀ : (a (M.src c):ℝ)+a (M.dst c)-2*a (M.p c) ≤ 2*s := by exact_mod_cast face c
    unfold Mesh.q b
    field_simp
    linarith only [h₀]
  have he : M.testEdge b := by
    intro i
    have h₀ : (a (M.src (M.left i)):ℝ)+a (M.dst (M.left i)) -
        a (M.p (M.left i)) - a (M.p (M.right i)) ≤ s := by exact_mod_cast edge i
    unfold b
    field_simp
    linarith only [h₀]
  have hw : L.testWall b := by
    intro i hi
    have h₀ : 5*(((max 0 (a (M.w i)-a (M.w (M.s i))) : ℤ) : ℝ) +
        (max 0 (a (M.w i)-a (M.w (M.s.symm i))) : ℤ)) ≤ 12*s := by
      exact_mod_cast wall i hi
    have hmax (x y : V) :
        max 0 (b x - b y) = ((max 0 (a x-a y) : ℤ) : ℝ)/s := by
      unfold b
      rw [← sub_div,Int.cast_max,Int.cast_sub,Int.cast_zero,← max_div_div_right h.le,zero_div]
    rw [hmax,hmax]
    field_simp
    linarith only [h₀]
  have hi := L.eq41 H hf he hw
  unfold b at hi
  simp_rw [div_mul_eq_mul_div] at hi
  rw [← Finset.sum_div,div_lt_div_iff₀ h (by norm_num),mul_comm _ 3] at hi
  exact_mod_cast hi

#print axioms scaled_disk

/-- A marking includes all positive sites, possibly some regular sites
and at most t sites of degree five. Count unsupported edges on the disk. -/
def Marking (L : Walls M) (t : ℕ) : Prop :=
  ∃ X : Finset V, (∀ v, 0 < L.defect v → v ∈ X) ∧
    (∀ v ∈ X, -1 ≤ L.defect v) ∧ (X.filter (fun v => L.defect v < 0)).card ≤ t ∧
    (M.unsupported X).card ≤ 1

theorem marked (H : L.Tight) {t : ℕ} (h : Marking L t) :
    posExcess L.defect ≤ 3+t := by
  obtain ⟨X,hp,hmin,hcount,hu⟩ := h
  have hsum : posExcess L.defect = ∑ v ∈ X, max (L.defect v) 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ X)
    intro v _ hv
    exact max_eq_right (le_of_not_gt (fun h => hv (hp v h)))
  have hpos : ∀ v ∈ X, max (L.defect v) 0 =
      L.defect v + if L.defect v < 0 then 1 else 0 := by
    intro v hv
    have := hmin v hv
    split <;> omega
  rw [Finset.sum_congr rfl hpos,Finset.sum_add_distrib,Finset.sum_boole] at hsum
  have hi := L.indicator_bound H X
  omega

#print axioms marked

/-! ## Five units -/

/-- In the path ABCDE the two end edges form an induced matching.
A disjoint critical pair brings a common degree-five opposite into the
marking. The two path-plus-isolated tests finish the case. -/
structure FivePath (L : Walls M) where
  crit : Fin 4 → Prop
  matching : crit 0 ∨ crit 3
  left : crit 0 ∨ crit 1
  right : crit 2 ∨ crit 3
  support : ∀ i j : Fin 4, i.val + 1 < j.val → crit i → crit j → Marking L 1

theorem FivePath.exclude (A : FivePath L) (H : L.Tight)
    (hp : posExcess L.defect = 5) : False := by
  have bad (i j : Fin 4) (hij : i.val+1 < j.val) (hi : A.crit i) (hj : A.crit j) : False := by
    have := marked H (A.support i j hij hi hj)
    omega
  rcases A.matching with h|h
  · exact A.right.elim (bad 0 2 (by decide) h) (bad 0 3 (by decide) h)
  · exact A.left.elim (fun h' => bad 0 3 (by decide) h' h)
      (fun h' => bad 1 3 (by decide) h' h)

#print axioms FivePath.exclude

/-- Label a double vertex or the attachment of the leaf by zero.
The alternatives are the three square cases in Lemma 7.1. -/
structure FiveSquare where
  c : Fin 4 → Prop
  two : ∃ i j, i ≠ j ∧ c i ∧ c j
  opposite : ∀ i, c i → ¬ c (i+2)
  localRules :
    (c 0 ∧ c 1 ∧ c 2 ∧ c 3) ∨
    ((c 0 ∨ c 1) ∧ (c 1 ∨ c 2) ∧ (c 2 ∨ c 3) ∧ (c 3 ∨ c 0)) ∨
    (∃ leaf : Prop, (c 1 ∨ c 2) ∧ ((c 0 ∧ c 3) ∨ leaf) ∧
      (leaf → ¬c 1 ∧ ¬c 2))

theorem FiveSquare.exclude (Q : FiveSquare) : False := by
  have h₀ : Q.c 0 → ¬Q.c 2 := Q.opposite 0
  have h₁ : Q.c 1 → ¬Q.c 3 := Q.opposite 1
  rcases Q.localRules with h|h|⟨leaf,h,h',hl⟩
  · exact h₀ h.1 h.2.2.1
  · obtain ⟨i,j,hij,hi,hj⟩ := Q.two
    have h₁' : (Q.c 0 ∧ Q.c 2) ∨ (Q.c 1 ∧ Q.c 3) := by tauto
    tauto
  · tauto

#print axioms FiveSquare.exclude

def pent (d : V → ℤ) (A B R v : V) : ℤ :=
  if v = A then -3 else if v = B ∨ v = R then -1 else if 0 < d v then 1 else 0

/-- The degree-four center A, degree-five center B and the unique rim
site R opposite B across the interior spoke. The records below only
constrain incidences near these three sites. -/
structure Pentagon (L : Walls M) where
  A : V
  B : V
  R : V
  a : L.defect A = -2
  b : L.defect B = -1
  r : L.defect R = 1
  interior : ∀ i, M.w i ≠ A
  fan : ∀ c, M.p c = A →
    M.src c = B ∨ M.src c = R ∨ M.dst c = B ∨ M.dst c = R
  across : ∀ i,
    let u := M.src (M.left i)
    let v := M.dst (M.left i)
    let j := M.p (M.left i)
    let k := M.p (M.right i)
    (j = A ∨ k = A) →
      (u = B ∨ u = R ∨ v = B ∨ v = R) ∧
      (j = A → k ≠ B ∧ k ≠ R) ∧ (k = A → j ≠ B ∧ j ≠ R)
  common : ∀ i,
    let j := M.p (M.left i)
    let k := M.p (M.right i)
    ((j = B ∧ k = R) ∨ (j = R ∧ k = B)) →
      M.src (M.left i) = A ∨ M.dst (M.left i) = A

namespace Pentagon

variable (Q : Pentagon L)

def a₃ (v : V) := pent L.defect Q.A Q.B Q.R v

omit [Fintype I] [Fintype W] in
theorem mass : (∑ v, Q.a₃ v * L.defect v) = posExcess L.defect + 5 := by
  have ha := Q.a
  have hb := Q.b
  have hr := Q.r
  have eq (v : V) : Q.a₃ v * L.defect v = max (L.defect v) 0 +
      (if v = Q.A then 6 else 0) + (if v = Q.B then 1 else 0) -
      (if v = Q.R then 2 else 0) := by
    unfold a₃ pent
    by_cases h : v = Q.A
    · subst v
      rw [ha]
      split_ifs <;> grind
    by_cases k : v = Q.B
    · subst v
      rw [hb]
      split_ifs <;> grind
    by_cases l : v = Q.R
    · subst v
      rw [hr]
      split_ifs <;> grind
    simp only [h,k,l,or_self,ite_false]
    split <;> omega
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp [posExcess]
  omega

#print axioms mass

omit [Fintype V] [Fintype I] [Fintype W] in
theorem bounds (v : V) :
    -3 ≤ Q.a₃ v ∧ Q.a₃ v ≤ 1 ∧ (v ≠ Q.A → -1 ≤ Q.a₃ v) ∧
    (v = Q.B ∨ v = Q.R → Q.a₃ v ≤ -1) ∧
    (v ≠ Q.A → v ≠ Q.B → v ≠ Q.R → 0 ≤ Q.a₃ v) := by
  unfold a₃ pent
  split_ifs <;> grind

#print axioms bounds

omit [Fintype V] [Fintype I] [Fintype W] in
theorem edge (i : I) :
    Q.a₃ (M.src (M.left i)) + Q.a₃ (M.dst (M.left i)) -
      Q.a₃ (M.p (M.left i)) - Q.a₃ (M.p (M.right i)) ≤ 3 := by
  let u := M.src (M.left i)
  let v := M.dst (M.left i)
  let j := M.p (M.left i)
  let k := M.p (M.right i)
  have hu := Q.bounds u
  have hv := Q.bounds v
  have hj := Q.bounds j
  have hk := Q.bounds k
  have hn : j ≠ k := M.opposite_ne i
  change Q.a₃ u + Q.a₃ v - Q.a₃ j - Q.a₃ k ≤ 3
  by_cases h : j = Q.A ∨ k = Q.A
  · obtain ⟨huv,h₁,h₂⟩ := Q.across i h
    have he : Q.a₃ u ≤ -1 ∨ Q.a₃ v ≤ -1 := by
      rcases huv with a|a|a|a
      · exact Or.inl (hu.2.2.2.1 (Or.inl a))
      · exact Or.inl (hu.2.2.2.1 (Or.inr a))
      · exact Or.inr (hv.2.2.2.1 (Or.inl a))
      · exact Or.inr (hv.2.2.2.1 (Or.inr a))
    rcases h with h|h
    · have := hk.2.2.2.2 (hn.symm.trans_eq h) (h₁ h).1 (h₁ h).2
      omega
    · have := hj.2.2.2.2 (hn.trans_eq h) (h₂ h).1 (h₂ h).2
      omega
  push Not at h
  have hl := hj.2.2.1 h.1
  have hm := hk.2.2.1 h.2
  by_cases he : (j = Q.B ∨ j = Q.R) ∧ (k = Q.B ∨ k = Q.R)
  · have hh : (j = Q.B ∧ k = Q.R) ∨ (j = Q.R ∧ k = Q.B) := by grind
    have hit : u = Q.A ∨ v = Q.A := Q.common i hh
    have ha : Q.a₃ Q.A = -3 := by simp [a₃,pent]
    rcases hit with e|e
    · have : Q.a₃ u = -3 := e.symm ▸ ha
      omega
    · have : Q.a₃ v = -3 := e.symm ▸ ha
      omega
  have : 0 ≤ Q.a₃ j ∨ 0 ≤ Q.a₃ k := by
    by_cases h' : j = Q.B ∨ j = Q.R
    · have hh : ¬(k = Q.B ∨ k = Q.R) := fun hk => he ⟨h',hk⟩
      exact Or.inr (hk.2.2.2.2 h.2 (not_or.mp hh).1 (not_or.mp hh).2)
    · exact Or.inl (hj.2.2.2.2 h.1 (not_or.mp h').1 (not_or.mp h').2)
  omega

#print axioms edge

include Q in
theorem exclude (H : L.Tight) (hp : posExcess L.defect = 5) : False := by
  have h := scaled_disk H Q.a₃ 3 (by decide) (by
    intro c
    have hu := Q.bounds (M.src c)
    have hv := Q.bounds (M.dst c)
    have hj := Q.bounds (M.p c)
    by_cases h : M.p c = Q.A
    · rcases Q.fan c h with e|e|e|e
      · have := hu.2.2.2.1 (Or.inl e); omega
      · have := hu.2.2.2.1 (Or.inr e); omega
      · have := hv.2.2.2.1 (Or.inl e); omega
      · have := hv.2.2.2.1 (Or.inr e); omega
    · have := hj.2.2.1 h; omega) Q.edge (by
    intro i _
    have hu := (Q.bounds (M.w i)).2.1
    have hv := (Q.bounds (M.w (M.s i))).2.2.1 (Q.interior _)
    have hw := (Q.bounds (M.w (M.s.symm i))).2.2.1 (Q.interior _)
    omega)
  rw [Q.mass,hp] at h
  omega

#print axioms exclude

end Pentagon

/-! ## Four units. Signed assignments after a single flip -/

/-- The high sites are independent. Each of their marked neighbors has
a marked neighbor in the link and neither adjacent site in the link is
negative. A zero next to the negative site has a marked site on the
other side. This is the local link pattern in the end-double and
path-plus-isolated cases. -/
structure Thirds (L : Walls M) where
  high : Finset V
  marks : Finset V
  neg : V
  disjoint : Disjoint high marks
  low : neg ∉ high
  unmarked : neg ∉ marks
  mass : ∑ v ∈ high, L.defect v = 3
  cancel : ∑ v ∈ marks, L.defect v = 0
  minus : L.defect neg = -1
  independent : ∀ u ∈ high, ∀ v ∈ high, ¬ M.Adj u v
  links : ∀ u ∈ high, ∀ v j k, M.Opposite u v j k →
    (v ∈ marks → j ≠ neg ∧ k ≠ neg ∧ (j ∈ marks ∨ k ∈ marks)) ∧
    (v ≠ neg → (j = neg → k ∈ marks) ∧ (k = neg → j ∈ marks))

namespace Thirds

variable (Q : Thirds L)

def a (v : V) : ℤ := (if v ∈ Q.high then 3 else 0) +
  (if v ∈ Q.marks then 1 else 0) - (if v = Q.neg then 1 else 0)

omit [Fintype I] [Fintype W] in
theorem score : ∑ v, Q.a v * L.defect v = 10 := by
  have eq (v : V) : Q.a v * L.defect v =
      3 * (if v ∈ Q.high then L.defect v else 0) +
      (if v ∈ Q.marks then L.defect v else 0) -
      (if v = Q.neg then L.defect v else 0) := by
    unfold a
    split_ifs <;> ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,← Finset.sum_filter]
  simp [Q.mass,Q.cancel,Q.minus]

#print axioms score

omit [Fintype V] [Fintype I] [Fintype W] in
theorem bounds (v : V) :
    -1 ≤ Q.a v ∧ Q.a v ≤ 3 ∧ (v ∉ Q.high → Q.a v ≤ 1) ∧
      (v ≠ Q.neg → 0 ≤ Q.a v) ∧ (v ∈ Q.marks → Q.a v = 1) ∧
      (v ∉ Q.high → v ∉ Q.marks → Q.a v ≤ 0) := by
  have h : v ∈ Q.high → v ∉ Q.marks := fun hv => Finset.disjoint_left.mp Q.disjoint hv
  have hn := Q.unmarked
  unfold a
  split_ifs <;> grind

#print axioms bounds

omit [Fintype V] [Fintype I] [Fintype W] in
theorem tip_sum (j k : V) (h : j ≠ k) : -1 ≤ Q.a j + Q.a k := by
  have hj := Q.bounds j
  have hk := Q.bounds k
  by_cases e : j = Q.neg
  · have := hk.2.2.2.1 (h.symm.trans_eq e); omega
  · have := hj.2.2.2.1 e; omega

#print axioms tip_sum

omit [Fintype V] [Fintype I] [Fintype W] in
theorem spoke (u v j k : V) (hu : u ∈ Q.high) (hadj : M.Adj u v)
    (h : M.Opposite u v j k) (hne : j ≠ k) :
    Q.a u + Q.a v - Q.a j - Q.a k ≤ 3 := by
  have hv : v ∉ Q.high := fun hv => Q.independent _ hu _ hv hadj
  obtain ⟨hmark,hzero⟩ := Q.links u hu v j k h
  have h₁ := Q.bounds u
  have h₂ := Q.bounds v
  have h₃ := Q.bounds j
  have h₄ := Q.bounds k
  have hvl := h₂.2.2.1 hv
  by_cases hn : v = Q.neg
  · have hneg : Q.a v = -1 := by simp [hn,a,Q.low,Q.unmarked]
    have := Q.tip_sum j k hne
    omega
  by_cases hm : v ∈ Q.marks
  · obtain ⟨e,f,g⟩ := hmark hm
    have := h₃.2.2.2.1 e
    have := h₄.2.2.2.1 f
    rcases g with hg|hg
    · have := h₃.2.2.2.2.1 hg; omega
    · have := h₄.2.2.2.2.1 hg; omega
  have hle := h₂.2.2.2.2.2 hv hm
  by_cases ej : j = Q.neg
  · have := h₄.2.2.2.2.1 ((hzero hn).1 ej); omega
  by_cases ek : k = Q.neg
  · have := h₃.2.2.2.2.1 ((hzero hn).2 ek); omega
  have := h₃.2.2.2.1 ej
  have := h₄.2.2.2.1 ek
  omega

#print axioms spoke

include Q in
theorem exclude (H : L.Tight) : False := by
  have h := scaled_disk H Q.a 3 (by decide) (by
    intro c
    have ha := Q.bounds (M.src c)
    have hb := Q.bounds (M.dst c)
    have hc := Q.bounds (M.p c)
    by_cases hx : M.src c ∈ Q.high
    · have hy : M.dst c ∉ Q.high := fun hy =>
        Q.independent _ hx _ hy ⟨c,Or.inl ⟨rfl,rfl⟩⟩
      have := hb.2.2.1 hy; omega
    · have := ha.2.2.1 hx; omega) (by
    intro i
    let u := M.src (M.left i)
    let v := M.dst (M.left i)
    let j := M.p (M.left i)
    let k := M.p (M.right i)
    have hn := M.opposite_ne i
    by_cases hu : u ∈ Q.high
    · exact Q.spoke u v j k hu ⟨_,.inl ⟨rfl,rfl⟩⟩ ⟨i,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩ hn
    by_cases hv : v ∈ Q.high
    · rw [add_comm]
      exact Q.spoke v u j k hv ⟨M.left i,.inr ⟨rfl,rfl⟩⟩ ⟨i,.inr ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩ hn
    linarith only [(Q.bounds u).2.2.1 hu,(Q.bounds v).2.2.1 hv,Q.tip_sum j k hn]) (by
    intro i _
    have hn := M.distinct.ne (L.next_ne_prev H i)
    have := Q.tip_sum _ _ hn
    have hi := Q.bounds (M.w i)
    have hj := Q.bounds (M.w (M.s i))
    have hk := Q.bounds (M.w (M.s.symm i))
    omega)
  rw [Q.score] at h
  omega

#print axioms exclude

end Thirds

/-- Cyclic patterns around the two adjacent positives in the reduced
one-step strip. -/
def rimC : Fin 7 → ℤ := ![-3,1,1,0,1,5,1]
def rimD : Fin 7 → ℤ := ![-3,0,2,1,1,3,1]

def spokePattern (r : Fin 7 → ℤ) (v j k : ℤ) : Prop :=
  ∃ i, v = r i ∧ ((j = r (i-1) ∧ k = r (i+1)) ∨ (j = r (i+1) ∧ k = r (i-1)))

theorem rim_checks : ∀ i : Fin 7,
    rimC i - rimC (i-1) - rimC (i+1) ≤ 3 ∧
    rimD i - rimD (i-1) - rimD (i+1) ≤ 1 := by decide

#print axioms rim_checks

theorem spokes {r : Fin 7 → ℤ} {v j k b : ℤ} (h : spokePattern r v j k)
    (hb : ∀ i, r i-r (i-1)-r (i+1) ≤ b) : v-j-k ≤ b := by
  obtain ⟨i,rfl,h|h⟩ := h
  · rw [h.1,h.2]; exact hb i
  · rw [h.1,h.2]; linarith only [hb i]

#print axioms spokes

/-- End-edge flip in a four-vertex path. The incidence requirements
record only the two links, the marked neighbors of A, and contacts
with the two negatives outside those links. -/
structure Sixths (L : Walls M) where
  A : V
  B : V
  C : V
  D : V
  K : V
  J : V
  X : V
  Y : V
  a : V → ℤ
  reduced : ∀ v, L.defect v - (if v = A then 1 else 0) - (if v = B then 1 else 0)
      + (if v = X then 1 else 0) + (if v = Y then 1 else 0) =
      (if v = C then 1 else 0) + (if v = D then 1 else 0) -
      (if v = K then 1 else 0) - (if v = J then 1 else 0)
  values : a A = 6 ∧ a B = 1 ∧ a C = 3 ∧ a D = 5 ∧ a K = -3 ∧ a J = -3 ∧
      a X = 1 ∧ a Y = 0
  small : ∀ v, v ≠ A → v ≠ C → v ≠ D → -3 ≤ a v ∧ a v ≤ 2
  linkC : ∀ v j k, M.Opposite C v j k → spokePattern rimC (a v) (a j) (a k)
  linkD : ∀ v j k, M.Opposite D v j k → spokePattern rimD (a v) (a j) (a k)
  linkA : ∀ v j k, M.Opposite A v j k →
    0 ≤ a j ∧ 0 ≤ a k ∧ (a v = 0 ∨ (a v = 1 ∧ (a j = 1 ∨ a k = 1)))
  elsewhere : ∀ i,
    let u := M.src (M.left i)
    let v := M.dst (M.left i)
    u ≠ A → u ≠ C → u ≠ D → v ≠ A → v ≠ C → v ≠ D →
      (a u ≤ 1 ∨ a v ≤ 1) ∧ (0 ≤ a (M.p (M.left i)) ∨ 0 ≤ a (M.p (M.right i)))
  nearNeg : ∀ c, a (M.p c) < 0 → a (M.src c) + a (M.dst c) ≤ 6
  nearWall : ∀ i, 0 < L.u i →
    (0 ≤ a (M.w (M.s i)) ∨ 0 ≤ a (M.w (M.s.symm i))) ∧
    (M.w i = A → 0 ≤ a (M.w (M.s i)) ∧ 0 ≤ a (M.w (M.s.symm i)))

namespace Sixths
variable (Q : Sixths L)

omit [Fintype I] [Fintype W] in
theorem total : ∑ v, Q.a v * L.defect v = 20 := by
  have he (v : V) :
      Q.a v * L.defect v =
      ((if v = Q.C then Q.a v else 0) + (if v = Q.D then Q.a v else 0) -
       (if v = Q.K then Q.a v else 0) - (if v = Q.J then Q.a v else 0)) +
       (if v = Q.A then Q.a v else 0) + (if v = Q.B then Q.a v else 0) -
       (if v = Q.X then Q.a v else 0) - (if v = Q.Y then Q.a v else 0) := by
    have hr := congrArg (fun t => Q.a v * t) (Q.reduced v)
    simp only [mul_add,mul_sub,mul_ite,mul_one,mul_zero] at hr
    linarith only [hr]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  obtain ⟨a,b,c,d,k,j,x,y⟩ := Q.values
  omega

#print axioms total

omit [Fintype V] [Fintype I] [Fintype W] in
theorem limits (v : V) : -3 ≤ Q.a v ∧ Q.a v ≤ 6 ∧ (v ≠ Q.A → Q.a v ≤ 5) := by
  obtain ⟨a,_,c,d,_⟩ := Q.values
  by_cases h : v = Q.A
  · subst v; simp [a]
  by_cases k : v = Q.C
  · rw [k,c]; omega
  by_cases l : v = Q.D
  · rw [l,d]; omega
  have := Q.small _ h k l
  omega

#print axioms limits

omit [Fintype V] [Fintype I] [Fintype W] in
theorem local_edge {u v j k : V} (h : M.Opposite u v j k)
    (hu : u = Q.A ∨ u = Q.C ∨ u = Q.D) :
    Q.a u + Q.a v - Q.a j - Q.a k ≤ 6 := by
  obtain ⟨a,_,c,d,_⟩ := Q.values
  rcases hu with rfl|rfl|rfl
  · have := Q.linkA _ _ _ h
    omega
  · have := spokes (Q.linkC _ _ _ h) (fun i => (rim_checks i).1)
    omega
  · have := spokes (Q.linkD _ _ _ h) (fun i => (rim_checks i).2)
    omega

#print axioms local_edge

include Q in
theorem exclude (H : L.Tight) : False := by
  have h := scaled_disk H Q.a 6 (by decide) (by
    intro c
    have h₁ := Q.limits (M.src c)
    have h₂ := Q.limits (M.dst c)
    have h₃ := Q.limits (M.p c)
    have h₄ := Q.nearNeg c
    omega) (by
    intro i
    let u := M.src (M.left i)
    let v := M.dst (M.left i)
    let j := M.p (M.left i)
    let k := M.p (M.right i)
    by_cases hu : u = Q.A ∨ u = Q.C ∨ u = Q.D
    · exact Q.local_edge (j:=j) (k:=k) (v:=v) ⟨i,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩ hu
    by_cases hv : v = Q.A ∨ v = Q.C ∨ v = Q.D
    · rw [add_comm]
      exact Q.local_edge (j:=j) (k:=k) (v:=u) ⟨i,.inr ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩ hv
    push Not at hu hv
    have ha := Q.small u hu.1 hu.2.1 hu.2.2
    have hb := Q.small v hv.1 hv.2.1 hv.2.2
    have hc := Q.limits j
    have hd := Q.limits k
    have he := Q.elsewhere i hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2
    change (Q.a u ≤ 1 ∨ Q.a v ≤ 1) ∧ (0 ≤ Q.a j ∨ 0 ≤ Q.a k) at he
    change Q.a u+Q.a v-Q.a j-Q.a k ≤ 6
    omega) (by
    intro i hi
    obtain ⟨ha,hb⟩ := Q.nearWall i hi
    have h₁ := Q.limits (M.w i)
    have h₂ := Q.limits (M.w (M.s i))
    have h₃ := Q.limits (M.w (M.s.symm i))
    by_cases he : M.w i = Q.A
    · have := hb he; omega
    · have := h₁.2.2 he; omega)
  rw [Q.total] at h
  omega

#print axioms exclude

end Sixths

end
end ErdosOlerCore.HighDefect
