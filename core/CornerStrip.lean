import Reduction

/-! Section 2.1. Translate the lower left inset corner to the origin and divide
all distances by two. An ordered wall lists exactly the sites at height < 1/2. -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

noncomputable section

/-- Coordinates in a unit-separated saturated triangle with all corners occupied. -/
structure Normalized (m : ℕ) (L : ℝ) where
  x : Fin m → ℝ
  y : Fin m → ℝ
  pos : 0 < L
  inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i)
  sep : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2
  sat : ∀ u v : ℝ, 0 ≤ v → v ≤ Real.sqrt 3 * u → v ≤ Real.sqrt 3 * (L-u) →
    ∃ i, (u - x i)^2 + (v - y i)^2 < 1
  left : ∃ i, x i = 0 ∧ y i = 0
  right : ∃ i, x i = L ∧ y i = 0
  top : ∃ i, x i = L/2 ∧ y i = Real.sqrt 3 * L/2

variable {m : ℕ} {L : ℝ}

/-- Change of units, including the covering property inherited from saturation. -/
theorem CornerOccupied.normalize {a : ℝ} (h : CornerOccupied m a)
    (hL : 0 < a/2 - Real.sqrt 3) : Nonempty (Normalized m (a/2 - Real.sqrt 3)) := by
  obtain ⟨c, hdisk, hsep, hsat, hl, hr, ht⟩ := h
  have ha : 0 < a := by linarith [Real.sqrt_nonneg 3]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨fun i => (c i 0 - Real.sqrt 3)/2, fun i => (c i 1 - 1)/2,
    hL, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨u,v,w⟩ := (closedBall_subset_eqTriangle_iff ha).mp (hdisk i)
    refine ⟨by linarith, by nlinarith only [v,hs], by nlinarith only [w,hs]⟩
  · intro i j hij
    nlinarith only [hsep i j hij, plane_dist_sq (c i) (c j)]
  · intro u v hu hv hw
    let p : Plane := !₂[2*u + Real.sqrt 3, 2*v + 1]
    have hp : Metric.closedBall p 1 ⊆ OMA.S_wp_erdos_oler_conjecture.eqTriangle a := by
      apply (closedBall_subset_eqTriangle_iff ha).mpr
      change 1 ≤ 2*v+1 ∧ 2*v+1+2 ≤ Real.sqrt 3 * (2*u+Real.sqrt 3) ∧
        2*v+1 + Real.sqrt 3 * (2*u+Real.sqrt 3) + 2 ≤ Real.sqrt 3 * a
      exact ⟨by linarith, by nlinarith only [hv,hs], by nlinarith only [hw,hs]⟩
    obtain ⟨i,hi⟩ := hsat p hp
    refine ⟨i,?_⟩
    have he := plane_dist_sq p (c i)
    change dist p (c i)^2 = (2*u+Real.sqrt 3 - c i 0)^2 + (2*v+1 - c i 1)^2 at he
    nlinarith only [hi, he, dist_nonneg (x := p) (y := c i)]
  · obtain ⟨i,hi⟩ := hl
    exact ⟨i, by rw [hi]; simp, by rw [hi]; simp⟩
  · obtain ⟨i,hi⟩ := hr
    refine ⟨i,?_, by rw [hi]; simp⟩
    rw [hi]
    change (a - Real.sqrt 3 - Real.sqrt 3)/2 = _
    ring
  · obtain ⟨i,hi⟩ := ht
    refine ⟨i,?_,?_⟩ <;> rw [hi]
    · change (a/2 - Real.sqrt 3)/2 = _
      rfl
    · change (a*Real.sqrt 3/2 - 2 - 1)/2 = _
      nlinarith only [hs]

#print axioms CornerOccupied.normalize

namespace Normalized

variable (P : Normalized m L)

/-- Horizontal reversal exchanges the base corners. -/
def reverse : Normalized m L where
  x i := L - P.x i
  y := P.y
  pos := P.pos
  inside i := by
    obtain ⟨a,b,c⟩ := P.inside i
    exact ⟨a,c,by simpa using b⟩
  sep i j hij := by nlinarith only [P.sep i j hij]
  sat u v hu hv hw := by
    obtain ⟨i,hi⟩ := P.sat (L-u) v hu hw (by simpa using hv)
    exact ⟨i, by nlinarith only [hi]⟩
  left := by
    obtain ⟨i,h,k⟩ := P.right
    exact ⟨i, sub_eq_zero.mpr h.symm,k⟩
  right := by
    obtain ⟨i,h,k⟩ := P.left
    exact ⟨i, by rw [h,sub_zero],k⟩
  top := by
    obtain ⟨i,h,k⟩ := P.top
    exact ⟨i, by linarith,k⟩

#print axioms reverse

/-- Reflection in the bisector through the origin. -/
theorem bisector_isometry (x y u v : ℝ) :
    ((x + Real.sqrt 3*y)/2 - (u + Real.sqrt 3*v)/2)^2 +
      ((Real.sqrt 3*x - y)/2 - (Real.sqrt 3*u - v)/2)^2 = (x-u)^2 + (y-v)^2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((x-u)^2 + (y-v)^2)/4 * hs

#print axioms bisector_isometry

theorem bisector_inside {x y : ℝ}
    (h : 0 ≤ y ∧ y ≤ Real.sqrt 3*x ∧ y ≤ Real.sqrt 3*(L-x)) :
    0 ≤ (Real.sqrt 3*x-y)/2 ∧
    (Real.sqrt 3*x-y)/2 ≤ Real.sqrt 3*((x+Real.sqrt 3*y)/2) ∧
    (Real.sqrt 3*x-y)/2 ≤ Real.sqrt 3*(L-(x+Real.sqrt 3*y)/2) := by
  obtain ⟨a,b,c⟩ := h
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy := congrArg (fun r : ℝ => r*y) hs
  exact ⟨by linarith, by nlinarith only [a,hy], by nlinarith only [c,hy]⟩

#print axioms bisector_inside

/-- The left wall is the base of this reflected packing. Use 'reverse' first
to put the right wall on the base. -/
def tilt : Normalized m L where
  x i := (P.x i + Real.sqrt 3*P.y i)/2
  y i := (Real.sqrt 3*P.x i - P.y i)/2
  pos := P.pos
  inside i := bisector_inside (P.inside i)
  sep i j hij := by rw [bisector_isometry]; exact P.sep i j hij
  sat u v hu hv hw := by
    obtain ⟨a,b,c⟩ := bisector_inside (L := L) (x := u) (y := v) ⟨hu,hv,hw⟩
    obtain ⟨i,hi⟩ := P.sat _ _ a b c
    refine ⟨i,?_⟩
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have he : ((u + Real.sqrt 3*v)/2 - P.x i)^2 + ((Real.sqrt 3*u-v)/2 - P.y i)^2 =
        (u-(P.x i+Real.sqrt 3*P.y i)/2)^2 + (v-(Real.sqrt 3*P.x i-P.y i)/2)^2 := by
      linear_combination (u^2+v^2-P.x i^2-P.y i^2)/4 * hs
    exact he ▸ hi
  left := by
    obtain ⟨i,h,k⟩ := P.left
    exact ⟨i,by simp [h,k],by simp [h,k]⟩
  right := by
    obtain ⟨i,h,k⟩ := P.top
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨i,?_,?_⟩ <;> rw [h,k]
    · linear_combination L/4 * hs
    · ring
  top := by
    obtain ⟨i,h,k⟩ := P.right
    exact ⟨i, by simp [h,k], by simp [h,k]⟩

#print axioms tilt


theorem x_bounds (i : Fin m) : 0 ≤ P.x i ∧ P.x i ≤ L := by
  have hr : 0 < Real.sqrt 3 := by positivity
  obtain ⟨a,b,c⟩ := P.inside i
  exact ⟨nonneg_of_mul_nonneg_right (a.trans b) hr,
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (a.trans c) hr)⟩

#print axioms x_bounds

/-- Being in both open strips forces the common corner. -/
theorem strip_intersection (i : Fin m) (h : P.y i < 1/2) (k : P.tilt.y i < 1/2) :
    P.x i = 0 ∧ P.y i = 0 := by
  obtain ⟨j,hx,hy⟩ := P.left
  by_cases he : i = j
  · exact he.symm ▸ And.intro hx hy
  have hd := P.sep i j he
  rw [hx,hy,sub_zero,sub_zero] at hd
  have ht := (P.tilt.inside i).1
  have hu := (P.inside i).1
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid : 3 * (P.x i^2 + P.y i^2) =
      4 * (P.y i^2 + P.y i * P.tilt.y i + P.tilt.y i^2) := by
    change _ = 4 * (P.y i^2 + P.y i * ((Real.sqrt 3*P.x i-P.y i)/2) +
      ((Real.sqrt 3*P.x i-P.y i)/2)^2)
    linear_combination -(P.x i)^2 * hs
  exfalso
  nlinarith only [hd,hid,hu,ht,h,k,mul_lt_mul'' h k hu ht]

#print axioms strip_intersection

/-- Every site of the base strip except its two endpoints is strictly
nearer to the base than to either other supporting line. -/
theorem nearest_side (i : Fin m) (h : P.y i < 1/2) (hl : P.x i ≠ 0) (hr : P.x i ≠ L) :
    1/2 ≤ P.tilt.y i ∧ 1/2 ≤ P.reverse.tilt.y i := by
  constructor
  · exact le_of_not_gt (fun k => hl (P.strip_intersection i h k).1)
  · apply le_of_not_gt
    intro k
    have hu : L - P.x i = 0 := (P.reverse.strip_intersection i h k).1
    exact hr (sub_eq_zero.mp hu).symm

#print axioms nearest_side

/-- The projected gap is strictly above √3/2, hence projection is injective. -/
theorem strip_gap (i j : Fin m) (hi : P.y i < 1/2) (hj : P.y j < 1/2) (hne : i ≠ j) :
    Real.sqrt 3 / 2 < |P.x i - P.x j| := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz : |P.y i - P.y j| < 1/2 :=
    abs_lt.mpr ⟨by linarith [(P.inside i).1], by linarith [(P.inside j).1]⟩
  have hsq := sq_lt_sq.mpr (hz.trans_le (le_abs_self _))
  by_contra! h
  nlinarith only [hs, hsq, P.sep i j hne, h, abs_nonneg (P.x i - P.x j),
    sq_abs (P.x i - P.x j)]

#print axioms strip_gap

def strip : Finset (Fin m) := Finset.univ.filter (fun i => P.y i < 1/2)

theorem mem_strip (i : Fin m) : i ∈ P.strip ↔ P.y i < 1/2 := by simp [strip]

#print axioms mem_strip

theorem strip_inj : Set.InjOn P.x ↑P.strip := by
  intro i hi j hj he
  by_contra h
  have hg := P.strip_gap i j ((P.mem_strip i).mp hi) ((P.mem_strip j).mp hj) h
  rw [he,sub_self,abs_zero] at hg
  linarith [Real.sqrt_nonneg 3]

#print axioms strip_inj

/-- A chain with n links, ordered by projection and exhaustive in the open strip. -/
structure Wall (P : Normalized m L) (n : ℕ) where
  site : Fin (n+1) → Fin m
  mono : StrictMono (P.x ∘ site)
  low : ∀ i, P.y (site i) < 1/2
  all : ∀ j, P.y j < 1/2 → ∃ i, site i = j

theorem exists_wall : ∃ n : ℕ, P.strip.card = n+1 ∧ Nonempty (P.Wall n) := by
  have hp : 0 < P.strip.card := by
    obtain ⟨i,_,hi⟩ := P.left
    exact Finset.card_pos.mpr ⟨i,(P.mem_strip i).mpr (by rw [hi]; norm_num)⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let s := P.strip.image P.x
  have hc : s.card = n+1 := (Finset.card_image_of_injOn P.strip_inj).trans hn
  let e := s.orderEmbOfFin hc
  have he (i : Fin (n+1)) : ∃ j ∈ P.strip, P.x j = e i :=
    Finset.mem_image.mp (s.orderEmbOfFin_mem hc i)
  choose f hf hg using he
  refine ⟨n,hn,⟨⟨f,?_,fun i => (P.mem_strip _).mp (hf i),?_⟩⟩⟩
  · intro i j hij
    change P.x (f i) < P.x (f j)
    rw [hg,hg]
    exact e.strictMono hij
  · intro j hj
    have hm := (P.mem_strip j).mpr hj
    have hx : P.x j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem P.x hm
    obtain ⟨i,hi⟩ := hx
    exact ⟨i, P.strip_inj (hf i) hm ((hg i).trans hi)⟩

#print axioms exists_wall


namespace Wall

variable {P : Normalized m L} {n : ℕ} (W : P.Wall n)

/-- Endpoints have zero height, so the projected lengths telescope exactly. -/
theorem first_site : P.x (W.site 0) = 0 ∧ P.y (W.site 0) = 0 := by
  obtain ⟨j,hx,hy⟩ := P.left
  obtain ⟨i,hi⟩ := W.all j (by rw [hy]; norm_num)
  have h : P.x (W.site 0) ≤ P.x (W.site i) := W.mono.monotone (Fin.zero_le _)
  rw [hi,hx] at h
  have he := le_antisymm h (P.x_bounds _).1
  obtain ⟨a,b,_⟩ := P.inside (W.site 0)
  rw [he,mul_zero] at b
  exact ⟨he, le_antisymm b a⟩

#print axioms first_site

theorem last_site : P.x (W.site (Fin.last n)) = L ∧ P.y (W.site (Fin.last n)) = 0 := by
  obtain ⟨j,hx,hy⟩ := P.right
  obtain ⟨i,hi⟩ := W.all j (by rw [hy]; norm_num)
  have h : P.x (W.site i) ≤ P.x (W.site (Fin.last n)) := W.mono.monotone (Fin.le_last _)
  rw [hi,hx] at h
  have he := le_antisymm (P.x_bounds _).2 h
  obtain ⟨a,_,b⟩ := P.inside (W.site (Fin.last n))
  rw [he,sub_self,mul_zero] at b
  exact ⟨he, le_antisymm b a⟩

#print axioms last_site

include W in
theorem links_pos : 0 < n := by
  by_contra! h
  obtain rfl : n = 0 := by omega
  have hz : L = 0 := W.last_site.1.symm.trans W.first_site.1
  exact P.pos.ne' hz

#print axioms links_pos

def gap (i : Fin n) : ℝ := P.x (W.site i.succ) - P.x (W.site i.castSucc)

def length (i : Fin n) : ℝ :=
  Real.sqrt (W.gap i ^ 2 + (P.y (W.site i.succ) - P.y (W.site i.castSucc))^2)

theorem gap_gt (i : Fin n) : Real.sqrt 3 / 2 < W.gap i := by
  have h : P.x (W.site i.castSucc) < P.x (W.site i.succ) := W.mono Fin.castSucc_lt_succ
  have hn : W.site i.succ ≠ W.site i.castSucc := fun e => h.ne' (congrArg P.x e)
  have hg := P.strip_gap _ _ (W.low i.succ) (W.low i.castSucc) hn
  rw [abs_of_pos (sub_pos.mpr h)] at hg
  exact hg

#print axioms gap_gt

theorem length_ge (i : Fin n) : 1 ≤ W.length i := by
  have h : P.x (W.site i.castSucc) < P.x (W.site i.succ) := W.mono Fin.castSucc_lt_succ
  have hn : W.site i.succ ≠ W.site i.castSucc := fun e => h.ne' (congrArg P.x e)
  exact Real.one_le_sqrt.mpr (P.sep _ _ hn)

#print axioms length_ge

theorem pythagoras (i : Fin n) :
    W.length i ^ 2 = W.gap i ^ 2 + (P.y (W.site i.succ) - P.y (W.site i.castSucc))^2 :=
  Real.sq_sqrt (by positivity)

#print axioms pythagoras

theorem gap_sum : ∑ i, W.gap i = L := by
  have h := (Fin.sum_univ_succ (fun i => P.x (W.site i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => P.x (W.site i)))
  rw [W.first_site.1,W.last_site.1] at h
  simp only [gap,Finset.sum_sub_distrib]
  linarith

#print axioms gap_sum

theorem height_sum :
    ∑ i : Fin n, (P.y (W.site i.succ) + P.y (W.site i.castSucc)) =
      2 * ∑ i, P.y (W.site i) := by
  have h := Fin.sum_univ_succ (fun i => P.y (W.site i))
  have k := Fin.sum_univ_castSucc (fun i => P.y (W.site i))
  rw [W.first_site.2] at h
  rw [W.last_site.2] at k
  rw [Finset.sum_add_distrib]
  linarith

#print axioms height_sum

/-- Any projected site strictly between consecutive projections has height
at least 1/2. Thus it lies strictly above that entire link. -/
theorem between (i : Fin n) (j : Fin m) (hl : P.x (W.site i.castSucc) < P.x j)
    (hr : P.x j < P.x (W.site i.succ)) : 1/2 ≤ P.y j := by
  by_contra! h
  obtain ⟨k,rfl⟩ := W.all j h
  have ha : i.castSucc < k := W.mono.lt_iff_lt.mp hl
  have hb : k < i.succ := W.mono.lt_iff_lt.mp hr
  change i.val < k.val at ha
  change k.val < i.val + 1 at hb
  omega

#print axioms between

theorem above_link (i : Fin n) (j : Fin m) (hl : P.x (W.site i.castSucc) < P.x j)
    (hr : P.x j < P.x (W.site i.succ)) :
    (P.x (W.site i.succ) - P.x j) * P.y (W.site i.castSucc) +
      (P.x j - P.x (W.site i.castSucc)) * P.y (W.site i.succ) < W.gap i * P.y j := by
  have h := W.between i j hl hr
  unfold gap
  nlinarith only [mul_lt_mul_of_pos_left ((W.low i.castSucc).trans_le h) (sub_pos.mpr hr),
    mul_lt_mul_of_pos_left ((W.low i.succ).trans_le h) (sub_pos.mpr hl)]

#print axioms above_link

/-- Contribution to the loss in Oler's functional on replacing the straight
side by this link. -/
def loss (i : Fin n) : ℝ :=
  W.gap i * (P.y (W.site i.succ) + P.y (W.site i.castSucc)) / Real.sqrt 3 -
    (W.length i - W.gap i)/2

/-- Quantitative loss and excess bounds, with the radical projection in
the reduction identified with the actual projection. -/
theorem loss_bounds (i : Fin n) :
    (Real.sqrt 3 - 1) * (P.y (W.site i.succ) + P.y (W.site i.castSucc))/2 ≤ W.loss i ∧
    W.length i - W.gap i ≤ (Real.sqrt 3 - 1) * W.loss i := by
  have hu := (P.inside (W.site i.succ)).1
  have hv := (P.inside (W.site i.castSucc)).1
  have h := link_projection_and_excess (W.length_ge i) hu (W.low i.succ).le
    hv (W.low i.castSucc).le
  dsimp only at h
  have hg : 0 ≤ W.gap i := by linarith [W.gap_gt i, Real.sqrt_nonneg 3]
  rw [W.pythagoras i, sq_abs, add_sub_cancel_right, Real.sqrt_sq hg] at h
  obtain ⟨_,_,ha,hb,hc⟩ := h
  refine ⟨hc,?_⟩
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr := Real.sqrt_nonneg 3
  have hr₁ : 0 ≤ Real.sqrt 3 - 1 := by nlinarith only [hr,hs]
  have hr₂ : 0 ≤ 2 - Real.sqrt 3 := by nlinarith only [hr,hs]
  have hz : |P.y (W.site i.succ) - P.y (W.site i.castSucc)| ≤
      P.y (W.site i.succ) + P.y (W.site i.castSucc) := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ha.trans (hb.trans ((mul_le_mul_of_nonneg_left hz hr₂).trans ?_))
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hr₁)
  apply le_of_eq
  linear_combination -(P.y (W.site i.succ) + P.y (W.site i.castSucc))/2 * hs

#print axioms loss_bounds

theorem loss_sum :
    (Real.sqrt 3 - 1) * ∑ i, P.y (W.site i) ≤ ∑ i, W.loss i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (W.loss_bounds i).1)
  rw [← Finset.sum_div, ← Finset.mul_sum, W.height_sum] at h
  linarith

#print axioms loss_sum

theorem length_sum_lt (h : ∑ i, W.loss i < 1) :
    ∑ i, W.length i < L + (Real.sqrt 3 - 1) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : 0 < Real.sqrt 3 - 1 := by nlinarith [Real.sqrt_nonneg 3]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (W.loss_bounds i).2)
  rw [Finset.sum_sub_distrib, W.gap_sum, ← Finset.mul_sum] at ht
  linarith only [ht, mul_lt_mul_of_pos_left h hr]

#print axioms length_sum_lt

/-- Upper bound in Lemma 2.4 with the reduction's indexing (k sites). -/
theorem count_le {k : ℕ} (h : ∑ i, W.loss i < 1) (hL : L < (k : ℝ) - 1) :
    n+1 ≤ k := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt 3 < 2 := by nlinarith
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => W.length_ge i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  have hn : (n : ℝ) < k := by linarith only [ht,hr,W.length_sum_lt h,hL]
  exact_mod_cast hn

#print axioms count_le

/-- Individual length bound for the lower-circle argument of Lemma 2.6. -/
theorem length_lt (h : ∑ i, W.loss i < 1) (hL : L < n) (i : Fin n) :
    W.length i < Real.sqrt 3 := by
  have ht := Finset.single_le_sum (f := fun j => W.length j - 1)
    (fun j _ => sub_nonneg.mpr (W.length_ge j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  linarith only [ht,hL,W.length_sum_lt h]

#print axioms length_lt

end Wall
end Normalized
end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
