import RhombusOler

/-! Section 2.2. Strict empty-circle witnesses for wall links and the
longest-edge argument for the Delaunay disk. Squared distances and signed
determinants give the radius comparison directly. The resulting face
inequalities include the cosine tests and Delaunay angle bounds from
Section 3. The final part proves forced-edge inclusion in any given
empty-circumcircle cover, and specializes to the triangle and reflected rhombus walls.
Existence of a cover and extraction of physical face incidences remain
separate geometric hypotheses. -/

namespace ErdosOlerCore

/-- Scale factor for the downward normal from a chord midpoint, with D
the squared length of the chord. -/
theorem lower_normal {D : ℝ} (hl : 1 ≤ D) (hu : D < 3) :
    ∃ r : ℝ, 0 < r ∧ 1 ≤ 3 * r ^ 2 ∧ r ^ 2 ≤ 3 ∧ r ^ 2 * D = 4 - D := by
  have hd : 0 < D := by linarith
  have hp : 0 < (4 - D) / D := div_pos (by linarith) hd
  refine ⟨Real.sqrt ((4 - D) / D), Real.sqrt_pos.mpr hp, ?_⟩
  rw [Real.sq_sqrt hp.le, div_mul_cancel₀ _ hd.ne']
  exact ⟨by linarith [(le_div_iff₀ hd).mpr (show 1 / 3 * D ≤ 4 - D by linarith)],
    (div_le_iff₀ hd).mpr (by linarith), rfl⟩

/-- Dot and cross products with a chord constrain points on its upper side.
T is four times the squared distance to the midpoint. -/
theorem chord_cap {D T r dot cross : ℝ} (hl : 1 ≤ D) (hu : D < 3)
    (hr : 0 < r) (hr' : 1 ≤ 3 * r ^ 2) (hc : 0 ≤ cross)
    (id : dot ^ 2 + cross ^ 2 = D * T)
    (ha : 4 ≤ T + D + 2 * dot) (hb : 4 ≤ T + D - 2 * dot) :
    D < T + 2 * r * cross := by
  by_contra! hf
  have hc' := mul_nonneg hr.le hc
  have hd : |dot| + r * cross < 1 := by
    rw [← lt_sub_iff_add_lt, abs_lt]
    constructor <;> linarith
  have hsq : (|dot| + r * cross) ^ 2 < 1 := by
    nlinarith only [hd, add_nonneg (abs_nonneg dot) hc']
  have he : cross ^ 2 ≤ 3 * (r * cross) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr' (sq_nonneg cross)]
  have hup : D * T < 3 := by
    nlinarith only [id, hsq, he, mul_nonneg (abs_nonneg dot) hc', sq_abs dot, sq_nonneg dot]
  have ht : 4 - D ≤ T := by linarith
  nlinarith only [hup, mul_le_mul_of_nonneg_left ht (show 0 ≤ D by linarith),
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]

/-- On the outer side of an endpoint the horizontal term is favorable,
and the vertical term is bounded by endpoint height times unit radius. -/
theorem chord_side {x y a u X Y : ℝ} (hy : 0 ≤ y) (hu : u < 1 / 2)
    (hx : 0 ≤ (x - a) * (a - X)) (hY : Y ≤ u)
    (circle : (a - X)^2 + (u - Y)^2 = 1)
    (sep : 1 ≤ (x - a)^2 + (y - u)^2) :
    1 < (x - X)^2 + (y - Y)^2 := by
  have h1 : u - Y ≤ 1 := by nlinarith [sq_nonneg (a - X)]
  have h2 : -1 / 2 < y - u := by linarith
  nlinarith only [hx, h1, circle, sep,
    mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr hY),
    mul_neg_of_neg_of_pos (show -1 / 2 < (0 : ℝ) by norm_num) (sub_pos.mpr h2)]

end ErdosOlerCore

#print axioms ErdosOlerCore.lower_normal
#print axioms ErdosOlerCore.chord_cap
#print axioms ErdosOlerCore.chord_side

namespace ErdosOlerCore

/-- For any unit-separated chord of length below √3 and endpoints in
the half-unit strip, construct the lower unit circle. Every unit-separated
point above the wall and above the link on its projection lies outside it. -/
theorem lower_empty_circle {a b u v : ℝ} (hab : a < b)
    (hu : u ∈ Set.Ico (0 : ℝ) (1 / 2)) (hv : v ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hl : 1 ≤ (b - a)^2 + (v - u)^2) (hh : (b - a)^2 + (v - u)^2 < 3) :
    ∃ X Y : ℝ, a < X ∧ X < b ∧ Y < u ∧ Y < v ∧
      (a - X)^2 + (u - Y)^2 = 1 ∧ (b - X)^2 + (v - Y)^2 = 1 ∧
      ∀ x y : ℝ, 0 ≤ y → 1 ≤ (x - a)^2 + (y - u)^2 → 1 ≤ (x - b)^2 + (y - v)^2 →
        (a < x → x < b → (b - x)*u + (x - a)*v < (b - a)*y) →
        1 < (x - X)^2 + (y - Y)^2 := by
  obtain ⟨r,hr,hrl,hrh,he⟩ := lower_normal hl hh
  let X := (a + b + r * (v - u)) / 2
  let Y := (u + v - r * (b - a)) / 2
  have hm : (v - u)^2 < 1 / 4 := by
    have h0 : -(1 / 2) < v - u := by linarith [hu.2, hv.1]
    have h1 : v - u < 1 / 2 := by linarith [hu.1, hv.2]
    nlinarith
  have hx : |r * (v - u)| < b - a := by
    apply lt_of_pow_lt_pow_left₀ 2 (sub_nonneg.mpr hab.le)
    rw [sq_abs, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hrh (sq_nonneg (v - u)), hm, hl]
  have hy : |v - u| < r * (b - a) := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hr.le (sub_nonneg.mpr hab.le))
    rw [sq_abs, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hrl (sq_nonneg (b - a)), hm, hl]
  have hX : a < X ∧ X < b := by
    unfold X
    constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hY : Y < u ∧ Y < v := by
    unfold Y
    constructor <;> linarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
  have ha : (a - X)^2 + (u - Y)^2 = 1 := by unfold X Y; linarith only [he]
  have hb : (b - X)^2 + (v - Y)^2 = 1 := by unfold X Y; linarith only [he]
  refine ⟨X, Y, hX.1, hX.2, hY.1, hY.2, ha, hb, ?_⟩
  intro x y hy0 hpa hpb above
  rcases le_or_gt x a with h|h
  · exact chord_side hy0 hu.2
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hX.1.le))
      hY.1.le ha hpa
  rcases le_or_gt b x with k|k
  · exact chord_side hy0 hv.2
      (mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hX.2.le)) hY.2.le hb hpb
  let dot := (b - a) * (2*x - a - b) + (v - u) * (2*y - u - v)
  let cross := (b - a) * (2*y - u - v) - (v - u) * (2*x - a - b)
  let T := (2*x - a - b)^2 + (2*y - u - v)^2
  have hcap := chord_cap (T := T) (dot := dot) (cross := cross) hl hh hr hrl
    (by unfold cross; linarith only [above h k])
    (by unfold dot cross T; ring)
    (by unfold dot T; linarith only [hpa])
    (by unfold dot T; linarith only [hpb])
  unfold T cross at hcap
  unfold X Y
  linarith only [hcap, he]

end ErdosOlerCore

#print axioms ErdosOlerCore.lower_empty_circle

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized.Wall

/-- The strict empty-circle certificate for every short link of a normalized wall. -/
theorem empty_circle {m n : ℕ} {L : ℝ} {P : Normalized m L} (W : P.Wall n)
    (i : Fin n) (short : W.length i < Real.sqrt 3) :
    ∃ X Y : ℝ, (P.x (W.site i.castSucc) - X)^2 + (P.y (W.site i.castSucc) - Y)^2 = 1 ∧
      (P.x (W.site i.succ) - X)^2 + (P.y (W.site i.succ) - Y)^2 = 1 ∧
      ∀ j, j ≠ W.site i.castSucc → j ≠ W.site i.succ →
        1 < (P.x j - X)^2 + (P.y j - Y)^2 := by
  have hd : 1 ≤ W.length i := W.length_ge i
  have hl : 1 ≤ W.length i ^ 2 := by nlinarith
  have hh : W.length i ^ 2 < 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [W.pythagoras] at hl hh
  obtain ⟨X,Y,_,_,_,_,ha,hb,he⟩ := ErdosOlerCore.lower_empty_circle
    (W.mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) ⟨(P.inside _).1, W.low i.castSucc⟩
    ⟨(P.inside _).1, W.low i.succ⟩ hl hh
  exact ⟨X,Y,ha,hb,fun j a b => he _ _ (P.inside j).1 (P.sep _ _ a)
    (P.sep _ _ b) (W.above_link i j)⟩

#print axioms empty_circle

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized.Wall

namespace ErdosOlerCore.Delaunay

abbrev Point := ℝ × ℝ

def ds (A B : Point) := (A.1 - B.1)^2 + (A.2 - B.2)^2

/-- Twice the determinant of the edge and the displacement to P. -/
def turn (A B P : Point) :=
  (B.1 - A.1) * (2*P.2 - A.2 - B.2) - (B.2 - A.2) * (2*P.1 - A.1 - B.1)

theorem ds_symm (A B : Point) : ds A B = ds B A := by unfold ds; ring

#print axioms ds_symm

theorem turn_swap (A B P : Point) : turn B A P = -turn A B P := by unfold turn; ring

#print axioms turn_swap

/-- Coordinates of P along and normal to the chord. -/
theorem chord_components (A B P : Point) :
    (ds A P - ds B P)^2 + turn A B P ^ 2 =
      ds A B * (2 * (ds A P + ds B P) - ds A B) := by
  unfold ds turn
  ring

#print axioms chord_components

/-- Signed distance of the centre from the line of the chord. -/
theorem center_height {A B O : Point} (he : ds A O = ds B O) :
    turn A B O ^ 2 = ds A B * (4 * ds A O - ds A B) := by
  have h := chord_components A B O
  rw [← he] at h
  linarith

#print axioms center_height

/-- Power of P relative to the circle through A and B with centre O,
multiplied by the squared chord length. -/
theorem chord_power (P : Point) {A B O : Point} (he : ds A O = ds B O) :
    2 * ds A B * (ds P O - ds A O) =
      ds A B * (ds A P + ds B P - ds A B) - turn A B P * turn A B O := by
  have hz : (ds A O - ds B O) * (ds A P - ds B P + ds A B) = 0 := by
    rw [he, sub_self, zero_mul]
  unfold ds turn at *
  linear_combination -hz

#print axioms chord_power

/-- A point in the left half-planes of all three oriented sides lies
in every convex container containing the vertices. -/
theorem inside_triangle {K : Set Point} (conv : Convex ℝ K) {A B C P : Point}
    (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K) (pos : 0 < turn A B C)
    (h1 : 0 ≤ turn B C P) (h2 : 0 ≤ turn C A P) (h3 : 0 ≤ turn A B P) :
    P ∈ K := by
  let w : Fin 3 → ℝ := ![turn B C P / turn A B C, turn C A P / turn A B C,
    turn A B P / turn A B C]
  let z : Fin 3 → Point := ![A, B, C]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg h1 pos.le
    · exact div_nonneg h2 pos.le
    · exact div_nonneg h3 pos.le
  have hz : ∀ i ∈ Finset.univ, z i ∈ K := by
    intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hs : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_three]
    field_simp
    unfold turn
    ring
  have hp : ∑ i, w i • z i = P := by
    ext <;> simp [w, z, Fin.sum_univ_three] <;> field_simp <;> unfold turn <;> ring
  rw [← hp]
  exact conv.sum_mem hw hs hz

#print axioms inside_triangle

end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay

/-- A face with a distinguished oriented side. All three choices occur
in the finite incidence set. The last point is the circumcenter. -/
structure Face where
  a : Point
  b : Point
  c : Point
  o : Point

def Face.rot (f : Face) : Face := ⟨f.b, f.c, f.a, f.o⟩

/-- Delaunay data on a finite collection of physical face incidences.
The transition hypothesis only requires a neighboring face across sides
of squared length at least three. Short boundary links suffice for this. -/
structure Disk (K S : Set Point) (F : Finset Face) : Prop where
  convex : Convex ℝ K
  inside : S ⊆ K
  saturated : ∀ p ∈ K, ∃ q ∈ S, ds q p < 1
  rotate : ∀ f ∈ F, f.rot ∈ F
  vertex : ∀ f ∈ F, f.a ∈ S
  oriented : ∀ f ∈ F, 0 < turn f.a f.b f.c
  unit : ∀ f ∈ F, 1 ≤ ds f.a f.b
  equidistant : ∀ f ∈ F, ds f.a f.o = ds f.b f.o
  empty : ∀ f ∈ F, ∀ p ∈ S, ds f.a f.o ≤ ds p f.o
  neighbor : ∀ f ∈ F, 3 ≤ ds f.a f.b → ∃ g ∈ F, g.a = f.b ∧ g.b = f.a

namespace Disk

variable {K S : Set Point} {F : Finset Face} (D : Disk K S F) {f : Face}

include D

/-- If a circumdisk has radius at least one then some side separates
the circumcenter strictly from the opposite vertex. -/
theorem exterior (hf : f ∈ F) (hr : 1 ≤ ds f.a f.o) :
    turn f.a f.b f.o < 0 ∨ turn f.b f.c f.o < 0 ∨ turn f.c f.a f.o < 0 := by
  by_contra! h
  have h1 := D.rotate f hf
  have h2 := D.rotate _ h1
  have hin := inside_triangle D.convex (D.inside (D.vertex f hf)) (D.inside (D.vertex _ h1))
    (D.inside (D.vertex _ h2)) (D.oriented f hf) h.2.1 h.2.2 h.1
  obtain ⟨q,hq,hlt⟩ := D.saturated f.o hin
  exact (hr.trans (D.empty f hf q hq)).not_gt hlt

#print axioms exterior

/-- The separating edge is strictly longer than either adjacent edge,
by the sign of the power identity. -/
theorem separating_side (hf : f ∈ F) (ho : turn f.a f.b f.o < 0) :
    ds f.a f.c + ds f.b f.c < ds f.a f.b := by
  have hp := chord_power f.c (D.equidistant f hf)
  have he : ds f.a f.o = ds f.c f.o :=
    (D.equidistant f hf).trans (D.equidistant _ (D.rotate _ hf))
  rw [← he, sub_self, mul_zero] at hp
  have hc := mul_neg_of_pos_of_neg (D.oriented f hf) ho
  have hx : 0 < ds f.a f.b := by linarith [D.unit f hf]
  exact sub_neg.mp (neg_of_mul_neg_right (by linarith only [hp,hc] :
    ds f.a f.b * (ds f.a f.c + ds f.b f.c - ds f.a f.b) < 0) hx.le)

#print axioms separating_side

/-- The separating side of a face of circumradius at least one has
length at least √3. The same cap inequality works for all such radii. -/
theorem long_side (hf : f ∈ F) (hr : 1 ≤ ds f.a f.o) (ho : turn f.a f.b f.o < 0) :
    3 ≤ ds f.a f.b := by
  by_contra! hu
  have hl := D.unit f hf
  have hx : 0 < ds f.a f.b := by linarith
  let r := -turn f.a f.b f.o / ds f.a f.b
  have hpos : 0 < r := div_pos (neg_pos.mpr ho) hx
  have he : r * ds f.a f.b = -turn f.a f.b f.o := div_mul_cancel₀ _ hx.ne'
  have hs : 1 ≤ 3 * r ^ 2 := by
    have hh := center_height (D.equidistant f hf)
    have hk := congrArg (fun z : ℝ => z^2) he
    apply le_of_mul_le_mul_right _ (pow_pos hx 2)
    linarith only [hh, hk, mul_nonneg hx.le (sub_nonneg.mpr hr),
      mul_nonneg hx.le (sub_nonneg.mpr hu.le)]
  have hac : 1 ≤ ds f.a f.c := by
    rw [ds_symm]
    exact D.unit f.rot.rot (D.rotate _ (D.rotate _ hf))
  have hbc : 1 ≤ ds f.b f.c := D.unit f.rot (D.rotate _ hf)
  have hc := chord_cap hl hu hpos hs (D.oriented f hf).le
    (chord_components f.a f.b f.c) (by linarith only [hac]) (by linarith only [hbc])
  have hp := chord_power f.c (D.equidistant f hf)
  have heq : ds f.a f.o = ds f.c f.o :=
    (D.equidistant f hf).trans (D.equidistant _ (D.rotate _ hf))
  rw [← heq, sub_self, mul_zero] at hp
  linarith only [mul_lt_mul_of_pos_left hc hx, hp,
    congrArg (fun z => z * turn f.a f.b f.c) he]

#print axioms long_side

/-- The signed heights of adjacent circumcenters are ordered by
emptiness of the first circumdisk. -/
theorem center_order (hf : f ∈ F) {g : Face} (hg : g ∈ F)
    (ha : g.a = f.b) (hb : g.b = f.a) :
    turn f.a f.b g.o ≤ turn f.a f.b f.o := by
  have hx : 0 < ds f.a f.b := by linarith [D.unit f hf]
  have hp := chord_power g.c (D.equidistant f hf)
  have hq := chord_power g.c (D.equidistant g hg)
  have heq : ds g.a g.o = ds g.c g.o :=
    (D.equidistant g hg).trans (D.equidistant _ (D.rotate _ hg))
  rw [← heq, sub_self, mul_zero, ha, hb, ds_symm f.b f.a,
    turn_swap f.a f.b g.c, turn_swap f.a f.b g.o] at hq
  have hn : turn f.a f.b g.c < 0 := by
    have h := D.oriented g hg
    rw [ha,hb,turn_swap] at h
    linarith
  have hs : ds f.a f.o ≤ ds g.c f.o :=
    D.empty f hf _ (D.vertex _ (D.rotate _ (D.rotate _ hg)))
  apply le_of_mul_le_mul_left _ (neg_pos.mpr hn)
  linarith only [hp,hq,mul_nonneg hx.le (sub_nonneg.mpr hs)]

#print axioms center_order

/-- Emptiness propagates the circumradius lower bound across an edge
whose center is on the far side, even for cocircular neighbors. -/
theorem across (hf : f ∈ F) (hr : 1 ≤ ds f.a f.o) (ho : turn f.a f.b f.o < 0) :
    ∃ g ∈ F, g.a = f.b ∧ g.b = f.a ∧ 1 ≤ ds g.a g.o ∧ 0 < turn g.a g.b g.o := by
  obtain ⟨g,hg,ha,hb⟩ := D.neighbor f hf (D.long_side hf hr ho)
  have hx : 0 < ds f.a f.b := by linarith [D.unit f hf]
  have hm := D.center_order hf hg ha hb
  refine ⟨g,hg,ha,hb,?_,?_⟩
  · have h1 := center_height (D.equidistant f hf)
    have h2 := center_height (D.equidistant g hg)
    rw [ha,hb,ds_symm f.b f.a,turn_swap,neg_sq] at h2
    rw [ha]
    apply hr.trans
    apply le_of_mul_le_mul_left _ hx
    nlinarith only [h1,h2,hm,ho]
  · rw [ha,hb,turn_swap]
    exact neg_pos.mpr (hm.trans_lt ho)

#print axioms across

end Disk
end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay.Disk

variable {K S : Set Point} {F : Finset Face} (D : Disk K S F) {f : Face}

include D

/-- The three orientations of a face give the same radius, and one
distinguished side separates any exterior center. -/
theorem bad_orientation (hf : f ∈ F) (hr : 1 ≤ ds f.a f.o) :
    ∃ g ∈ F, 1 ≤ ds g.a g.o ∧ turn g.a g.b g.o < 0 ∧
      (g = f ∨ g = f.rot ∨ g = f.rot.rot) := by
  have h1 := D.rotate f hf
  have h2 := D.rotate _ h1
  have hr1 := hr.trans_eq (D.equidistant f hf)
  have hr2 := hr1.trans_eq (D.equidistant _ h1)
  rcases D.exterior hf hr with h|h|h
  · exact ⟨f,hf,hr,h,.inl rfl⟩
  · exact ⟨f.rot,h1,hr1,h,.inr (.inl rfl)⟩
  · exact ⟨f.rot.rot,h2,hr2,h,.inr (.inr rfl)⟩

#print axioms bad_orientation

/-- Lemma 2.6, the longest-edge argument. No angle or radius comparisons
between neighboring faces are assumed. -/
theorem radius_lt_one (hf : f ∈ F) : ds f.a f.o < 1 := by
  classical
  by_contra! hr
  let bad := F.filter (fun g => 1 ≤ ds g.a g.o ∧ turn g.a g.b g.o < 0)
  obtain ⟨g,hg,hgr,hgo,_⟩ := D.bad_orientation hf hr
  have hn : bad.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨hg,hgr,hgo⟩⟩
  obtain ⟨p,hp,hmax⟩ := bad.exists_max_image (fun p => ds p.a p.b) hn
  obtain ⟨hp,hpr,hpo⟩ := Finset.mem_filter.mp hp
  obtain ⟨q,hq,ha,hb,hqr,hqo⟩ := D.across hp hpr hpo
  obtain ⟨t,ht,htr,hto,he⟩ := D.bad_orientation hq hqr
  have hle : ds t.a t.b ≤ ds q.a q.b := by
    rw [ha,hb,ds_symm p.b p.a]
    exact hmax t (Finset.mem_filter.mpr ⟨ht,htr,hto⟩)
  have hlt := D.separating_side ht hto
  rcases he with rfl|rfl|rfl
  · exact hqo.not_gt hto
  · change ds q.b q.a + ds q.c q.a < ds q.b q.c at hlt
    change ds q.b q.c ≤ ds q.a q.b at hle
    rw [ds_symm q.b q.a] at hlt
    have hu : 1 ≤ ds q.c q.a := D.unit q.rot.rot (D.rotate _ (D.rotate _ hq))
    linarith only [hu,hle,hlt]
  · change ds q.c q.b + ds q.a q.b < ds q.c q.a at hlt
    change ds q.c q.a ≤ ds q.a q.b at hle
    rw [ds_symm q.c q.b] at hlt
    have hu : 1 ≤ ds q.b q.c := D.unit q.rot (D.rotate _ hq)
    linarith only [hu,hle,hlt]

#print axioms radius_lt_one

end ErdosOlerCore.Delaunay.Disk

namespace ErdosOlerCore.Delaunay

/-- Heron's formula and the strict squared circumradius test on each face.
The variable t is four times the Euclidean area. -/
structure Triangle (x y z t : ℝ) : Prop where
  hx : 1 ≤ x
  hy : 1 ≤ y
  hz : 1 ≤ z
  ht : 0 < t
  area : t^2 = 4*y*z - (y+z-x)^2
  radius : x*y*z < t^2

theorem radius_identity {x y z t r h : ℝ} (hx : 0 < x)
    (ha : (y - z)^2 + t^2 = x * (2 * (y+z) - x))
    (hb : h^2 = x * (4*r - x)) (hc : 0 = x * (y+z-x) - t*h) :
    x*y*z = t^2*r := by
  have hk : x * (y+z-x) = t*h := by linarith
  apply mul_left_cancel₀ hx.ne'
  linarith only [congrArg (fun u : ℝ => u^2) hk, congrArg (fun u => x^2 * u) ha,
    congrArg (fun u => t^2 * u) hb]

#print axioms radius_identity

set_option maxHeartbeats 600000 in
theorem Disk.triangle {K S : Set Point} {F : Finset Face} (D : Disk K S F)
    {f : Face} (hf : f ∈ F) :
    Triangle (ds f.a f.b) (ds f.a f.c) (ds f.b f.c) (turn f.a f.b f.c) := by
  have hh := D.rotate _ hf
  have hx := D.unit f hf
  have hy : 1 ≤ ds f.a f.c := by
    rw [ds_symm f.a f.c]
    exact D.unit f.rot.rot (D.rotate _ hh)
  have ht := D.oriented f hf
  have ha := chord_components f.a f.b f.c
  refine ⟨hx, hy, D.unit f.rot hh, ht, by linarith only [ha], ?_⟩
  have hp := chord_power f.c (D.equidistant f hf)
  have heq : ds f.a f.o = ds f.c f.o :=
    (D.equidistant f hf).trans (D.equidistant _ hh)
  rw [← heq, sub_self, mul_zero] at hp
  have he := radius_identity (by linarith only [hx] : 0 < ds f.a f.b) ha
    (center_height (D.equidistant f hf)) hp
  exact he.trans_lt (mul_lt_of_lt_one_right (pow_pos ht 2) (D.radius_lt_one hf))

#print axioms Disk.triangle

namespace Triangle

variable {x y z t : ℝ} (h : Triangle x y z t)

include h

theorem sides_lt_four : x < 4 := by
  have hp : 0 < y * z := mul_pos (by linarith [h.hy]) (by linarith [h.hz])
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [h.area, h.radius, sq_nonneg (y+z-x)]

#print axioms sides_lt_four

/-- On [1,3]³ Heron's polynomial is bounded below using x² ≤ 4x−3
and xy ≥ x+y−1. Outside that cube use the strict circumradius test. -/
theorem normalized_area : 1 ≤ t / Real.sqrt 3 := by
  obtain ⟨hx,hy,hz,ht,ha,hr⟩ := h
  have h3 : 3 ≤ t^2 := by
    by_contra! hs
    have hxy := one_le_mul_of_one_le_of_one_le hx hy
    have hxz := one_le_mul_of_one_le_of_one_le hx hz
    have hyz := one_le_mul_of_one_le_of_one_le hy hz
    have xu : x < 3 := by
      linarith only [hr,hs,mul_le_mul_of_nonneg_left hyz (show 0 ≤ x by linarith)]
    have yu : y < 3 := by
      linarith only [hr,hs,mul_le_mul_of_nonneg_left hxz (show 0 ≤ y by linarith)]
    have zu : z < 3 := by
      linarith only [hr,hs,mul_le_mul_of_nonneg_left hxy (show 0 ≤ z by linarith)]
    nlinarith only [ha,hs,hx,hy,hz,xu,yu,zu]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

#print axioms normalized_area

end Triangle
end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay

/-- Angle opposite the side of squared length x, in radians. -/
noncomputable def rad (x y z : ℝ) :=
  Real.arccos ((y + z - x) / (2 * Real.sqrt (y * z)))

/-- Angle opposite the distinguished edge, in degrees as in Section 3. -/
noncomputable def Face.angle (f : Face) :=
  rad (ds f.a f.b) (ds f.a f.c) (ds f.b f.c) * 180 / Real.pi

namespace Triangle

variable {x y z t : ℝ} (h : Triangle x y z t)

include h

theorem cos_bounds :
    -(1 / 2) < (y+z-x) / (2 * Real.sqrt (y*z)) ∧
    (y+z-x) / (2 * Real.sqrt (y*z)) < Real.sqrt 3 / 2 := by
  obtain ⟨hx,hy,hz,_,ha,hr⟩ := h
  have hp : 1 ≤ y*z := one_le_mul_of_one_le_of_one_le hy hz
  have hs : 1 ≤ Real.sqrt (y*z) := Real.one_le_sqrt.mpr hp
  have hs' := Real.sq_sqrt (show 0 ≤ y*z by linarith)
  have hd : 0 < 2 * Real.sqrt (y*z) := by linarith
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · by_contra! hc
    have hx' : 3 ≤ x := by linarith
    have hh := mul_le_mul_of_nonneg_right hx' (show 0 ≤ y*z by linarith)
    have hn : y*z ≤ (y+z-x)^2 := by nlinarith only [hs,hs',hc]
    linarith only [ha,hr,hh,hn]
  · have hr3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hk : (Real.sqrt 3 * Real.sqrt (y*z))^2 = 3 * (y*z) := by
      rw [mul_pow, hr3, hs']
    have ht : y+z-x < Real.sqrt 3 * Real.sqrt (y*z) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity)
        (by linarith only [ha,hr,hk,mul_le_mul_of_nonneg_right hx (show 0 ≤ y*z by linarith)])
    linarith

#print axioms cos_bounds

theorem rad_bounds : Real.pi / 6 < rad x y z ∧ rad x y z < Real.pi - Real.pi / 3 := by
  have hp := Real.pi_pos
  have hc := h.cos_bounds
  have ha : Real.cos (rad x y z) = (y+z-x)/(2 * Real.sqrt (y*z)) := by
    exact Real.cos_arccos (by linarith [hc.1]) (by nlinarith [hc.2, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  have hi : rad x y z ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  constructor
  · apply (Real.strictAntiOn_cos.lt_iff_gt hi ⟨by linarith, by linarith⟩).mp
    rw [ha, Real.cos_pi_div_six]
    exact hc.2
  · apply (Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ hi).mp
    rw [ha, Real.cos_pi_sub, Real.cos_pi_div_three]
    exact hc.1

#print axioms rad_bounds

theorem trig :
    Real.cos (rad x y z) = (y+z-x)/(2 * Real.sqrt (y*z)) ∧
    Real.sin (rad x y z) = t/(2 * Real.sqrt (y*z)) := by
  have hc := h.cos_bounds
  have hp : 0 < y*z := by linarith [one_le_mul_of_one_le_of_one_le h.hy h.hz]
  have hs : 0 < Real.sqrt (y*z) := Real.sqrt_pos.mpr hp
  constructor
  · exact Real.cos_arccos (by linarith [hc.1]) (by nlinarith [hc.2, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  · unfold rad
    rw [Real.sin_arccos]
    have he : 1 - ((y+z-x)/(2 * Real.sqrt (y*z)))^2 = (t/(2 * Real.sqrt (y*z)))^2 := by
      field_simp
      nlinarith only [h.area, Real.sq_sqrt hp.le]
    rw [he, Real.sqrt_sq (div_nonneg h.ht.le (by positivity))]

#print axioms trig

end Triangle
end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay

theorem le_pi_of_sin_nonneg {a : ℝ} (hu : a < 2 * Real.pi) (hs : 0 ≤ Real.sin a) :
    a ≤ Real.pi := by
  by_contra! h
  have hn := Real.sin_neg_of_neg_of_neg_pi_lt
    (show Real.pi - a < 0 by linarith) (by linarith)
  rw [Real.sin_pi_sub] at hn
  exact hs.not_gt hn

#print axioms le_pi_of_sin_nonneg

theorem Triangle.cosine {x y z t : ℝ} (h : Triangle x y z t)
    (ho : 90 < rad x y z * 180 / Real.pi) :
    2 + 2 * Real.sin ((rad x y z * 180 / Real.pi - 90) * Real.pi / 180) ≤ x := by
  have hp := Real.pi_pos
  have he : (rad x y z * 180 / Real.pi - 90) * Real.pi / 180 =
      rad x y z - Real.pi / 2 := by field_simp; ring
  rw [he, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hl : Real.pi / 2 < rad x y z := by
    rw [lt_div_iff₀ hp] at ho
    linarith
  have hc : Real.cos (rad x y z) ≤ 0 := by
    have ht := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hl
    rw [Real.cos_pi_div_two] at ht
    exact ht.le
  have hs : 1 ≤ Real.sqrt (y*z) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h.hy h.hz)
  have hmul := (eq_div_iff (show 2 * Real.sqrt (y*z) ≠ 0 by linarith)).mp h.trig.1
  linarith only [hmul,h.hy,h.hz,mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hs)]

#print axioms Triangle.cosine

namespace Disk

variable {K S : Set Point} {F : Finset Face} (D : Disk K S F) {f : Face}

include D

/-- Strict bounds and the obtuse-angle cosine test used in edge pairing. -/
theorem face_angles (hf : f ∈ F) : 30 < f.angle ∧ f.angle < 120 ∧
    (90 < f.angle → 2 + 2 * Real.sin ((f.angle - 90) * Real.pi / 180) ≤ ds f.a f.b) := by
  have h := D.triangle hf
  have hp := Real.pi_pos
  unfold Face.angle
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith only [h.rad_bounds.1]),
    (div_lt_iff₀ hp).mpr (by linarith only [h.rad_bounds.2]), h.cosine⟩

#print axioms face_angles

/-- Scaled cotangent relation, free of divisions by signed heights. -/
theorem cotangent (hf : f ∈ F) :
    ds f.a f.b * Real.cos (rad (ds f.a f.b) (ds f.a f.c) (ds f.b f.c)) =
      turn f.a f.b f.o * Real.sin (rad (ds f.a f.b) (ds f.a f.c) (ds f.b f.c)) := by
  have hp := chord_power f.c (D.equidistant f hf)
  have heq : ds f.a f.o = ds f.c f.o :=
    (D.equidistant f hf).trans (D.equidistant _ (D.rotate _ hf))
  rw [← heq, sub_self, mul_zero] at hp
  have h := D.triangle hf
  rw [h.trig.1, h.trig.2, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  linarith only [hp]

#print axioms cotangent

/-- Delaunay opposite-angle inequality from circumdisk emptiness. -/
theorem opposite_angles (hf : f ∈ F) {g : Face} (hg : g ∈ F)
    (ha : g.a = f.b) (hb : g.b = f.a) : f.angle + g.angle ≤ 180 := by
  let α := rad (ds f.a f.b) (ds f.a f.c) (ds f.b f.c)
  let β := rad (ds g.a g.b) (ds g.a g.c) (ds g.b g.c)
  have hx : 0 < ds f.a f.b := by linarith [D.unit f hf]
  have hα : Real.pi / 6 < α ∧ α < Real.pi - Real.pi / 3 := (D.triangle hf).rad_bounds
  have hβ : Real.pi / 6 < β ∧ β < Real.pi - Real.pi / 3 := (D.triangle hg).rad_bounds
  have hp := Real.pi_pos
  have ha' : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hb' : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hh : 0 ≤ turn f.a f.b f.o + turn g.a g.b g.o := by
    rw [ha,hb,turn_swap f.a f.b g.o]
    linarith only [D.center_order hf hg ha hb]
  have hc : ds f.a f.b * Real.cos α = turn f.a f.b f.o * Real.sin α := D.cotangent hf
  have hd : ds f.a f.b * Real.cos β = turn g.a g.b g.o * Real.sin β := by
    rw [show ds f.a f.b = ds g.a g.b by rw [ha,hb,ds_symm f.a f.b]]
    exact D.cotangent hg
  have hs : 0 ≤ Real.sin (α + β) := by
    rw [Real.sin_add]
    apply nonneg_of_mul_nonneg_right _ hx
    linarith only [congrArg (fun u => u * Real.sin α) hd,
      congrArg (fun u => u * Real.sin β) hc, mul_nonneg hh (mul_pos ha' hb').le]
  have ht := le_pi_of_sin_nonneg (by linarith : α + β < 2 * Real.pi) hs
  change α * 180 / Real.pi + β * 180 / Real.pi ≤ 180
  rw [← add_div, div_le_iff₀ hp]
  linarith only [ht]

#print axioms opposite_angles

end Disk
end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay

/-- Sum of the three angles computed from the squared lengths. -/
theorem Triangle.rad_sum {x y z t : ℝ} (h : Triangle x y z t) :
    rad x y z + rad y x z + rad z x y = Real.pi := by
  have hp := Real.pi_pos
  have hx : 0 < x := by linarith [h.hx]
  have hy : 0 < y := by linarith [h.hy]
  have hz : 0 < z := by linarith [h.hz]
  have k : Triangle y x z t :=
    ⟨h.hy,h.hx,h.hz,h.ht,by linarith only [h.area],by linarith only [h.radius]⟩
  have l : Triangle z x y t :=
    ⟨h.hz,h.hx,h.hy,h.ht,by linarith only [h.area],by linarith only [h.radius]⟩
  have ha := h.rad_bounds
  have hb := k.rad_bounds
  have hc := l.rad_bounds
  have hs : 0 ≤ Real.sin (rad x y z + rad y x z) := by
    rw [Real.sin_add, h.trig.1, h.trig.2, k.trig.1, k.trig.2,
      div_mul_div_comm, div_mul_div_comm, ← add_div]
    exact div_nonneg (by linarith only [mul_pos h.ht hz]) (by positivity)
  have hu := le_pi_of_sin_nonneg (by linarith : rad x y z + rad y x z < 2 * Real.pi) hs
  have he : Real.sqrt (y*z) * Real.sqrt (x*z) = z * Real.sqrt (x*y) := by
    rw [Real.sqrt_mul hy.le, Real.sqrt_mul hx.le, Real.sqrt_mul hx.le,
      mul_mul_mul_comm, Real.mul_self_sqrt hz.le]
    ring
  have hcos : Real.cos (rad x y z + rad y x z) = Real.cos (Real.pi - rad z x y) := by
    rw [Real.cos_add, Real.cos_pi_sub, h.trig.1, h.trig.2, k.trig.1, k.trig.2, l.trig.1,
      div_mul_div_comm, div_mul_div_comm, ← sub_div, mul_mul_mul_comm (2 : ℝ) _ 2 _, he]
    field_simp
    linarith only [h.area]
  have heq := Real.strictAntiOn_cos.injOn
    ⟨by linarith, hu⟩ ⟨by linarith, by linarith⟩ hcos
  linarith only [heq]

#print axioms Triangle.rad_sum

theorem Disk.angle_sum {K S : Set Point} {F : Finset Face} (D : Disk K S F)
    {f : Face} (hf : f ∈ F) : f.angle + f.rot.angle + f.rot.rot.angle = 180 := by
  have hp := Real.pi_pos
  have h := (D.triangle hf).rad_sum
  simp only [Face.angle, Face.rot]
  rw [ds_symm f.b f.a, ds_symm f.c f.a, ds_symm f.c f.b]
  have hs (x y z : ℝ) : rad x y z = rad x z y := by
    unfold rad
    rw [add_comm y z, mul_comm y z]
  rw [hs (ds f.a f.c) (ds f.b f.c) (ds f.a f.b)]
  rw [← add_div, ← add_div, div_eq_iff hp.ne']
  linarith only [h]

#print axioms Disk.angle_sum

end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay

/-- Affine difference of the powers of P in two circles. -/
def gap (O U : Point) (r s : ℝ) (P : Point) := (ds P O - r) - (ds P U - s)

theorem gap_affine (O U : Point) (r s : ℝ) (X Y : Point) {a b : ℝ} (hab : a + b = 1) :
    gap O U r s (a • X + b • Y) = a * gap O U r s X + b * gap O U r s Y := by
  obtain rfl : a = 1 - b := by linarith
  simp [gap, ds]
  ring

#print axioms gap_affine

/-- An open half-plane together with a single point on its boundary
or in the opposite half-plane would not in general be convex. Here the
exception is allowed only when its power difference is nonnegative. -/
theorem gap_convex (O U B : Point) (r s : ℝ) :
    Convex ℝ {P : Point | 0 ≤ gap O U r s P ∧ (0 < gap O U r s P ∨ P = B)} := by
  intro X hX Y hY a b ha hb hab
  obtain ⟨hx,ex⟩ := hX
  obtain ⟨hy,ey⟩ := hY
  change 0 ≤ gap O U r s (a • X + b • Y) ∧ (0 < gap O U r s (a • X + b • Y) ∨ _)
  rw [gap_affine _ _ _ _ _ _ hab]
  refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy), ?_⟩
  rcases ha.eq_or_lt with rfl|h1
  · simp only [zero_add] at hab
    simpa [hab] using ey
  rcases hb.eq_or_lt with rfl|h2
  · simp only [add_zero] at hab
    simpa [hab] using ex
  rcases ex with h|rfl
  · exact .inl (add_pos_of_pos_of_nonneg (mul_pos h1 h) (mul_nonneg hb hy))
  rcases ey with h|rfl
  · exact .inl (add_pos_of_nonneg_of_pos (mul_nonneg ha hx) (mul_pos h2 h))
  exact .inr (by rw [← add_smul,hab,one_smul])

#print axioms gap_convex

/-- A face whose convex hull contains the midpoint of a strict empty chord
must contain the first endpoint as a vertex. -/
theorem forced_vertex {A B O U : Point} {r s : ℝ} {V : Set Point}
    (hne : A ≠ B) (ha : ds A O = r) (hb : ds B O = r)
    (hempty : ∀ P ∈ V, P ≠ A → P ≠ B → r < ds P O)
    (ha' : s ≤ ds A U) (hb' : s ≤ ds B U) (hv : ∀ P ∈ V, ds P U = s)
    (hm : (1/2 : ℝ) • A + (1/2 : ℝ) • B ∈ convexHull ℝ V) : A ∈ V := by
  by_contra h
  have hsub : V ⊆ {P : Point | 0 ≤ gap O U r s P ∧ (0 < gap O U r s P ∨ P = B)} := by
    intro P hP
    have he := hv P hP
    by_cases hpb : P = B
    · subst P
      exact ⟨by unfold gap; linarith, .inr rfl⟩
    have hp := hempty P hP (by rintro rfl; contradiction) hpb
    have hg : 0 < gap O U r s P := by unfold gap; linarith
    exact ⟨hg.le,.inl hg⟩
  obtain ⟨_,ht⟩ := convexHull_min hsub (gap_convex O U B r s) hm
  rcases ht with ht|ht
  · rw [gap_affine _ _ _ _ _ _ (by norm_num : (1/2:ℝ)+1/2 = 1)] at ht
    unfold gap at ht
    linarith
  · apply hne
    ext
    · have h₁ := congrArg Prod.fst ht
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h₁
      linarith
    · have h₂ := congrArg Prod.snd ht
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h₂
      linarith

#print axioms forced_vertex

theorem forced_edge {A B O U : Point} {r s : ℝ} {V : Set Point}
    (hne : A ≠ B) (ha : ds A O = r) (hb : ds B O = r)
    (hempty : ∀ P ∈ V, P ≠ A → P ≠ B → r < ds P O)
    (ha' : s ≤ ds A U) (hb' : s ≤ ds B U) (hv : ∀ P ∈ V, ds P U = s)
    (hm : (1/2 : ℝ) • A + (1/2 : ℝ) • B ∈ convexHull ℝ V) :
    A ∈ V ∧ B ∈ V :=
  ⟨forced_vertex hne ha hb hempty ha' hb' hv hm,
   forced_vertex hne.symm hb ha (fun P hP e f => hempty P hP f e)
    hb' ha' hv (by rw [add_comm]; exact hm)⟩

#print axioms forced_edge

end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay

def Face.vertices (f : Face) : Set Point := {f.a,f.b,f.c}

/-- A covering by empty-circumcircle triangles. Neither uniqueness of the
triangulation nor a general-position assumption is needed. -/
structure EmptyCover (S : Set Point) (F : Finset Face) : Prop where
  cover : ∀ p ∈ convexHull ℝ S, ∃ f ∈ F, p ∈ convexHull ℝ f.vertices
  sites : ∀ f ∈ F, f.vertices ⊆ S
  circle : ∀ f ∈ F, ∀ p ∈ f.vertices, ds p f.o = ds f.a f.o
  empty : ∀ f ∈ F, ∀ p ∈ S, ds f.a f.o ≤ ds p f.o

theorem EmptyCover.forces {S : Set Point} {F : Finset Face} (T : EmptyCover S F)
    {A B O : Point} {r : ℝ} (ha : A ∈ S) (hb : B ∈ S) (hne : A ≠ B)
    (ha' : ds A O = r) (hb' : ds B O = r)
    (he : ∀ p ∈ S, p ≠ A → p ≠ B → r < ds p O) :
    ∃ f ∈ F, A ∈ f.vertices ∧ B ∈ f.vertices := by
  have hm : (1/2 : ℝ) • A + (1/2 : ℝ) • B ∈ convexHull ℝ S :=
    convex_convexHull ℝ S (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f,hf,hp⟩ := T.cover _ hm
  exact ⟨f,hf,forced_edge hne ha' hb' (fun p hh => he p (T.sites f hf hh))
    (T.empty f hf _ ha) (T.empty f hf _ hb) (T.circle f hf) hp⟩

#print axioms EmptyCover.forces

end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay

/-- Passing from the covering of the entire convex hull to a physical
subcollection with short unpaired sides. -/
theorem EmptyCover.subdisk {I : Type*} {p : I → Point} {F G : Finset Face}
    (T : EmptyCover (Set.range p) G) {K : Set Point} (conv : Convex ℝ K)
    (inside : ∀ i, p i ∈ K) (sat : ∀ x ∈ K, ∃ i, ds x (p i) < 1)
    (sep : ∀ i j, i ≠ j → 1 ≤ ds (p i) (p j)) (physical : F ⊆ G)
    (rotate : ∀ f ∈ F, f.rot ∈ F)
    (oriented : ∀ f ∈ F, 0 < turn f.a f.b f.c)
    (boundary : ∀ f ∈ F, ds f.a f.b < 3 ∨ ∃ g ∈ F, g.a = f.b ∧ g.b = f.a) :
    Disk K (Set.range p) F := by
  refine ⟨conv, Set.range_subset_iff.mpr inside, ?_, rotate, ?_, oriented, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := sat x hx
    exact ⟨p i, Set.mem_range_self _, by rw [ds_symm]; exact hi⟩
  · exact fun f hf => T.sites f (physical hf) (by simp [Face.vertices])
  · intro f hf
    obtain ⟨i,hi⟩ := T.sites f (physical hf) (show f.a ∈ f.vertices by simp [Face.vertices])
    obtain ⟨j,hj⟩ := T.sites f (physical hf) (show f.b ∈ f.vertices by simp [Face.vertices])
    have hn : i ≠ j := by
      rintro rfl
      have h := oriented f hf
      rw [← hi, ← hj] at h
      simp [turn] at h
    rw [← hi,← hj]
    exact sep i j hn
  · exact fun f hf => (T.circle f (physical hf) f.b (by simp [Face.vertices])).symm
  · exact fun f hf => T.empty f (physical hf)
  · exact fun f hf h => (boundary f hf).resolve_left (not_lt.mpr h)

#print axioms EmptyCover.subdisk

end ErdosOlerCore.Delaunay

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore.Delaunay

variable {m n : ℕ} {L : ℝ}

def coord (P : Normalized m L) (i : Fin m) : Point := (P.x i, P.y i)

/-- The wall edges are present in every empty-circumcircle cover. -/
theorem Wall.forced_links {P : Normalized m L} (W : P.Wall n)
    (loss_lt : ∑ i, W.loss i < 1) (width : L < n)
    {F : Finset Face} (T : EmptyCover (Set.range P.coord) F) (i : Fin n) :
    ∃ f ∈ F, P.coord (W.site i.castSucc) ∈ f.vertices ∧
      P.coord (W.site i.succ) ∈ f.vertices := by
  obtain ⟨X,Y,ha,hb,he⟩ := W.empty_circle i (W.length_lt loss_lt width i)
  have h : P.x (W.site i.castSucc) < P.x (W.site i.succ) := W.mono Fin.castSucc_lt_succ
  refine T.forces (O := (X,Y)) (r := 1) (Set.mem_range_self _) (Set.mem_range_self _)
    (fun e => h.ne (congrArg Prod.fst e)) ha hb ?_
  rintro _ ⟨j,rfl⟩ e1 e2
  exact he j (fun e => e1 (congrArg P.coord e)) (fun e => e2 (congrArg P.coord e))

#print axioms Wall.forced_links

def region (L : ℝ) : Set Point :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ Real.sqrt 3 * p.1 ∧ p.2 ≤ Real.sqrt 3 * (L-p.1)}

theorem region_convex (L : ℝ) : Convex ℝ (region L) := by
  rintro p ⟨ha,hb,hc⟩ q ⟨hd,he,hf⟩ a b h1 h2 h3
  simp only [region, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg h1 ha) (mul_nonneg h2 hd), ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hb h1, mul_le_mul_of_nonneg_left he h2]
  · linarith only [mul_le_mul_of_nonneg_left hc h1, mul_le_mul_of_nonneg_left hf h2,
      congrArg (fun t => Real.sqrt 3 * L * t) h3]

#print axioms region_convex

/-- For a normalized packing, only the incidence and boundary data for
the physical faces need to be supplied in addition to the cover. -/
theorem physical_disk (P : Normalized m L) {F G : Finset Face}
    (T : EmptyCover (Set.range P.coord) G) (physical : F ⊆ G)
    (rotate : ∀ f ∈ F, f.rot ∈ F)
    (oriented : ∀ f ∈ F, 0 < turn f.a f.b f.c)
    (boundary : ∀ f ∈ F, ds f.a f.b < 3 ∨ ∃ g ∈ F, g.a = f.b ∧ g.b = f.a) :
    Disk (region L) (Set.range P.coord) F := by
  exact T.subdisk (region_convex L) P.inside (fun p h => P.sat p.1 p.2 h.1 h.2.1 h.2.2)
    P.sep physical rotate oriented boundary

#print axioms physical_disk

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore.Delaunay

variable {m n : ℕ} {L : ℝ} {P Q : Normalized m L}

/-- In each frame the corresponding wall is the base. -/
def WallFrame (P Q : Normalized m L) := Q = P ∨ Q = P.tilt ∨ Q = P.reverse.tilt

theorem WallFrame.distances (h : WallFrame P Q) (i j : Fin m) :
    ds (P.coord i) (P.coord j) = ds (Q.coord i) (Q.coord j) := by
  rcases h with rfl|rfl|rfl
  · rfl
  · exact (bisector_isometry _ _ _ _).symm
  · change _ = ((P.reverse.tilt.x i - P.reverse.tilt.x j)^2 +
      (P.reverse.tilt.y i - P.reverse.tilt.y j)^2)
    simp only [tilt, bisector_isometry, ds, coord, reverse]
    ring

#print axioms WallFrame.distances

theorem tilted_center (P : Normalized m L) (X : Point) :
    ∃ Y : Point, ∀ i, ds (P.coord i) Y = ds (P.tilt.coord i) X := by
  refine ⟨((X.1 + Real.sqrt 3 * X.2)/2, (Real.sqrt 3 * X.1 - X.2)/2), fun i => ?_⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [ds, coord, tilt]
  linear_combination (X.1^2 + X.2^2 - P.x i^2 - P.y i^2)/4 * hs

#print axioms tilted_center

theorem WallFrame.center (h : WallFrame P Q) (X : Point) :
    ∃ Y : Point, ∀ i, ds (P.coord i) Y = ds (Q.coord i) X := by
  rcases h with rfl|rfl|rfl
  · exact ⟨X, fun _ => rfl⟩
  · exact tilted_center _ X
  · obtain ⟨Y,hy⟩ := tilted_center P.reverse X
    refine ⟨(L - Y.1, Y.2), fun i => ?_⟩
    rw [← hy i]
    simp only [ds, coord, reverse]
    ring

#print axioms WallFrame.center

/-- Every listed link on any of the three sides is short and occurs in
every empty-circumcircle cover in the original coordinates. -/
theorem WallFrame.links (h : WallFrame P Q) (W : Q.Wall n)
    (loss_lt : ∑ i, W.loss i < 1) (width : L < n)
    {F : Finset Face} (T : EmptyCover (Set.range P.coord) F) (i : Fin n) :
    ds (P.coord (W.site i.castSucc)) (P.coord (W.site i.succ)) < 3 ∧
    ∃ f ∈ F, P.coord (W.site i.castSucc) ∈ f.vertices ∧
      P.coord (W.site i.succ) ∈ f.vertices := by
  have hs := W.length_lt loss_lt width i
  have hd : ds (P.coord (W.site i.castSucc)) (P.coord (W.site i.succ)) = W.length i ^ 2 := by
    rw [h.distances, ds_symm, W.pythagoras]
    rfl
  refine ⟨by nlinarith [W.length_ge i, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)], ?_⟩
  obtain ⟨X,Y,ha,hb,he⟩ := W.empty_circle i hs
  obtain ⟨U,hu⟩ := h.center (X,Y)
  have hn : P.coord (W.site i.castSucc) ≠ P.coord (W.site i.succ) := by
    intro e
    rw [e] at hd
    have hh (z : Point) : ds z z = 0 := by simp [ds]
    rw [hh] at hd
    nlinarith [W.length_ge i]
  refine T.forces (O := U) (r := 1) (Set.mem_range_self _) (Set.mem_range_self _)
    hn ((hu _).trans ha) ((hu _).trans hb) ?_
  rintro _ ⟨j,rfl⟩ e1 e2
  rw [hu]
  exact he j (fun e => e1 (congrArg P.coord e)) (fun e => e2 (congrArg P.coord e))

#print axioms WallFrame.links

/-- Incidence form of the physical-boundary condition. The direction of
an ordered list is irrelevant when recognizing boundary edges. -/
def Listed (P : Normalized m L) (f : Face) : Prop :=
  ∃ (Q : Normalized m L) (_ : WallFrame P Q) (n : ℕ) (W : Q.Wall n),
    (∑ i, W.loss i) < 1 ∧ L < n ∧ ∃ i : Fin n,
      (f.a = P.coord (W.site i.castSucc) ∧ f.b = P.coord (W.site i.succ)) ∨
      (f.b = P.coord (W.site i.castSucc) ∧ f.a = P.coord (W.site i.succ))

theorem disk_of_listed (P : Normalized m L) {F G : Finset Face}
    (T : EmptyCover (Set.range P.coord) G) (physical : F ⊆ G)
    (rotate : ∀ f ∈ F, f.rot ∈ F)
    (oriented : ∀ f ∈ F, 0 < turn f.a f.b f.c)
    (boundary : ∀ f ∈ F, Listed P f ∨ ∃ g ∈ F, g.a = f.b ∧ g.b = f.a) :
    Disk (region L) (Set.range P.coord) F := by
  apply physical_disk P T physical rotate oriented
  intro f hf
  refine (boundary f hf).imp_left ?_
  rintro ⟨Q,h,n,W,hl,hw,i,he⟩
  have hd := (h.links W hl hw T i).1
  rcases he with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · rw [ha,hb]
    exact hd
  · rw [ds_symm,ha,hb]
    exact hd

#print axioms disk_of_listed

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore.Delaunay

noncomputable section

variable {m n k : ℕ} {L : ℝ}

def copyCoord (P : Normalized m L) (j : P.Copies) : Point := (P.X j,P.Y j)

/-- The four outside walls are indexed by two reflections followed by
the bisector reflection. -/
def reflectAxes (L : ℝ) (right below : Bool) (p : Point) : Point :=
  (if right then L - p.1 else p.1, if below then -p.2 else p.2)

def bisect (p : Point) : Point :=
  ((p.1 + Real.sqrt 3 * p.2)/2,(Real.sqrt 3 * p.1 - p.2)/2)

def copyFrame (L : ℝ) (right below : Bool) (p : Point) : Point :=
  bisect (reflectAxes L right below p)

theorem copyFrame_ds (L : ℝ) (right below : Bool) (p q : Point) :
    ds (copyFrame L right below p) (copyFrame L right below q) = ds p q := by
  simp only [ds,copyFrame,bisect,bisector_isometry]
  cases right <;> cases below <;> simp [reflectAxes] <;> ring

#print axioms copyFrame_ds

theorem copyFrame_onto (L : ℝ) (right below : Bool) (p : Point) :
    ∃ q, copyFrame L right below q = p := by
  have hinv (u : Point) : reflectAxes L right below (reflectAxes L right below u) = u := by
    cases right <;> cases below <;> simp [reflectAxes]
  refine ⟨reflectAxes L right below (bisect p), ?_⟩
  rw [copyFrame, hinv]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  ext <;> simp only [bisect]
  · linear_combination p.1 / 4 * hs
  · linear_combination p.2 / 4 * hs

#print axioms copyFrame_onto

def outsideWall (P : Normalized m L) (right : Bool) : Normalized m L :=
  if right then P.reverse.tilt else P.tilt

def outerSite (P : Normalized m L) (below : Bool) (i : Fin m) : P.Copies :=
  if below then P.lower i else Sum.inl i

theorem copyFrame_nonneg (P : Normalized m L) (right below : Bool) (j : P.Copies) :
    0 ≤ (copyFrame L right below (P.copyCoord j)).2 := by
  obtain ⟨h1,h2⟩ := P.copies_inside j
  cases right <;> cases below <;>
    simp only [copyFrame, bisect, reflectAxes, copyCoord, Bool.false_eq_true, ↓reduceIte] <;>
    linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

#print axioms copyFrame_nonneg

theorem copyFrame_low (P : Normalized m L) (right below : Bool) (j : P.Copies)
    (hl : (copyFrame L right below (P.copyCoord j)).2 < 1/2) :
    ∃ i, (P.outsideWall right).y i < 1/2 ∧ P.outerSite below i = j := by
  cases right <;> cases below
  · exact (P.upper_strip j).mp hl
  · apply (P.lower_strip j).mp
    simpa [copyFrame,bisect,reflectAxes,copyCoord] using hl
  · exact (P.right_strips j).1.mp hl
  · apply (P.right_strips j).2.mp
    simpa [copyFrame,bisect,reflectAxes,copyCoord] using hl

#print axioms copyFrame_low

theorem copyFrame_site (P : Normalized m L) (right below : Bool) (i : Fin m)
    (hl : (P.outsideWall right).y i < 1/2) :
    copyFrame L right below (P.copyCoord (P.outerSite below i)) =
      (P.outsideWall right).coord i := by
  cases below
  · cases right <;> rfl
  · have h : P.Y (P.lower i) = -P.y i := by
      cases right
      · exact P.y_lower i hl
      · exact P.reverse.y_lower i hl
    simp only [copyFrame, reflectAxes, copyCoord, outerSite, ↓reduceIte, P.x_lower, h, neg_neg]
    cases right <;> rfl

#print axioms copyFrame_site

end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore.Delaunay

noncomputable section

variable {m n k : ℕ} {L : ℝ}

/-- Strict empty-circle construction transported into any of the four
outer-wall frames of the reflected packing. -/
theorem rhombus_links (P : Normalized m L) (right below : Bool)
    (W : (P.outsideWall right).Wall n) (loss_lt : ∑ i, W.loss i < 1) (width : L < n)
    {F : Finset Face} (T : EmptyCover (Set.range P.copyCoord) F) (i : Fin n) :
    ds (P.copyCoord (P.outerSite below (W.site i.castSucc)))
      (P.copyCoord (P.outerSite below (W.site i.succ))) < 3 ∧
    ∃ f ∈ F, P.copyCoord (P.outerSite below (W.site i.castSucc)) ∈ f.vertices ∧
      P.copyCoord (P.outerSite below (W.site i.succ)) ∈ f.vertices := by
  let Q := P.outsideWall right
  let a := W.site i.castSucc
  let b := W.site i.succ
  let A := P.copyCoord (P.outerSite below a)
  let B := P.copyCoord (P.outerSite below b)
  let R := copyFrame L right below
  have ha : R A = Q.coord a := P.copyFrame_site right below _ (W.low _)
  have hb : R B = Q.coord b := P.copyFrame_site right below _ (W.low _)
  have hs : W.length i < Real.sqrt 3 := W.length_lt loss_lt width i
  have hd : ds A B = W.length i ^ 2 := by
    rw [← copyFrame_ds L right below]
    change ds (R A) (R B) = _
    rw [ha,hb,ds_symm,W.pythagoras]
    rfl
  have hu : ds A B < 3 := by
    nlinarith only [hd,hs,W.length_ge i,Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  refine ⟨hu, ?_⟩
  have hx : Q.x a < Q.x b := W.mono Fin.castSucc_lt_succ
  have hn : A ≠ B := by
    intro e
    rw [e,hb] at ha
    exact hx.ne (congrArg Prod.fst ha.symm)
  have hl : 1 ≤ W.length i ^ 2 := by nlinarith [W.length_ge i]
  rw [hd] at hu
  rw [W.pythagoras] at hl hu
  obtain ⟨X,Y,_,_,_,_,h1,h2,he⟩ := ErdosOlerCore.lower_empty_circle hx
    ⟨(Q.inside a).1,W.low i.castSucc⟩ ⟨(Q.inside b).1,W.low i.succ⟩ hl hu
  obtain ⟨O,ho⟩ := copyFrame_onto L right below (X,Y)
  have heq (p q : Point) : ds p q = ds (R p) (R q) := (copyFrame_ds L right below p q).symm
  change R O = (X,Y) at ho
  have hA : ds A O = 1 := by rw [heq,ha,ho]; exact h1
  have hB : ds B O = 1 := by rw [heq,hb,ho]; exact h2
  refine T.forces (Set.mem_range_self _) (Set.mem_range_self _) hn hA hB ?_
  rintro _ ⟨j,rfl⟩ hja hjb
  let p := R (P.copyCoord j)
  have hsa : 1 ≤ ds p (Q.coord a) := by
    rw [← ha, show p = R (P.copyCoord j) from rfl, ← heq]
    exact P.copies_sep _ _ (fun e => hja (congrArg P.copyCoord e))
  have hsb : 1 ≤ ds p (Q.coord b) := by
    rw [← hb, show p = R (P.copyCoord j) from rfl, ← heq]
    exact P.copies_sep _ _ (fun e => hjb (congrArg P.copyCoord e))
  rw [heq,ho]
  refine he p.1 p.2 (P.copyFrame_nonneg right below j) hsa hsb ?_
  intro hp hq
  have hpy : 1/2 ≤ p.2 := by
    by_contra! ht
    obtain ⟨k,hk,hkj⟩ := P.copyFrame_low right below j ht
    have he' : p = Q.coord k := by unfold p; rw [← hkj]; exact P.copyFrame_site right below k hk
    rw [he'] at hp hq
    exact hk.not_ge (W.between i k hp hq)
  linarith only [mul_lt_mul_of_pos_left ((W.low i.castSucc).trans_le hpy) (sub_pos.mpr hq),
    mul_lt_mul_of_pos_left ((W.low i.succ).trans_le hpy) (sub_pos.mpr hp)]

#print axioms rhombus_links

end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized



namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore.Delaunay

variable {m n k : ℕ} {L : ℝ}

def rhombusRegion (L : ℝ) : Set Point := {p | InRhombus L p.1 p.2}

theorem rhombusRegion_convex (L : ℝ) : Convex ℝ (rhombusRegion L) := by
  rintro p ⟨ha,hb⟩ q ⟨hc,hd⟩ a b h1 h2 h3
  simp only [rhombusRegion, Set.mem_ofPred_eq, InRhombus, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have he : |a*p.2 + b*q.2| ≤ a*|p.2| + b*|q.2| := by
    simpa only [abs_mul,abs_of_nonneg h1,abs_of_nonneg h2] using abs_add_le (a*p.2) (b*q.2)
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left ha h1,mul_le_mul_of_nonneg_left hc h2]
  · linarith only [he,mul_le_mul_of_nonneg_left hb h1,mul_le_mul_of_nonneg_left hd h2,
      congrArg (fun t => Real.sqrt 3 * L * t) h3]

#print axioms rhombusRegion_convex

def RhombusListed (P : Normalized m L) (f : Face) : Prop :=
  ∃ (right below : Bool) (n : ℕ) (W : (P.outsideWall right).Wall n),
    (∑ i, W.loss i) < 1 ∧ L < n ∧ ∃ i : Fin n,
      let A := P.copyCoord (P.outerSite below (W.site i.castSucc))
      let B := P.copyCoord (P.outerSite below (W.site i.succ))
      (f.a = A ∧ f.b = B) ∨ (f.a = B ∧ f.b = A)

/-- In the reflected case, saturation follows from the rhombus count. -/
theorem rhombus_disk (P : Normalized m L) {F G : Finset Face}
    (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1)
    (hc : P.strip.card + 1 = k)
    (T : EmptyCover (Set.range P.copyCoord) G) (physical : F ⊆ G)
    (rotate : ∀ f ∈ F, f.rot ∈ F)
    (oriented : ∀ f ∈ F, 0 < turn f.a f.b f.c)
    (boundary : ∀ f ∈ F, RhombusListed P f ∨ ∃ g ∈ F, g.a = f.b ∧ g.b = f.a) :
    Disk (rhombusRegion L) (Set.range P.copyCoord) F := by
  refine T.subdisk (rhombusRegion_convex L) P.copies_inside
    (fun x hx => Rhombus.doubled_saturated P hk hm hL hc x.1 x.2 hx)
    P.copies_sep physical rotate oriented ?_
  intro f hf
  refine (boundary f hf).imp_left ?_
  rintro ⟨right,below,n,W,hl,hw,i,he⟩
  have hd := (P.rhombus_links right below W hl hw T i).1
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
    exact hd
  · rw [ds_symm,ha,hb]
    exact hd

#print axioms rhombus_disk

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
