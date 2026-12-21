import ErdosOlerCore

/-!
# Developed stars in the one-vacancy argument

Finite parts of Wang, Yue and Zeng, arXiv:2612.21789v1, §§6 and 8.
The lattice calculations take the closed contour and its signed area as
geometric inputs (Lemma 5.7). They do not assert existence of a development.
-/

namespace ErdosOlerCore.DefectClassification

/-- The two signs of (5.1), by completing a square in axial coordinates. -/
theorem chord_triangle (p q r : Eis) (closed : p + q + r = 0) :
    3 * |eisCross p q| ≤ hexNorm p + hexNorm q + hexNorm r := by
  obtain rfl : r = -(p + q) := eq_neg_of_add_eq_zero_right closed
  have h₁ := hexNorm_nonneg (q - rot60 (rot60 p))
  have h₂ := hexNorm_nonneg (q + rot60 p)
  rw [← abs_of_nonneg (show (0 : ℤ) ≤ 3 by decide), ← abs_mul, abs_le]
  simp only [hexNorm, eisCross, rot60, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at *
  constructor <;> linarith

#print axioms chord_triangle

/-- A terminal of degree five or four, in the frame developed at the root. -/
structure Arm where
  tip : Eis
  nonzero : tip ≠ (0, 0)
  degreeFour : Bool

def Arm.deficit (a : Arm) : ℤ := if a.degreeFour then 2 else 1

/-- The displacement is (1 − ζ⁻¹)z or (1 − ζ⁻²)z. -/
def Arm.chord (a : Arm) : Eis :=
  if a.degreeFour then a.tip + rot60 a.tip else rot60 a.tip

def Arm.area (a : Arm) : ℤ := eisCross a.tip a.chord

theorem Arm.metric (a : Arm) :
    a.area = hexNorm a.tip ∧ 0 < a.area ∧
    hexNorm a.chord = (2 * a.deficit - 1) * a.area := by
  have ha : a.area = hexNorm a.tip := by
    simp only [area, chord]
    split <;> simp only [eisCross, rot60, hexNorm, Prod.fst_add, Prod.snd_add] <;> ring
  refine ⟨ha, ha.symm ▸ hexNorm_pos_of_ne_zero a.nonzero, ?_⟩
  rw [ha]
  simp only [chord, deficit]
  split <;> simp only [rot60, hexNorm, Prod.fst_add, Prod.snd_add] <;> ring

#print axioms Arm.metric

def loss : List Arm → ℤ
  | [] => 0
  | a :: tail => a.deficit + loss tail

def displacement : List Arm → Eis
  | [] => 0
  | a :: tail => a.chord + displacement tail

/-- Sum of the signed arm areas and the oriented area of the chord polygon.
Each earlier step contributes its determinant with every later step. -/
def signed : List Arm → ℤ
  | [] => 0
  | a :: tail => a.area + signed tail + eisCross a.chord (displacement tail)

def Contour (L : List Arm) : Prop := displacement L = 0 ∧ signed L = 2

theorem loss_bound (L : List Arm) : (L.length : ℤ) ≤ loss L := by
  induction L with
  | nil => simp [loss]
  | cons a L ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, loss, Arm.deficit]
    split <;> omega

#print axioms loss_bound

theorem one_arm (a : Arm) (h : Contour [a]) : False := by
  obtain ⟨_, ha, hn⟩ := a.metric
  have hz : a.chord = 0 := by simpa [displacement] using h.1
  rw [hz, show hexNorm 0 = 0 by rfl] at hn
  unfold Arm.deficit at hn
  split at hn <;> linarith

#print axioms one_arm

/-- Two positive arm areas of total two must both be one. Closure
then forces equal terminal degrees, excluding a mixed pair. -/
theorem two_arms (a b : Arm) (h : Contour [a,b]) :
    a.area = 1 ∧ b.area = 1 ∧ a.deficit = b.deficit := by
  have hc : a.chord + b.chord = 0 := by simpa [displacement] using h.1
  have hb : b.chord = -a.chord := eq_neg_of_add_eq_zero_right hc
  have hsum := h.2
  simp only [signed, displacement, add_zero, hb, eisCross, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_zero, Prod.snd_zero] at hsum
  obtain ⟨_, ha, hn⟩ := a.metric
  obtain ⟨_, hbp, hm⟩ := b.metric
  have he : a.area + b.area = 2 := by linarith
  have h₁ : a.area = 1 := by omega
  have h₂ : b.area = 1 := by omega
  rw [h₁] at hn
  rw [h₂, hb, show hexNorm (-a.chord) = hexNorm a.chord by
    simp only [hexNorm, Prod.fst_neg, Prod.snd_neg]; ring] at hm
  exact ⟨h₁, h₂, by linarith⟩

#print axioms two_arms

/-- Three degree-five terminals must all lie one lattice step from the root. -/
theorem three_arms (a b c : Arm) (h : Contour [a,b,c]) (ht : loss [a,b,c] = 3) :
    a.area = 1 ∧ b.area = 1 ∧ c.area = 1 := by
  have hd : a.deficit = 1 ∧ b.deficit = 1 ∧ c.deficit = 1 := by
    simp only [loss, Arm.deficit] at ht ⊢
    split_ifs at * <;> omega
  have hc : a.chord + b.chord + c.chord = 0 := by
    simpa [displacement, add_assoc] using h.1
  have hi := chord_triangle a.chord b.chord c.chord hc
  have hr : c.chord = -(a.chord + b.chord) := eq_neg_of_add_eq_zero_right hc
  have hsum := h.2
  have he : a.area + b.area + c.area + eisCross a.chord b.chord = 2 := by
    simp only [signed, displacement, add_zero, hr, eisCross, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add] at hsum ⊢
    linarith
  obtain ⟨_, ha, hn⟩ := a.metric
  obtain ⟨_, hb, hm⟩ := b.metric
  obtain ⟨_, hp, hk⟩ := c.metric
  rw [hn, hm, hk, hd.1, hd.2.1, hd.2.2] at hi
  have : a.area + b.area + c.area ≤ 3 := by
    linarith [neg_le_abs (eisCross a.chord b.chord)]
  omega

#print axioms three_arms

/-- The complete degree-eight and degree-nine terminal lists. -/
theorem small_star (L : List Arm) (h : Contour L) (hl : loss L = 2 ∨ loss L = 3) :
    (L.length : ℤ) = loss L ∧ ∀ a ∈ L, a.deficit = 1 ∧ hexNorm a.tip = 1 := by
  have hlen := loss_bound L
  match L with
  | [] => simp [loss] at hl
  | [a] => exact (one_arm a h).elim
  | [a,b] =>
    obtain ⟨ha, hb, hd⟩ := two_arms a b h
    simp only [loss, add_zero] at hl
    simp [loss, ← a.metric.1, ← b.metric.1, ha, hb,
      show a.deficit = 1 by omega, show b.deficit = 1 by omega]
  | [a,b,c] =>
    simp at hlen
    have ht : loss [a,b,c] = 3 := by omega
    obtain ⟨ha, hb, hc⟩ := three_arms a b c h ht
    have hd : a.deficit = 1 ∧ b.deficit = 1 ∧ c.deficit = 1 := by
      simp only [loss, Arm.deficit] at ht ⊢
      split_ifs at * <;> omega
    simp [ht, ← a.metric.1, ← b.metric.1, ← c.metric.1, ha, hb, hc, hd]
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

#print axioms small_star


/-- Six nonempty straight runs of the developed link, starting in direction
(1,0). The last run travels in direction (1,−1). -/
structure Link where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  positive : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ e ∧ 1 ≤ f
  closed : a - c - d + f = 0 ∧ b + c - e - f = 0

def Link.sides (s : Link) := [s.a, s.b, s.c, s.d, s.e, s.f]

def Link.perimeter (s : Link) := s.a + s.b + s.c + s.d + s.e + s.f

/-- Oriented shoelace sum. The first and last determinants vanish. -/
def Link.area (s : Link) : ℤ :=
  let p : Eis := (s.a, 0)
  let q : Eis := (s.a, s.b)
  let r : Eis := (s.a - s.c, s.b + s.c)
  let t : Eis := (s.a - s.c - s.d, s.b + s.c)
  let u : Eis := (s.a - s.c - s.d, s.b + s.c - s.e)
  eisCross p q + eisCross q r + eisCross r t + eisCross t u

/-- Lemma 6.1. With eight steps the two extra steps must be opposite. -/
theorem Link.eight (s : Link) (hp : s.perimeter = 8) :
    (s.sides = [2,1,1,2,1,1] ∨ s.sides = [1,2,1,1,2,1] ∨
     s.sides = [1,1,2,1,1,2]) ∧ s.area = 10 := by
  have hs := s.positive
  have hc := s.closed
  unfold perimeter at hp
  have h : (s.a = 2 ∧ s.b = 1 ∧ s.c = 1 ∧ s.d = 2 ∧ s.e = 1 ∧ s.f = 1) ∨
      (s.a = 1 ∧ s.b = 2 ∧ s.c = 1 ∧ s.d = 1 ∧ s.e = 2 ∧ s.f = 1) ∨
      (s.a = 1 ∧ s.b = 1 ∧ s.c = 2 ∧ s.d = 1 ∧ s.e = 1 ∧ s.f = 2) := by omega
  rcases h with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ <;>
    norm_num [sides, area, eisCross, a,b,c,d,e,f]

#print axioms Link.eight

/-- Lemma 8.1. The alternating runs close but their area is too large. -/
theorem Link.nine (s : Link) (hp : s.perimeter = 9) :
    (s.sides = [2,1,2,1,2,1] ∨ s.sides = [1,2,1,2,1,2]) ∧ s.area = 13 := by
  have hs := s.positive
  have hc := s.closed
  unfold perimeter at hp
  have hdiff : s.a - s.d = 1 ∨ s.a - s.d = -1 := by
    have hi : -1 ≤ s.a - s.d ∧ s.a - s.d ≤ 1 := by omega
    omega
  have h : (s.a = 2 ∧ s.b = 1 ∧ s.c = 2 ∧ s.d = 1 ∧ s.e = 2 ∧ s.f = 1) ∨
      (s.a = 1 ∧ s.b = 2 ∧ s.c = 1 ∧ s.d = 2 ∧ s.e = 1 ∧ s.f = 2) := by omega
  rcases h with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f⟩ <;>
    norm_num [sides, area, eisCross, a,b,c,d,e,f]

#print axioms Link.nine

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Negative defects have total magnitude P. -/
theorem negative_mass (G : DefectGraph V) :
    ∑ v ∈ Finset.univ.filter (fun v => G.d v < 0), -G.d v = posExcess G.d := by
  rw [Finset.sum_filter, posExcess]
  calc
    _ = ∑ v : V, (max (G.d v) 0 - G.d v) := by
      apply Finset.sum_congr rfl
      intro v _
      split <;> omega
    _ = _ := by rw [Finset.sum_sub_distrib, G.sum_d_zero, sub_zero]

#print axioms negative_mass

/-- Geometric data for a root whose other exceptional vertices have degree
four or five. Only when all arms are unit and end at degree-five vertices
is a six-direction development of the link required. -/
structure Star (G : DefectGraph V) (o : V) where
  terminals : List V
  distinct : terminals.Nodup
  covers : terminals.toFinset = Finset.univ.filter (fun v => G.d v < 0)
  arm : V → Arm
  deficits : ∀ v ∈ terminals, (arm v).deficit = -G.d v
  contour : Contour (terminals.map arm)
  link : (∀ v ∈ terminals, G.d v = -1 ∧ hexNorm (arm v).tip = 1) →
    ∃ s : Link, s.perimeter = 6 + G.d o ∧ s.area = s.perimeter + 2

theorem Star.total {G : DefectGraph V} {o : V} (S : Star G o) :
    loss (S.terminals.map S.arm) = posExcess G.d := by
  have aux (L : List V) : loss (L.map S.arm) = (L.map (fun v => (S.arm v).deficit)).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons, List.sum_cons, loss, ih]
  rw [aux, ← List.sum_toFinset _ S.distinct, ← negative_mass G, ← S.covers]
  apply Finset.sum_congr rfl
  intro v hv
  exact S.deficits v (List.mem_toFinset.mp hv)

#print axioms Star.total

/-- The degree-eight branch has two degree-five neighbors at opposite
midpoints of the long sides. The degree-nine branch cannot occur. -/
theorem classify_star {G : DefectGraph V} {o : V} (S : Star G o)
    (hr : G.d o = posExcess G.d) (hp : posExcess G.d = 2 ∨ posExcess G.d = 3) :
    G.d o = 2 ∧ S.terminals.length = 2 ∧
    (∀ v ∈ S.terminals, G.d v = -1 ∧ hexNorm (S.arm v).tip = 1) ∧
    ∃ s : Link, s.area = 10 ∧ (s.sides = [2,1,1,2,1,1] ∨
      s.sides = [1,2,1,1,2,1] ∨ s.sides = [1,1,2,1,1,2]) := by
  obtain ⟨hlen, hm⟩ := small_star _ S.contour (by rw [S.total]; exact hp)
  rw [List.length_map, S.total] at hlen
  have hu : ∀ v ∈ S.terminals, G.d v = -1 ∧ hexNorm (S.arm v).tip = 1 := by
    intro v hv
    obtain ⟨hd, ht⟩ := hm (S.arm v) (List.mem_map_of_mem hv)
    rw [S.deficits v hv] at hd
    exact ⟨by omega, ht⟩
  obtain ⟨s, hs, ha⟩ := S.link hu
  rcases hp with h | h
  · obtain ⟨hc, he⟩ := s.eight (by omega)
    exact ⟨by omega, by omega, hu, s, he, hc⟩
  · have := (s.nine (by omega)).2
    omega

#print axioms classify_star

end ErdosOlerCore.DefectClassification
