import RootWords

/-!
# A single positive vertex

The argument uses the order of the legs at the root, without a second
development of its entire link. For three unit legs the area forces two
successive negative determinants. Each needs at least five face sectors
at the root. Nine sectors cannot accommodate both.
-/

namespace ErdosOlerCore.DefectClassification

/-- Consecutive single-edge legs have a positive sector gap at the
root. The return from a degree-five terminal takes one 60° step off
the gap in developed coordinates. -/
def Gap (a b : Leg) (n : ℕ) : Prop :=
  1 ≤ n ∧ eisDir b.first = (rot60^[n-1]) (eisDir a.first)

/-- Only the cyclic order when every excursion has length two is
required. For three spokes even the first two gaps suffice. -/
def InOrder (w : List Leg) : Prop :=
  (∀ a ∈ w, a.rest = [] ∧ a.four = false) →
  match w with
  | [a,b] => ∃ n m, Gap a b n ∧ Gap b a m ∧ n + m = 8
  | [a,b,c] => ∃ n m, Gap a b n ∧ Gap b c m ∧ n + m ≤ 9
  | _ => True

theorem Leg.unit_chord {a : Leg} (h : a.rest = [] ∧ a.four = false) :
    a.arm.chord = rot60 (eisDir a.first) := by
  simp [Arm.chord,arm,steps,h.1,h.2]

#print axioms Leg.unit_chord

theorem Gap.turn {a b : Leg} {n : ℕ} (g : Gap a b n)
    (ha : a.rest = [] ∧ a.four = false) (hb : b.rest = [] ∧ b.four = false) :
    b.arm.chord = (rot60^[n-1]) a.arm.chord := by
  rw [Leg.unit_chord ha,Leg.unit_chord hb,g.2,← Function.iterate_succ_apply' rot60,
    Function.iterate_succ_apply]

#print axioms Gap.turn

theorem negative_turn {p : Eis} {n : ℕ}
    (h : eisCross p ((rot60^[n]) p) < 0) : 4 ≤ n := by
  by_contra! small
  have hn := hexNorm_nonneg p
  interval_cases n <;>
    norm_num [Function.iterate_succ_apply,rot60,eisCross,hexNorm] at h hn <;> linarith

#print axioms negative_turn

theorem opposite_turn {p : Eis} {n : ℕ} (u : hexNorm p = 1)
    (h : p + ((rot60^[n]) p) = 0) : 3 ≤ n := by
  by_contra! small
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have nz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! z
    norm_num [hexNorm,z.1,z.2] at u
  interval_cases n <;>
    norm_num [Function.iterate_succ_apply,rot60] at hx hy <;> omega

#print axioms opposite_turn

theorem pair_gaps {a b : Leg} {n m : ℕ} (g : Gap a b n) (k : Gap b a m)
    (sum : n + m = 8) (ha : a.rest = [] ∧ a.four = false)
    (hb : b.rest = [] ∧ b.four = false) (hc : a.arm.chord + b.arm.chord = 0) :
    n = 4 ∧ m = 4 := by
  have ha' : hexNorm a.arm.chord = 1 := by
    rw [Leg.unit_chord ha,hexNorm_rot60,eisDir_unit]
  have hb' : hexNorm b.arm.chord = 1 := by
    rw [Leg.unit_chord hb,hexNorm_rot60,eisDir_unit]
  have h1 := opposite_turn (n := n-1) ha' (by rw [← g.turn ha hb,hc])
  have h2 := opposite_turn (n := m-1) hb' (by rw [← k.turn hb ha,add_comm,hc])
  omega

#print axioms pair_gaps

theorem triple_turns {a b c : Arm} (h : Contour [a,b,c])
    (ha : a.area = 1) (hb : b.area = 1) (hc : c.area = 1) :
    eisCross a.chord b.chord = -1 ∧ eisCross b.chord c.chord = -1 := by
  have eq : a.chord + b.chord + c.chord = 0 := by
    simpa [displacement,add_assoc] using h.1
  have he : c.chord = -(a.chord + b.chord) := eq_neg_of_add_eq_zero_right eq
  have hs := h.2
  simp only [signed,displacement,add_zero,ha,hb,hc,he,eisCross,Prod.fst_neg,Prod.snd_neg,
    Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add] at hs ⊢
  constructor <;> linarith

#print axioms triple_turns

theorem no_nine {a b c : Leg} (h : Contour [a.arm,b.arm,c.arm])
    (loss3 : loss [a.arm,b.arm,c.arm] = 3)
    (order : InOrder [a,b,c])
    (unit : ∀ e ∈ [a,b,c], e.rest = [] ∧ e.four = false) : False := by
  obtain ⟨ha,hb,hc⟩ := three_arms _ _ _ h loss3
  obtain ⟨hab,hbc⟩ := triple_turns h ha hb hc
  obtain ⟨n,m,g,k,total⟩ := order unit
  have ua := unit a (by simp)
  have ub := unit b (by simp)
  have uc := unit c (by simp)
  have ng := negative_turn (p := a.arm.chord) (n := n-1)
    (by rw [← g.turn ua ub,hab]; decide)
  have mk := negative_turn (p := b.arm.chord) (n := m-1)
    (by rw [← k.turn ub uc,hbc]; decide)
  omega

#print axioms no_nine

/-- The sole positive vertex has degree eight. The two degree-five
terminals are adjacent to it, four sectors apart in both directions. -/
theorem single_root {w : List Leg} (closed : (excursions w).sum = 0)
    (area : moment (excursions w) = 2) (size : loss (w.map Leg.arm) ≤ 3)
    (order : InOrder w) :
    loss (w.map Leg.arm) = 2 ∧
      (∀ a ∈ w, a.rest = [] ∧ a.four = false) ∧
      ∃ a b, w = [a,b] ∧ Gap a b 4 ∧ Gap b a 4 := by
  rw [excursions_sum] at closed
  rw [excursions_moment] at area
  have co : Contour (w.map Leg.arm) := ⟨closed,area⟩
  have low : 2 ≤ loss (w.map Leg.arm) := by
    have h := loss_bound (w.map Leg.arm)
    rw [List.length_map] at h
    match w with
    | [] => simp [signed] at area
    | [a] => exact (one_arm _ co).elim
    | a :: b :: t => simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at h; omega
  obtain ⟨len,small⟩ := small_star _ co (by omega)
  rw [List.length_map] at len
  have unit : ∀ a ∈ w, a.rest = [] ∧ a.four = false := by
    intro a ha
    obtain ⟨hd,hp⟩ := small _ (List.mem_map_of_mem ha)
    refine ⟨a.short hp,?_⟩
    cases e : a.four <;> simp [Arm.deficit,Leg.arm,e] at hd ⊢
  match w with
  | [] | [_] => simp only [List.length_nil,List.length_cons,Nat.cast_add,Nat.cast_zero,Nat.cast_one] at len; omega
  | [a,b] =>
    obtain ⟨n,m,g,k,s⟩ := order unit
    have hc : a.arm.chord + b.arm.chord = 0 := by simpa [displacement] using closed
    obtain ⟨rfl,rfl⟩ := pair_gaps g k s (unit a (by simp)) (unit b (by simp)) hc
    exact ⟨by simpa using len.symm,unit,a,b,rfl,g,k⟩
  | [a,b,c] => exact (no_nine co (by simpa using len.symm) order unit).elim
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at len; omega

#print axioms single_root

end ErdosOlerCore.DefectClassification
