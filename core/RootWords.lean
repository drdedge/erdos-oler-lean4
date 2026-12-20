import DefectClassification

/-!
# Developed excursions to a terminal

Use unit step words in coordinates based at the first copy of the
root. The outward word need not be a single straight segment. On
the way back the steps appear in reverse order and rotate through
120° at a degree-five terminal, or 60° at a degree-four terminal.
These rotations account for both the reversal and the angle deficit.
-/

namespace ErdosOlerCore.DefectClassification

def moment : List Eis → ℤ
  | [] => 0
  | p :: w => eisCross p w.sum + moment w

theorem det_add_left (p q r : Eis) :
    eisCross (p+q) r = eisCross p r + eisCross q r := by
  simp only [eisCross, Prod.fst_add, Prod.snd_add]
  ring

#print axioms det_add_left

theorem det_add_right (p q r : Eis) :
    eisCross p (q+r) = eisCross p q + eisCross p r := by
  simp only [eisCross, Prod.fst_add, Prod.snd_add]
  ring

#print axioms det_add_right

theorem det_swap (p q : Eis) : eisCross p q = -eisCross q p := by
  unfold eisCross
  ring

#print axioms det_swap

theorem moment_append (u v : List Eis) :
    moment (u ++ v) = moment u + moment v + eisCross u.sum v.sum := by
  induction u with
  | nil => simp [moment,eisCross]
  | cons p u ih =>
    simp only [List.cons_append,moment,List.sum_append,ih,List.sum_cons,
      det_add_left,det_add_right]
    ring

#print axioms moment_append

theorem moment_reverse (w : List Eis) : moment w.reverse = -moment w := by
  induction w with
  | nil => simp [moment]
  | cons p w ih =>
    rw [List.reverse_cons,moment_append,ih,List.sum_reverse,List.sum_singleton,
      det_swap w.sum]
    simp [moment,eisCross]

#print axioms moment_reverse

def back (four : Bool) (p : Eis) : Eis :=
  if four then rot60 p else rot60 (rot60 p)

theorem sum_back (b : Bool) (w : List Eis) :
    (w.map (back b)).sum = back b w.sum := by
  induction w with
  | nil => cases b <;>  ext <;> simp [back,rot60]
  | cons p w ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,ih]
    cases b <;> ext <;> simp [back,rot60] <;> ring

#print axioms sum_back

theorem moment_back (b : Bool) (w : List Eis) :
    moment (w.map (back b)) = moment w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons,moment,moment,sum_back,ih]
    cases b <;> simp [back,eisCross_rot60]

#print axioms moment_back

/-- Each step in a shortest triangular-lattice path belongs to a pair
of adjacent headings. -/
def Sector (d : Eis) (w : List Eis) : Prop :=
  ∀ p ∈ w, p = d ∨ p = rot60 d

theorem sector_length {w : List Eis} {d : Eis} (h : Sector d w) :
    ∃ a b : ℕ, a+b = w.length ∧
      w.sum.1 = a*d.1 - b*d.2 ∧ w.sum.2 = a*d.2 + b*(d.1+d.2) := by
  induction w with
  | nil => exact ⟨0,0,by simp⟩
  | cons p w ih =>
    obtain ⟨a,b,hab,hx,hy⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases h p (List.mem_cons_self ..) with rfl|rfl
    · refine ⟨a+1,b,by simp; omega,?_⟩
      simp only [List.sum_cons,Prod.fst_add,Prod.snd_add,hx,hy]
      push_cast
      constructor <;> ring
    · refine ⟨a,b+1,by simp; omega,?_⟩
      simp only [List.sum_cons,Prod.fst_add,Prod.snd_add,hx,hy,rot60]
      push_cast
      constructor <;> ring

#print axioms sector_length

theorem sector_norm {d : Eis} {w : List Eis} (hd : hexNorm d = 1) (h : Sector d w) :
    3 * (w.length:ℤ)^2 ≤ 4 * hexNorm w.sum := by
  obtain ⟨a,b,hab,hx,hy⟩ := sector_length h
  rw [← hab]
  push_cast
  unfold hexNorm
  rw [hx,hy]
  have he := congrArg (fun x : ℤ => 4*((a:ℤ)^2+a*b+(b:ℤ)^2)*x) hd
  simp only [hexNorm] at he
  linarith only [he,sq_nonneg ((a:ℤ)-b)]

#print axioms sector_norm

structure Leg where
  first : Fin 6
  rest : List Eis
  four : Bool
  shortest : ∃ i, Sector (eisDir i) (eisDir first :: rest)

namespace Leg

def steps (a : Leg) := eisDir a.first :: a.rest

def word (a : Leg) := a.steps ++ a.steps.reverse.map (back a.four)

theorem norm (a : Leg) : 3 * ((a.rest.length:ℤ)+1)^2 ≤ 4 * hexNorm a.steps.sum := by
  obtain ⟨i,h⟩ := a.shortest
  simpa [steps] using sector_norm (eisDir_unit i) h

#print axioms norm

def arm (a : Leg) : Arm where
  tip := a.steps.sum
  degreeFour := a.four
  nonzero := by
    intro h
    have hn := a.norm
    rw [h] at hn
    norm_num [hexNorm] at hn
    nlinarith only [hn, Int.natCast_nonneg a.rest.length]

#print axioms arm

theorem short (a : Leg) (h : hexNorm a.arm.tip = 1) : a.rest = [] := by
  change hexNorm a.steps.sum = 1 at h
  have hn := a.norm
  rw [h] at hn
  by_contra ne
  have he : 1 ≤ (a.rest.length : ℤ) := by
    have := List.length_pos_iff.mpr ne
    omega
  nlinarith only [hn,he]

#print axioms short

theorem word_sum (a : Leg) : a.word.sum = a.arm.chord := by
  rw [word,List.sum_append,sum_back,List.sum_reverse]
  change _ = if a.four then a.steps.sum + rot60 a.steps.sum else rot60 a.steps.sum
  unfold back
  split
  · rfl
  ext <;> simp [rot60]; ring

#print axioms word_sum

theorem word_moment (a : Leg) : moment a.word = a.arm.area := by
  rw [word,moment_append,moment_back,moment_reverse,sum_back,List.sum_reverse]
  rw [Arm.area,← a.word_sum,word,List.sum_append,sum_back,List.sum_reverse,det_add_right]
  change _ = eisCross a.steps.sum a.steps.sum + eisCross a.steps.sum (back a.four a.steps.sum)
  rw [show eisCross a.steps.sum a.steps.sum = 0 by unfold eisCross; ring]
  ring

#print axioms word_moment

end Leg

def excursions (L : List Leg) := L.flatMap Leg.word

theorem excursions_sum (L : List Leg) :
    (excursions L).sum = displacement (L.map Leg.arm) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (a.word ++ excursions L).sum = a.arm.chord + displacement (L.map Leg.arm)
    rw [List.sum_append,a.word_sum,ih]

#print axioms excursions_sum

theorem excursions_moment (L : List Leg) :
    moment (excursions L) = signed (L.map Leg.arm) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change moment (a.word ++ excursions L) = a.arm.area + signed (L.map Leg.arm) +
      eisCross a.arm.chord (displacement (L.map Leg.arm))
    rw [moment_append,a.word_moment,ih,a.word_sum,excursions_sum]

#print axioms excursions_moment

end ErdosOlerCore.DefectClassification
