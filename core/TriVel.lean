import Mathlib

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

/-- Projections P = a, Q = a+√3 b, R = -a+√3 b.
The site (i,j) represents (i+j/2,√3 j/2). -/
structure TriVel (n h k : ℕ) where
  c : ℝ
  P : ℕ → ℕ → ℝ
  Q : ℕ → ℕ → ℝ
  R : ℕ → ℕ → ℝ
  nonneg : 0 ≤ c
  sum : ∀ i j, Q i j - R i j = 2*P i j
  pin₀ : P 0 0 = 0 ∧ Q 0 0 = 0
  pin₁ : P n 0 = -c ∧ R n 0 = c
  pin₂ : Q 0 n = -2*c ∧ R 0 n = -c
  base : ∀ i, i ≤ n → (i,0) ≠ (h,k) → 0 ≤ Q i 0 + R i 0
  left : ∀ j, j ≤ n → (0,j) ≠ (h,k) → Q 0 j ≤ 4*P 0 j
  right : ∀ i j, i+j = n → (i,j) ≠ (h,k) → R i j ≤ -4*P i j - 3*c
  stepP : ∀ i j, i+j < n → (i,j) ≠ (h,k) → (i+1,j) ≠ (h,k) → P i j ≤ P (i+1) j
  stepQ : ∀ i j, i+j < n → (i,j) ≠ (h,k) → (i,j+1) ≠ (h,k) → Q i j ≤ Q i (j+1)
  stepR : ∀ i j, i+j < n → (i+1,j) ≠ (h,k) → (i,j+1) ≠ (h,k) → R (i+1) j ≤ R i (j+1)

namespace TriVel
variable {n h k : ℕ}

lemma chain {d : ℕ} (f : ℕ → ℝ) (hs : ∀ i < d, f i ≤ f (i+1)) (t : ℕ) (ht : t ≤ d) :
    f 0 ≤ f t ∧ f t ≤ f d := by
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ d) : f i ≤ f j := by
    induction hij with
    | refl => exact le_rfl
    | @step j _ ih => exact (ih (by omega)).trans (hs j hj)
  exact ⟨mono 0 t (Nat.zero_le _) ht,mono t d ht le_rfl⟩
#print axioms chain

lemma rowP (V : TriVel n h k) (i j : ℕ) (hd : i+j ≤ n) (hj : j ≠ k) :
    V.P 0 j ≤ V.P i j ∧ V.P i j ≤ V.P (n-j) j := by
  apply chain (d := n-j) (fun l => V.P l j) _ i (by omega)
  intro l hl
  exact V.stepP l j (by omega) (fun e => hj (congrArg Prod.snd e))
    (fun e => hj (congrArg Prod.snd e))
#print axioms rowP

lemma rowQ (V : TriVel n h k) (i j : ℕ) (hd : i+j ≤ n) (hi : i ≠ h) :
    V.Q i 0 ≤ V.Q i j ∧ V.Q i j ≤ V.Q i (n-i) := by
  apply chain (d := n-i) (V.Q i) _ j (by omega)
  intro l hl
  exact V.stepQ i l (by omega) (fun e => hi (congrArg Prod.fst e))
    (fun e => hi (congrArg Prod.fst e))
#print axioms rowQ

lemma rowR (V : TriVel n h k) (i j : ℕ) (hd : i+j ≤ n) (he : i+j ≠ h+k) :
    V.R (i+j) 0 ≤ V.R i j ∧ V.R i j ≤ V.R 0 (i+j) := by
  have e : ∀ l < i+j, V.R (i+j-l) l ≤ V.R (i+j-(l+1)) (l+1) := by
    intro l hl
    rw [show i+j-l = (i+j-(l+1))+1 by omega]
    exact V.stepR _ _ (by omega) (by simp only [ne_eq,Prod.mk.injEq]; omega)
      (by simp only [ne_eq,Prod.mk.injEq]; omega)
  simpa using chain (d := i+j) (fun l => V.R (i+j-l) l) e j (by omega)
#print axioms rowR

/-- Along an intact exterior row the endpoint velocities at pinned
corners squeeze every tangential projection to zero. -/
lemma outerP (V : TriVel n h k) (hk : 0 ≠ k) (i : ℕ) (hi : i ≤ n) :
    V.c = 0 ∧ 0 ≤ V.Q i 0 ∧ 0 ≤ V.R i 0 := by
  obtain ⟨a,b⟩ := V.rowP i 0 (by omega) hk
  rw [V.pin₀.1] at a
  rw [Nat.sub_zero,V.pin₁.1] at b
  have e := V.base i hi (by simp [hk])
  have f := V.sum i 0
  have := V.nonneg
  constructor
  · linarith
  · constructor <;> linarith
#print axioms outerP

lemma outerQ (V : TriVel n h k) (hh : 0 ≠ h) (j : ℕ) (hj : j ≤ n) :
    V.c = 0 ∧ 0 ≤ V.P 0 j ∧ V.R 0 j ≤ 0 := by
  obtain ⟨a,b⟩ := V.rowQ 0 j (by omega) hh
  rw [V.pin₀.2] at a
  rw [Nat.sub_zero,V.pin₂.1] at b
  have e := V.left j hj (by simp [hh])
  have f := V.sum 0 j
  have := V.nonneg
  constructor
  · linarith
  · constructor <;> linarith
#print axioms outerQ

lemma outerR (V : TriVel n h k) (hd : n ≠ h+k) (i j : ℕ) (hij : i+j = n) :
    V.c = 0 ∧ V.P i j ≤ 0 ∧ V.Q i j ≤ 0 := by
  obtain ⟨a,b⟩ := V.rowR i j hij.le (by omega)
  rw [hij,V.pin₁.2] at a
  rw [hij,V.pin₂.2] at b
  have e := V.right i j hij (by simp only [ne_eq,Prod.mk.injEq]; omega)
  have f := V.sum i j
  have := V.nonneg
  constructor
  · linarith
  · constructor <;> linarith
#print axioms outerR

/-- At a site on a broken exterior row, the other two rows through the
site both reach intact sides. Their projections and the side constraint
give the same sign conditions as on an intact row. -/
lemma baseSigns (V : TriVel n h k) (h0 : 0 < h+k) (h1 : h < n)
    (i : ℕ) (hi : i ≤ n) (he : (i,0) ≠ (h,k)) :
    0 ≤ V.Q i 0 ∧ 0 ≤ V.R i 0 := by
  by_cases hk : 0 = k
  · have hne : i ≠ h := by simp only [ne_eq,Prod.mk.injEq] at he; omega
    have a := (V.rowQ i 0 (by omega) hne).2.trans
      (V.outerR (by omega) i (n-i) (by omega)).2.2
    have b := (V.rowR i 0 (by omega) (by omega)).2.trans
      (V.outerQ (by omega) (i+0) (by omega)).2.2
    exact ⟨by linarith only [V.base i hi he,b],by linarith only [V.base i hi he,a]⟩
  · exact (V.outerP hk i hi).2
#print axioms baseSigns

lemma leftSigns (V : TriVel n h k) (h0 : 0 < h+k) (h2 : k < n)
    (j : ℕ) (hj : j ≤ n) (he : (0,j) ≠ (h,k)) :
    0 ≤ V.P 0 j ∧ V.R 0 j ≤ 0 := by
  by_cases hh : 0 = h
  · have hne : j ≠ k := by simp only [ne_eq,Prod.mk.injEq] at he; omega
    have a := (V.rowP 0 j (by omega) hne).2.trans
      (V.outerR (by omega) (n-j) j (by omega)).2.1
    have b := (V.outerP (by omega) (0+j) (by omega)).2.2.trans
      (V.rowR 0 j (by omega) (by omega)).1
    constructor <;> linarith only [V.left j hj he,V.sum 0 j,a,b]
  · exact (V.outerQ hh j hj).2
#print axioms leftSigns

lemma rightSigns (V : TriVel n h k) (h1 : h < n) (h2 : k < n)
    (i j : ℕ) (hd : i+j = n) (he : (i,j) ≠ (h,k)) :
    V.P i j ≤ 0 ∧ V.Q i j ≤ 0 := by
  by_cases hv : n = h+k
  · simp only [ne_eq,Prod.mk.injEq] at he
    have a := (V.outerQ (by omega) j (by omega)).2.1.trans
      (V.rowP i j hd.le (by omega)).1
    have b := (V.outerP (by omega) i (by omega)).2.1.trans
      (V.rowQ i j hd.le (by omega)).1
    have hwall := V.right i j hd (by simpa only [ne_eq,Prod.mk.injEq] using he)
    constructor <;> linarith only [V.nonneg,hwall,V.sum i j,a,b]
  · exact (V.outerR hv i j hd).2
#print axioms rightSigns

/-- Infinitesimal rigidity with one noncorner vacancy. Each remaining
site lies on at least two intact rows in independent directions. -/
theorem zero (V : TriVel n h k) (hh : h+k ≤ n) (h0 : 0 < h+k)
    (h1 : h < n) (h2 : k < n) :
    V.c = 0 ∧ ∀ i j, i+j ≤ n → (i,j) ≠ (h,k) →
      V.P i j = 0 ∧ V.Q i j = 0 ∧ V.R i j = 0 := by
  constructor
  · rcases hh.eq_or_lt with he|he
    · exact (V.outerP (by omega) 0 (Nat.zero_le _)).1
    · exact (V.outerR he.ne.symm n 0 rfl).1
  intro i j hd he
  have P (hj : j ≠ k) : V.P i j = 0 := by
    obtain ⟨a,b⟩ := V.rowP i j hd hj
    have l := V.leftSigns h0 h2 j (by omega) (by simp [hj])
    have r := V.rightSigns h1 h2 (n-j) j (by omega) (by simp [hj])
    exact le_antisymm (b.trans r.1) (l.1.trans a)
  have Q (hi : i ≠ h) : V.Q i j = 0 := by
    obtain ⟨a,b⟩ := V.rowQ i j hd hi
    have l := V.baseSigns h0 h1 i (by omega) (by simp [hi])
    have r := V.rightSigns h1 h2 i (n-i) (by omega) (by simp [hi])
    exact le_antisymm (b.trans r.2) (l.1.trans a)
  have R (hv : i+j ≠ h+k) : V.R i j = 0 := by
    obtain ⟨a,b⟩ := V.rowR i j hd hv
    have l := V.baseSigns h0 h1 (i+j) hd (by simp only [ne_eq,Prod.mk.injEq]; omega)
    have r := V.leftSigns h0 h2 (i+j) hd (by simp only [ne_eq,Prod.mk.injEq]; omega)
    exact le_antisymm (b.trans r.2) (l.2.trans a)
  simp only [ne_eq,Prod.mk.injEq] at he
  by_cases hi : i = h
  · have p := P (by omega)
    have r := R (by omega)
    exact ⟨p,by linarith only [p,r,V.sum i j],r⟩
  · have q := Q hi
    by_cases hj : j = k
    · have r := R (by omega)
      exact ⟨by linarith only [q,r,V.sum i j],q,r⟩
    · have p := P hj
      exact ⟨p,q,by linarith only [p,q,V.sum i j]⟩
#print axioms zero

end TriVel
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
