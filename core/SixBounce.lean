import LatticeMap

/-!
# Projection transport on complete triangular lattice lines

Adapted from the six-bounce construction in jrobert1430-cyber,
erdos-oler-monovacancy-rigidity, paper/main.tex §2 case 3 (b55cccfc).
Only the six traversed lines need to be occupied. All limiting unit
contacts count, whether marked in the persistent pattern or not.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

variable {m D : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

/-- From the left wall to the opposite point on the left wall, through
the right wall and base. Pick arbitrary intermediate points on each leg. -/
theorem LimitTest.three_bounce (Z : LimitTest D X Y g) (f : ℕ → ℕ → Fin m)
    {t u : ℕ} (hu : u+t = D)
    (site : ∀ i j, i+j ≤ D → (j=t ∨ i=u ∨ i+j=u) →
      X (f i j) = (i:ℝ)+j/2 ∧ Y (f i j) = Real.sqrt 3*j/2)
    (a b d : ℕ) (ha : a ≤ u) (hb : b ≤ t) (hd : d ≤ u) :
    2*Z.a (f 0 t) ≤ 2*Z.a (f a t) ∧
    2*Z.a (f a t) + 3*Z.c ≤ -Z.a (f u b)-Real.sqrt 3*Z.b (f u b) ∧
    -Z.a (f u b)-Real.sqrt 3*Z.b (f u b) ≤
      -Z.a (f (u-d) d)+Real.sqrt 3*Z.b (f (u-d) d) ∧
    -Z.a (f (u-d) d)+Real.sqrt 3*Z.b (f (u-d) d) ≤ 2*Z.a (f 0 u) := by
  let r := Real.sqrt 3
  have hr : 0 < r := by unfold r; positivity
  have hsq : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have row (i : ℕ) (hi : i < u) : Z.a (f i t) ≤ Z.a (f (i+1) t) := by
    obtain ⟨hx,hy⟩ := site i t (by omega) (.inl rfl)
    obtain ⟨hx',hy'⟩ := site (i+1) t (by omega) (.inl rfl)
    simpa using Z.unit_step (u := f i t) (v := f (i+1) t) (s := 1) (t := 0)
      (by rw [hx,hx'];push_cast;ring) (by rw [hy,hy'];ring) (by norm_num)
  have col (j : ℕ) (hj : j < t) : Z.a (f u j)+r*Z.b (f u j) ≤
      Z.a (f u (j+1))+r*Z.b (f u (j+1)) := by
    obtain ⟨hx,hy⟩ := site u j (by omega) (.inr (.inl rfl))
    obtain ⟨hx',hy'⟩ := site u (j+1) (by omega) (.inr (.inl rfl))
    have he := Z.unit_step (u := f u j) (v := f u (j+1)) (s := 1/2) (t := r/2)
      (by rw [hx,hx'];push_cast;ring) (by rw [hy,hy'];push_cast;unfold r;ring)
      (by linarith only [hsq])
    linarith only [he]
  let P := fun j => -Z.a (f (u-j) j)+r*Z.b (f (u-j) j)
  have diag (j : ℕ) (hj : j < u) : P j ≤ P (j+1) := by
    obtain ⟨hx,hy⟩ := site (u-j) j (by omega) (.inr (.inr (by omega)))
    obtain ⟨hx',hy'⟩ := site (u-(j+1)) (j+1) (by omega) (.inr (.inr (by omega)))
    have he := Z.unit_step (u := f (u-j) j) (v := f (u-(j+1)) (j+1))
      (s := -1/2) (t := r/2)
      (by rw [hx,hx',show u-j = u-(j+1)+1 by omega];push_cast;ring)
      (by rw [hy,hy'];push_cast;unfold r;ring) (by linarith only [hsq])
    unfold P
    linarith only [he]
  have right : Z.b (f u t) ≤ -r*(Z.a (f u t)+Z.c) := by
    obtain ⟨hx,hy⟩ := site u t hu.le (.inl rfl)
    exact Z.right _ (by rw [hx,hy,← hu];push_cast;ring)
  have base : 0 ≤ Z.b (f u 0) := by
    obtain ⟨_,hy⟩ := site u 0 (by omega) (.inr (.inl rfl))
    exact Z.base _ (by rw [hy];simp)
  have left : Z.b (f 0 u) ≤ r*Z.a (f 0 u) := by
    obtain ⟨hx,hy⟩ := site 0 u (by omega) (.inr (.inr (by omega)))
    exact Z.left _ (by rw [hx,hy];push_cast;ring)
  obtain ⟨h1,h2⟩ := TriVel.chain (fun i => Z.a (f i t)) row a ha
  obtain ⟨h3,h4⟩ := TriVel.chain (fun j => Z.a (f u j)+r*Z.b (f u j)) col b hb
  obtain ⟨h5,h6⟩ := TriVel.chain P diag d hd
  simp only [P,Nat.sub_zero,Nat.sub_self] at h5 h6
  unfold r at *
  refine ⟨by linarith only [h1],?_,?_,?_⟩
  · linarith only [h2,h4,mul_le_mul_of_nonneg_left right hr.le,
      congrArg (fun z : ℝ => z*(Z.a (f u t)+Z.c)) hsq]
  · linarith only [h3,h5,mul_nonneg hr.le base]
  · linarith only [h6,mul_le_mul_of_nonneg_left left hr.le,
      congrArg (fun z : ℝ => z*Z.a (f 0 u)) hsq]
#print axioms LimitTest.three_bounce

/-- A complete six-leg circuit has no room for a positive deficit.
All intermediate doubled projections coincide with the starting value. -/
theorem LimitTest.six_bounce (Z : LimitTest D X Y g) (f : ℕ → ℕ → Fin m)
    {t : ℕ} (ht : t ≤ D)
    (site : ∀ i j, i+j ≤ D → (i=t ∨ j=t ∨ i+j=t ∨ i=D-t ∨ j=D-t ∨ i+j=D-t) →
      X (f i j) = (i:ℝ)+j/2 ∧ Y (f i j) = Real.sqrt 3*j/2) :
    Z.c = 0 ∧ ∀ i j, i+j ≤ D →
      ((i=t ∨ i=D-t) → -Z.a (f i j)-Real.sqrt 3*Z.b (f i j) = 2*Z.a (f 0 t)) ∧
      ((j=t ∨ j=D-t) → 2*Z.a (f i j) = 2*Z.a (f 0 t)) ∧
      ((i+j=t ∨ i+j=D-t) → -Z.a (f i j)+Real.sqrt 3*Z.b (f i j) = 2*Z.a (f 0 t)) := by
  have forward := Z.three_bounce f (show D-t+t=D by omega)
    (fun i j hij e => site i j hij (by omega))
  have back := Z.three_bounce f (show t+(D-t)=D by omega)
    (fun i j hij e => site i j hij (by omega))
  obtain ⟨_,f1,f2,f3⟩ := forward 0 0 0 (by omega) (by omega) (by omega)
  obtain ⟨_,b1,b2,b3⟩ := back 0 0 0 (by omega) (by omega) (by omega)
  have hc : Z.c = 0 := by linarith only [Z.nonneg,f1,f2,f3,b1,b2,b3]
  have he : 2*Z.a (f 0 (D-t)) = 2*Z.a (f 0 t) := by
    linarith only [hc,f1,f2,f3,b1,b2,b3]
  refine ⟨hc,?_⟩
  intro i j hij
  refine ⟨?_,?_,?_⟩
  · rintro (h|h) <;> subst i
    · obtain ⟨_,e₁,e₂,e₃⟩ := back 0 j 0 (by omega) (by omega) (by omega)
      linarith only [hc,he,e₁,e₂,e₃]
    · obtain ⟨_,e₁,e₂,e₃⟩ := forward 0 j 0 (by omega) (by omega) (by omega)
      linarith only [hc,he,e₁,e₂,e₃]
  · rintro (h|h) <;> subst j
    · obtain ⟨e₀,e₁,e₂,e₃⟩ := forward i 0 0 (by omega) (by omega) (by omega)
      linarith only [hc,he,e₀,e₁,e₂,e₃]
    · obtain ⟨e₀,e₁,e₂,e₃⟩ := back i 0 0 (by omega) (by omega) (by omega)
      linarith only [hc,he,e₀,e₁,e₂,e₃]
  · rintro (h|h)
    · obtain ⟨_,e₁,e₂,e₃⟩ := back 0 0 j (by omega) (by omega) (by omega)
      rw [show t-j = i by omega] at e₂ e₃
      linarith only [hc,he,e₁,e₂,e₃]
    · obtain ⟨_,e₁,e₂,e₃⟩ := forward 0 0 j (by omega) (by omega) (by omega)
      rw [show D-t-j = i by omega] at e₂ e₃
      linarith only [hc,he,e₁,e₂,e₃]
#print axioms LimitTest.six_bounce

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
