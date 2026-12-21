import ActiveRank

/-!
# External constraints on a moving subset

Orient wall normals inward and crossing contacts from the fixed to the moving
point. Internal contacts do not affect rigid translations or rotations.
At a strict peak, each nontrivial outward motion preserving internal contacts
must have negative scalar product with some external normal. The arguments
apply to any subset of free points. For a component of the free contact graph,
the crossing contacts can only end at pins.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Active
open Finset

variable {m : ℕ}

/-- A normal at point i from an active side of the triangle. -/
def WallNormal (L : ℝ) (x y : Fin m → ℝ) (i : Fin m) (s t : ℝ) : Prop :=
  (y i = 0 ∧ s = 0 ∧ t = 1) ∨
  (y i = Real.sqrt 3 * x i ∧ s = Real.sqrt 3 ∧ t = -1) ∨
  (y i = Real.sqrt 3 * (L-x i) ∧ s = -Real.sqrt 3 ∧ t = -1)

/-- An external constraint on S at point i. The orientation is chosen so
that a nonnegative scalar product means an admissible velocity. -/
def Support (L : ℝ) (x y : Fin m → ℝ) (S : Finset (Fin m)) (i : Fin m) (s t : ℝ) : Prop :=
  i ∈ S ∧ (WallNormal L x y i s t ∨
    ∃ j ∉ S, (x i-x j)^2 + (y i-y j)^2 = 1 ∧ s = x i-x j ∧ t = y i-y j)

variable {L : ℝ} {x y : Fin m → ℝ} {p q r : Fin m} {S : Finset (Fin m)}

/-- The first variation of the peak functional is nonnegative on the
proposed motion, so some external constraint must strictly oppose it. -/
theorem blocked (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (a b : Fin m → ℝ)
    (hm : ∃ i ∈ S, 0 < (a i)^2 + (b i)^2)
    (hint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (x i-x j)^2+(y i-y j)^2 = 1 →
      0 ≤ (x i-x j)*(a i-a j) + (y i-y j)*(b i-b j))
    (hout : 0 ≤ ∑ i ∈ S, ((x i-L/2)*a i + (y i-Real.sqrt 3*L/6)*b i)) :
    ∃ i s t, Support L x y S i s t ∧ s*a i + t*b i < 0 := by
  by_contra! h
  let A := fun i => if i ∈ S then a i else 0
  let B := fun i => if i ∈ S then b i else 0
  have cross (i j : Fin m) (hi : i ∈ S) (hj : j ∉ S)
      (hd : (x i-x j)^2+(y i-y j)^2 = 1) :
      0 ≤ (x i-x j)*(a i) + (y i-y j)*(b i) :=
    h i _ _ ⟨hi,.inr ⟨j,hj,hd,rfl,rfl⟩⟩
  have he : (∑ i, ((x i-L/2)*A i + (y i-Real.sqrt 3*L/6)*B i)) =
      ∑ i ∈ S, ((x i-L/2)*a i + (y i-Real.sqrt 3*L/6)*b i) := by
    conv_rhs => rw [← univ_inter S, ← sum_ite_mem]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [A,B,hi]
  rw [← he] at hout
  apply (not_lt_of_ge hout)
  apply hp
  · intro i hi
    simp [A,B,hs i hi]
  · intro i hi
    by_cases hS : i ∈ S
    · simpa [B,hS] using h i 0 1 ⟨hS,.inl (.inl ⟨hi,rfl,rfl⟩)⟩
    · simp [B,hS]
  · intro i hi
    by_cases hS : i ∈ S
    · simp only [A,B,ite_eq_left hS]
      linarith only [h i (Real.sqrt 3) (-1) ⟨hS,.inl (.inr (.inl ⟨hi,rfl,rfl⟩))⟩]
    · simp [A,B,hS]
  · intro i hi
    by_cases hS : i ∈ S
    · simp only [A,B,ite_eq_left hS]
      linarith only [h i (-Real.sqrt 3) (-1) ⟨hS,.inl (.inr (.inr ⟨hi,rfl,rfl⟩))⟩]
    · simp [A,B,hS]
  · intro i j hij hd
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simpa [A,B,hi,hj] using hint i hi j hj hij hd
      · simpa [A,B,hi,hj] using cross i j hi hj hd
    · by_cases hj : j ∈ S
      · rw [sub_sq_comm (x i),sub_sq_comm (y i)] at hd
        simp only [A,B,ite_eq_left hj,ite_eq_right hi]
        linarith only [cross j i hj hi hd]
      · simp [A,B,hi,hj]
  · obtain ⟨i,hi,hi'⟩ := hm
    exact ⟨i,by simpa [A,B,hi] using hi'⟩
#print axioms blocked

/-- Testing opposite signs detects any nonzero motion preserving the
internal contact equations, even when its radial variation vanishes. -/
theorem detected (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (a b : Fin m → ℝ)
    (hm : ∃ i ∈ S, 0 < (a i)^2 + (b i)^2)
    (hint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (x i-x j)^2+(y i-y j)^2 = 1 →
      (x i-x j)*(a i-a j) + (y i-y j)*(b i-b j) = 0) :
    ∃ i s t, Support L x y S i s t ∧ s*a i + t*b i ≠ 0 := by
  rcases le_total 0 (∑ i ∈ S, ((x i-L/2)*a i + (y i-Real.sqrt 3*L/6)*b i)) with h|h
  · obtain ⟨i,s,t,hn,he⟩ := blocked hp hs a b hm
      (fun i hi j hj hij hd => (hint i hi j hj hij hd).ge) h
    exact ⟨i,s,t,hn,he.ne⟩
  · obtain ⟨i,s,t,hn,he⟩ := blocked hp hs (-a) (-b) (by simpa using hm)
      (fun i hi j hj hij hd => by
        simp only [Pi.neg_apply]
        linarith only [hint i hi j hj hij hd])
      (by simpa only [Pi.neg_apply,mul_neg,← neg_add,sum_neg_distrib] using neg_nonneg.mpr h)
    simp only [Pi.neg_apply] at he
    exact ⟨i,s,t,hn,by linarith only [he]⟩
#print axioms detected

/-- No outward translation of any free subset is unopposed. -/
theorem blocking_normal (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) (hne : S.Nonempty)
    (u v : ℝ) (hm : 0 < u^2 + v^2)
    (hout : 0 ≤ ∑ i ∈ S, ((x i-L/2)*u + (y i-Real.sqrt 3*L/6)*v)) :
    ∃ i s t, Support L x y S i s t ∧ s*u + t*v < 0 :=
  blocked hp hs (fun _ => u) (fun _ => v)
    (hne.imp fun _ hi => ⟨hi,hm⟩) (by intros; simp) hout
#print axioms blocking_normal

theorem two_independent (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) (hne : S.Nonempty) :
    ∃ i s t j u v, Support L x y S i s t ∧ Support L x y S j u v ∧ s*v-t*u ≠ 0 := by
  obtain ⟨i,s,t,hi,h₁⟩ := detected hp hs (fun _ => 1) (fun _ => 0)
    (hne.imp fun _ hk => ⟨hk,by norm_num⟩) (by intros; simp)
  have hs' : s ≠ 0 := by simpa using h₁
  obtain ⟨j,u,v,hj,h₂⟩ := detected hp hs (fun _ => -t) (fun _ => s)
    (hne.imp fun _ hk => ⟨hk,by positivity⟩) (by intros; simp)
  exact ⟨i,s,t,j,u,v,hi,hj,by intro he; exact h₂ (by linarith only [he])⟩
#print axioms two_independent

/-- About every center not coinciding with the whole subset, at least
one external force has nonzero torque. -/
theorem torque (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (c d : ℝ) (hne : ∃ i ∈ S, x i ≠ c ∨ y i ≠ d) :
    ∃ i s t, Support L x y S i s t ∧ (x i-c)*t - (y i-d)*s ≠ 0 := by
  obtain ⟨k,hk,hne'⟩ := hne
  have hm : 0 < (d-y k)^2 + (x k-c)^2 := by
    rcases hne' with h|h
    · have := sub_ne_zero.mpr h
      positivity
    · have := sub_ne_zero.mpr (Ne.symm h)
      positivity
  obtain ⟨i,s,t,hi,he⟩ := detected hp hs (fun i => d-y i) (fun i => x i-c)
    ⟨k,hk,hm⟩ (by intros; ring)
  exact ⟨i,s,t,hi,fun h => he (by linarith only [h])⟩
#print axioms torque

/-- Closedness among free points is enough. In particular this applies
to any union of components of the free contact graph. -/
def ClosedFree (x y : Fin m → ℝ) (p q r : Fin m) (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, (x i-x j)^2 + (y i-y j)^2 = 1 → j = p ∨ j = q ∨ j = r

def PinNormal (x y : Fin m → ℝ) (p q r i : Fin m) (s t : ℝ) : Prop :=
  ∃ j, (j = p ∨ j = q ∨ j = r) ∧ (x i-x j)^2 + (y i-y j)^2 = 1 ∧
    s = x i-x j ∧ t = y i-y j

theorem component_support (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (hc : ClosedFree x y p q r S) (i : Fin m) (s t : ℝ) :
    Support L x y S i s t ↔
      i ∈ S ∧ (WallNormal L x y i s t ∨ PinNormal x y p q r i s t) := by
  refine and_congr_right fun hi => or_congr_right ?_
  constructor
  · rintro ⟨j,hj,hd,he⟩
    exact ⟨j,hc i hi j hj hd,hd,he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨j,hs j hj,he⟩
#print axioms component_support

/-- A free component must have independent normals supplied by the walls
or by its contacts with the three pinned vertices. -/
theorem component_constraints (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (hc : ClosedFree x y p q r S) (hne : S.Nonempty) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ s t u v,
      (WallNormal L x y i s t ∨ PinNormal x y p q r i s t) ∧
      (WallNormal L x y j u v ∨ PinNormal x y p q r j u v) ∧ s*v - t*u ≠ 0 := by
  obtain ⟨i,s,t,j,u,v,hi,hj,hd⟩ := two_independent hp hs hne
  exact ⟨i,hi.1,j,hj.1,s,t,u,v,((component_support hs hc i s t).mp hi).2,
    ((component_support hs hc j u v).mp hj).2,hd⟩
#print axioms component_constraints

/-- Without pin contacts, a nonempty free component must touch two
distinct sides. The three alternatives name the sides explicitly. -/
theorem component_walls (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (hc : ClosedFree x y p q r S) (hne : S.Nonempty)
    (hn : ∀ i ∈ S, ∀ j, j = p ∨ j = q ∨ j = r → (x i-x j)^2+(y i-y j)^2 ≠ 1) :
    ((base S y).Nonempty ∧ (left S x y).Nonempty) ∨
    ((base S y).Nonempty ∧ (right S L x y).Nonempty) ∨
    ((left S x y).Nonempty ∧ (right S L x y).Nonempty) := by
  obtain ⟨i,hi,j,hj,s,t,u,v,h₁,h₂,hd⟩ := component_constraints hp hs hc hne
  have noPin {k : Fin m} (hk : k ∈ S) (a b : ℝ) : ¬ PinNormal x y p q r k a b := by
    rintro ⟨l,hl,hd',_⟩
    exact hn k hk l hl hd'
  have B {k : Fin m} (hk : k ∈ S) (h : y k = 0) : (base S y).Nonempty :=
    ⟨k,mem_filter.mpr ⟨hk,h⟩⟩
  have A {k : Fin m} (hk : k ∈ S) (h : y k = Real.sqrt 3 * x k) : (left S x y).Nonempty :=
    ⟨k,mem_filter.mpr ⟨hk,h⟩⟩
  have C {k : Fin m} (hk : k ∈ S) (h : y k = Real.sqrt 3 * (L-x k)) : (right S L x y).Nonempty :=
    ⟨k,mem_filter.mpr ⟨hk,h⟩⟩
  rcases h₁.resolve_right (noPin hi s t) with
    ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩ <;>
    rcases h₂.resolve_right (noPin hj u v) with
      ⟨f,rfl,rfl⟩|⟨f,rfl,rfl⟩|⟨f,rfl,rfl⟩
  · exact (hd (by ring)).elim
  · exact .inl ⟨B hi e,A hj f⟩
  · exact .inr (.inl ⟨B hi e,C hj f⟩)
  · exact .inl ⟨B hj f,A hi e⟩
  · exact (hd (by ring)).elim
  · exact .inr (.inr ⟨A hi e,C hj f⟩)
  · exact .inr (.inl ⟨B hj f,C hi e⟩)
  · exact .inr (.inr ⟨A hj f,C hi e⟩)
  · exact (hd (by ring)).elim
#print axioms component_walls

/-- Third coordinate of the infinitesimal rigid motion constraint. -/
def moment (x y : Fin m → ℝ) (i : Fin m) (s t : ℝ) := x i*t-y i*s

/-- Three independent constraints on the two translations and the
rotation. Two independent normals determine an intersection of their
lines of action. A third must have nonzero torque about that intersection. -/
theorem three_independent (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (hd : ∃ i ∈ S, ∃ j ∈ S, x i ≠ x j ∨ y i ≠ y j) :
    ∃ i s t j u v k w z,
      Support L x y S i s t ∧ Support L x y S j u v ∧ Support L x y S k w z ∧
      s*v-t*u ≠ 0 ∧
      (s*v-t*u)*moment x y k w z - (s*z-t*w)*moment x y j u v +
        (u*z-v*w)*moment x y i s t ≠ 0 := by
  obtain ⟨i₀,h₀,j₀,h₁,hneq⟩ := hd
  obtain ⟨i,s,t,j,u,v,hi,hj,hd⟩ := two_independent hp hs ⟨i₀,h₀⟩
  let A := moment x y i s t
  let B := moment x y j u v
  let c := (s*B-u*A)/(s*v-t*u)
  let d := (t*B-v*A)/(s*v-t*u)
  have hm : ∃ k ∈ S, x k ≠ c ∨ y k ≠ d := by
    by_contra! he
    exact hneq.elim (fun h => h ((he i₀ h₀).1.trans (he j₀ h₁).1.symm))
      (fun h => h ((he i₀ h₀).2.trans (he j₀ h₁).2.symm))
  obtain ⟨k,w,z,hk,ht⟩ := torque hp hs c d hm
  refine ⟨i,s,t,j,u,v,k,w,z,hi,hj,hk,hd,?_⟩
  have e : (s*v-t*u)*moment x y k w z - (s*z-t*w)*B + (u*z-v*w)*A =
      (s*v-t*u)*((x k-c)*z-(y k-d)*w) := by
    unfold c d moment
    field_simp
    ring
  rw [e]
  exact mul_ne_zero hd ht
#print axioms three_independent

/-- If the walls permit an outward translation, a crossing contact must
block it. When S has no contact with a pin, the blocker is free. -/
theorem free_blocker (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) (hne : S.Nonempty)
    (hn : ∀ i ∈ S, ∀ j, j = p ∨ j = q ∨ j = r → (x i-x j)^2+(y i-y j)^2 ≠ 1)
    (u v : ℝ) (hm : 0 < u^2 + v^2)
    (hb : (base S y).Nonempty → 0 ≤ v)
    (hl : (left S x y).Nonempty → v ≤ Real.sqrt 3*u)
    (hr : (right S L x y).Nonempty → v ≤ -Real.sqrt 3*u)
    (hout : 0 ≤ ∑ i ∈ S, ((x i-L/2)*u + (y i-Real.sqrt 3*L/6)*v)) :
    ∃ i ∈ S, ∃ j ∉ S, j ≠ p ∧ j ≠ q ∧ j ≠ r ∧
      (x i-x j)^2 + (y i-y j)^2 = 1 ∧ (x i-x j)*u + (y i-y j)*v < 0 := by
  obtain ⟨i,s,t,⟨hi,h⟩,hd⟩ := blocking_normal hp hs hne u v hm hout
  rcases h with h|⟨j,hj,he,rfl,rfl⟩
  · rcases h with ⟨he,rfl,rfl⟩|⟨he,rfl,rfl⟩|⟨he,rfl,rfl⟩
    · linarith only [hd,hb ⟨i,mem_filter.mpr ⟨hi,he⟩⟩]
    · linarith only [hd,hl ⟨i,mem_filter.mpr ⟨hi,he⟩⟩]
    · linarith only [hd,hr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩]
  · have hnp := hn i hi j
    exact ⟨i,hi,j,hj,fun h => hnp (.inl h) he,fun h => hnp (.inr (.inl h)) he,
      fun h => hnp (.inr (.inr h)) he,he,hd⟩
#print axioms free_blocker

/-- Every nonzero translation consistent with all active walls of an
isolated component points strictly inward relative to its centroid. -/
theorem component_centroid (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (hc : ClosedFree x y p q r S) (hne : S.Nonempty)
    (hn : ∀ i ∈ S, ∀ j, j = p ∨ j = q ∨ j = r → (x i-x j)^2+(y i-y j)^2 ≠ 1)
    (u v : ℝ) (hm : 0 < u^2 + v^2)
    (hb : (base S y).Nonempty → 0 ≤ v)
    (hl : (left S x y).Nonempty → v ≤ Real.sqrt 3*u)
    (hr : (right S L x y).Nonempty → v ≤ -Real.sqrt 3*u) :
    (∑ i ∈ S, (x i-L/2))*u + (∑ i ∈ S, (y i-Real.sqrt 3*L/6))*v < 0 := by
  rw [sum_mul,sum_mul,← sum_add_distrib]
  by_contra! hout
  obtain ⟨i,hi,j,hj,_,_,_,hd,_⟩ := free_blocker hp hs hne hn u v hm hb hl hr hout
  exact hn i hi j (hc i hi j hj hd) hd
#print axioms component_centroid

/-- Away from the three corners a point has at most one active wall. -/
lemma wall_unique {i : Fin m} {s t u v : ℝ}
    (ha : x i = 0 → y i ≠ 0) (hb : x i = L → y i ≠ 0)
    (hc : x i = L/2 → y i ≠ Real.sqrt 3 * L/2)
    (h : WallNormal L x y i s t) (h' : WallNormal L x y i u v) :
    s = u ∧ t = v := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have ab (e : y i = 0) (f : y i = Real.sqrt 3 * x i) : False :=
    ha ((mul_eq_zero.mp (f.symm.trans e)).resolve_left hs) e
  have ac (e : y i = 0) (f : y i = Real.sqrt 3 * (L-x i)) : False :=
    hb (sub_eq_zero.mp ((mul_eq_zero.mp (f.symm.trans e)).resolve_left hs)).symm e
  have bc (e : y i = Real.sqrt 3 * x i) (f : y i = Real.sqrt 3 * (L-x i)) : False := by
    have hx : x i = L/2 := by linarith only [mul_left_cancel₀ hs (e.symm.trans f)]
    exact hc hx (by rw [e,hx]; ring)
  rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩ <;>
    rcases h' with ⟨f,rfl,rfl⟩|⟨f,rfl,rfl⟩|⟨f,rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact (ab e f).elim
  · exact (ac e f).elim
  · exact (ab f e).elim
  · exact ⟨rfl,rfl⟩
  · exact (bc e f).elim
  · exact (ac f e).elim
  · exact (bc f e).elim
  · exact ⟨rfl,rfl⟩
#print axioms wall_unique

/-- A component of at least two free points with no contact to a pin
has at least three distinct points on the boundary of the triangle. -/
theorem component_wall_count (hp : Peak L x y p q r)
    (hs : ∀ i, i = p ∨ i = q ∨ i = r → i ∉ S)
    (hc : ClosedFree x y p q r S) (hsize : 1 < S.card)
    (hn : ∀ i ∈ S, ∀ j, j = p ∨ j = q ∨ j = r → (x i-x j)^2+(y i-y j)^2 ≠ 1)
    (pins : x p = 0 ∧ y p = 0 ∧ x q = L ∧ y q = 0 ∧
      x r = L/2 ∧ y r = Real.sqrt 3 * L/2)
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2 + (y i-y j)^2) :
    3 ≤ (base S y ∪ left S x y ∪ right S L x y).card := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hsize
  have diff (i j : Fin m) (h : i ≠ j) (he : x i = x j) : y i ≠ y j := by
    intro f
    have hsep := sep i j h
    norm_num [he,f] at hsep
  have hg : x a ≠ x b ∨ y a ≠ y b := or_iff_not_imp_left.mpr fun h =>
    diff a b hab (not_not.mp h)
  obtain ⟨i,s,t,j,u,v,k,w,z,hi,hj,hk,hd,hd'⟩ :=
    three_independent hp hs ⟨a,ha,b,hb,hg⟩
  have wall {n : Fin m} {g h : ℝ} (he : Support L x y S n g h) :
      WallNormal L x y n g h := by
    rcases he.2 with e|⟨l,hl,hl',_⟩
    · exact e
    · exact (hn n he.1 l (hc n he.1 l hl hl') hl').elim
  have occupied {n : Fin m} {g h : ℝ} (he : Support L x y S n g h) :
      n ∈ base S y ∪ left S x y ∪ right S L x y := by
    rcases wall he with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he.1,e⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he.1,e⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨he.1,e⟩)
  obtain ⟨xp,yp,xq,yq,xr,yr⟩ := pins
  have unique {n : Fin m} {g h g' h' : ℝ}
      (he : Support L x y S n g h) (he' : Support L x y S n g' h') :
      g = g' ∧ h = h' := by
    have np : n ≠ p := fun e => hs n (.inl e) he.1
    have nq : n ≠ q := fun e => hs n (.inr (.inl e)) he.1
    have nr : n ≠ r := fun e => hs n (.inr (.inr e)) he.1
    exact wall_unique (by simpa [xp,yp] using diff n p np)
      (by simpa [xq,yq] using diff n q nq) (by simpa [xr,yr] using diff n r nr)
      (wall he) (wall he')
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := unique hi hj
    exact hd (by ring)
  have hik : i ≠ k := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := unique hi hk
    exact hd' (by ring)
  have hjk : j ≠ k := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := unique hj hk
    exact hd' (by ring)
  have hsub : ({i,j,k} : Finset (Fin m)) ⊆ base S y ∪ left S x y ∪ right S L x y := by
    intro n hn'
    simp only [mem_insert,mem_singleton] at hn'
    rcases hn' with rfl|rfl|rfl
    · exact occupied hi
    · exact occupied hj
    · exact occupied hk
  simpa [hij,hik,hjk] using card_le_card hsub
#print axioms component_wall_count

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Active
