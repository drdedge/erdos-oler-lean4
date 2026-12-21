import Radial

/-!
# Radial depth with pinned triangle corners

Barycentric coordinates scaled to sum to the side length have pair sums
at least one, since the corresponding distances to the three corners
are at least one. This clips off each corner and gives a sharper radial
bound up to the last step of an outward chain.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Active
open Finset

theorem barycentric_loss {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h₁ : 1 ≤ u*v+u^2+v^2) (h₂ : 1 ≤ v*w+v^2+w^2) (h₃ : 1 ≤ w*u+w^2+u^2)
    (hl : 2 ≤ u+v+w) : u+v+w-1 ≤ u*v+v*w+w*u := by
  have pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a*b+a^2+b^2) : 1 ≤ a+b := by
    by_contra! h'
    nlinarith [mul_nonneg ha hb, mul_pos (sub_pos.mpr h') (show 0 < 1+a+b by linarith)]
  rcases le_total 1 u with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pair v w hv hw h₂)),
      mul_nonneg hv hw]
  rcases le_total 1 v with k|k
  · nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (pair w u hw hu h₃)),
      mul_nonneg hu hw]
  rcases le_total 1 w with l|l
  · nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (pair u v hu hv h₁)),
      mul_nonneg hu hv]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ u+v+w-1 by linarith)]
#print axioms barycentric_loss

variable {m : ℕ} {L : ℝ} {x y : Fin m → ℝ} {p q r : Fin m}

theorem rho_nonpin (hL : 2 ≤ L)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3*x i ∧ y i ≤ Real.sqrt 3*(L-x i))
    (pins : x p = 0 ∧ y p = 0 ∧ x q = L ∧ y q = 0 ∧
      x r = L/2 ∧ y r = Real.sqrt 3*L/2)
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2+(y i-y j)^2)
    (i : Fin m) (hi : ¬ (i = p ∨ i = q ∨ i = r)) :
    rho L x y i ≤ L^2/3-L+1 := by
  obtain ⟨hp,hp',hq,hq',hr,hr'⟩ := pins
  obtain ⟨hy,hx,hz⟩ := inside i
  have h₁ := sep i p (fun h => hi (.inl h))
  have h₂ := sep i q (fun h => hi (.inr (.inl h)))
  have h₃ := sep i r (fun h => hi (.inr (.inr h)))
  rw [hp,hp'] at h₁
  rw [hq,hq'] at h₂
  rw [hr,hr'] at h₃
  let u := x i-Real.sqrt 3*y i/3
  let v := 2*Real.sqrt 3*y i/3
  let w := L-x i-Real.sqrt 3*y i/3
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hu : 0 ≤ u := by
    unfold u
    linear_combination Real.sqrt 3 / 3 * hx + (x i/3) * hs
  have hw : 0 ≤ w := by
    unfold w
    linear_combination Real.sqrt 3 / 3 * hz + ((L-x i)/3) * hs
  have hb : u+v+w-1 ≤ u*v+v*w+w*u := by
    apply barycentric_loss hu (by unfold v; positivity) hw
    · unfold u v
      linear_combination h₁ - (y i^2/3)*hs
    · unfold v w
      linear_combination h₂ - (y i^2/3)*hs
    · unfold w u
      linear_combination h₃ + (L^2/4-y i^2/3)*hs
    · unfold u v w
      linarith
  unfold rho
  unfold u v w at hb
  linear_combination hb + (L^2/36-y i^2/3)*hs
#print axioms rho_nonpin

theorem outward_chain_to_terminal (hp : Peak L x y p q r)
    {A : ℝ} (upper : ∀ j, ¬terminal L x y p q r j → rho L x y j < A)
    (k : ℕ) (i : Fin m) (hk : A ≤ rho L x y i + k) :
    ∃ (n : ℕ) (f : ℕ → Fin m), n ≤ k ∧ f 0 = i ∧ terminal L x y p q r (f n) ∧
      ∀ t < n, (x (f t)-x (f (t+1)))^2 + (y (f t)-y (f (t+1)))^2 = 1 ∧
        rho L x y (f t) + 1 ≤ rho L x y (f (t+1)) := by
  induction k generalizing i with
  | zero =>
    refine ⟨0,fun _ => i,le_rfl,rfl,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    by_contra hn
    have hu := upper i hn
    norm_num at hk
    exact hu.not_ge hk
  | succ k ih =>
    by_cases ht : terminal L x y p q r i
    · exact ⟨0,fun _ => i,Nat.zero_le _,rfl,ht,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    obtain ⟨j,he,hj,_⟩ := outward_step hp i ht
    obtain ⟨n,f,hn,hf,ht',hc⟩ := ih j (by push_cast at hk; linarith)
    let g : ℕ → Fin m := fun z => Nat.casesOn z i f
    refine ⟨n+1,g,Nat.succ_le_succ hn,rfl,ht',?_⟩
    rintro (_|t) h
    · change (x i-x (f 0))^2 + (y i-y (f 0))^2 = 1 ∧ rho L x y i + 1 ≤ rho L x y (f 0)
      rw [hf]
      exact ⟨he,hj⟩
    exact hc t (Nat.lt_of_succ_lt_succ h)
#print axioms outward_chain_to_terminal


/-- The squared-radius bound is strict for every nonpin. -/
theorem rho_nonpin_lt (h0 : 0 ≤ L) (hL : L < 5)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3*x i ∧ y i ≤ Real.sqrt 3*(L-x i))
    (pins : x p = 0 ∧ y p = 0 ∧ x q = L ∧ y q = 0 ∧
      x r = L/2 ∧ y r = Real.sqrt 3*L/2)
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2+(y i-y j)^2)
    (i : Fin m) (hi : ¬ (i = p ∨ i = q ∨ i = r)) :
    rho L x y i < 13/3 := by
  rcases le_total 2 L with h|h
  · exact (rho_nonpin h inside pins sep i hi).trans_lt (by
      nlinarith [mul_pos (sub_pos.mpr hL) (show 0 < L+2 by linarith)])
  exact (rho_upper inside i).trans_lt (by nlinarith)
#print axioms rho_nonpin_lt

/-- For twenty points at side length below five, the nonpin bound
improves eight steps to five. The bound allows a final jump to a pin. -/
theorem pinned_depth (hp : Peak L x y p q r) (h0 : 0 ≤ L) (hL : L < 5)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3*x i ∧ y i ≤ Real.sqrt 3*(L-x i))
    (pins : x p = 0 ∧ y p = 0 ∧ x q = L ∧ y q = 0 ∧
      x r = L/2 ∧ y r = Real.sqrt 3*L/2)
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2+(y i-y j)^2)
    (i : Fin m) :
    ∃ (n : ℕ) (f : ℕ → Fin m), n ≤ 5 ∧ f 0 = i ∧ terminal L x y p q r (f n) ∧
      ∀ t < n, (x (f t)-x (f (t+1)))^2 + (y (f t)-y (f (t+1)))^2 = 1 ∧
        rho L x y (f t) + 1 ≤ rho L x y (f (t+1)) := by
  apply outward_chain_to_terminal hp (A := 13/3)
  · exact fun j h => rho_nonpin_lt h0 hL inside pins sep j (fun e => h (.inl e))
  · have h : 0 ≤ rho L x y i := by unfold rho; positivity
    norm_num
    linarith
#print axioms pinned_depth

/-- An induced chain or tree on k interior sites needs at least k+1
distinct contacts across its boundary. More generally, every missing
internal edge raises the required number of crossing contacts by one. -/
theorem branch_exits (hp : Peak L x y p q r) {S : Finset (Fin m)}
    (hs : ∀ i ∈ S, ¬ terminal L x y p q r i)
    {d : ℕ}
    (ht : ((contacts S x y).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card + d ≤ S.card) :
    S.card + d ≤ ((contacts S x y).filter (fun e => ¬(e.1 ∈ S ∧ e.2 ∈ S))).card := by
  have h := subset_count hp (S := S) (fun i hi hmem => hs i hmem (.inl hi))
  have hb : base S y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hs i hi (.inr ⟨0,1,.inl ⟨he,rfl,rfl⟩⟩)
  have hl : left S x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hs i hi (.inr ⟨Real.sqrt 3,-1,.inr (.inl ⟨he,rfl,rfl⟩)⟩)
  have hr : right S L x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hs i hi (.inr ⟨-Real.sqrt 3,-1,.inr (.inr ⟨he,rfl,rfl⟩)⟩)
  rw [hb,hl,hr,card_empty] at h
  have hsum := card_filter_add_card_filter_not
    (s := contacts S x y) (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  omega
#print axioms branch_exits
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Active
