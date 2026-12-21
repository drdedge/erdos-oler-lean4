import Component

/-!
# Outward paths in the active contact graph

Moving a single interior site radially outwards must violate a contact.
The blocker gains at least one unit of squared radius. Equality is possible
only if the moving site is the centroid.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Active
open Finset

variable {m : ℕ} {L : ℝ} {x y : Fin m → ℝ} {p q r : Fin m}

noncomputable def rho (L : ℝ) (x y : Fin m → ℝ) (i : Fin m) :=
  (x i-L/2)^2 + (y i-Real.sqrt 3*L/6)^2

def terminal (L : ℝ) (x y : Fin m → ℝ) (p q r i : Fin m) : Prop :=
  (i = p ∨ i = q ∨ i = r) ∨ ∃ s t, WallNormal L x y i s t

theorem outward_step (hp : Peak L x y p q r) (i : Fin m)
    (hi : ¬terminal L x y p q r i) :
    ∃ j, (x i-x j)^2+(y i-y j)^2 = 1 ∧ rho L x y i + 1 ≤ rho L x y j ∧
      (0 < rho L x y i → rho L x y i + 1 < rho L x y j) := by
  let u := x i-L/2
  let v := y i-Real.sqrt 3*L/6
  have aux (a b : ℝ) (ha : 0 < a^2+b^2) (hb : 0 ≤ u*a+v*b) :
      ∃ j, (x i-x j)^2+(y i-y j)^2 = 1 ∧ (x i-x j)*a+(y i-y j)*b < 0 := by
    have hs : ∀ k, k = p ∨ k = q ∨ k = r → k ∉ ({i} : Finset (Fin m)) := by
      intro k h hk
      obtain rfl := mem_singleton.mp hk
      exact hi (.inl h)
    obtain ⟨k,s,t,⟨hk,h⟩,hd⟩ := blocking_normal hp hs (singleton_nonempty _) a b ha
      (by rw [sum_singleton]; exact hb)
    have hki := mem_singleton.mp hk
    subst k
    rcases h with h|⟨j,_,he,rfl,rfl⟩
    · exact (hi (.inr ⟨s,t,h⟩)).elim
    exact ⟨j,he,hd⟩
  by_cases h : 0 < rho L x y i
  · obtain ⟨j,he,hd⟩ := aux u v h (by nlinarith [sq_nonneg u,sq_nonneg v])
    have hg : rho L x y i + 1 < rho L x y j := by
      unfold rho
      unfold u v at hd
      linarith only [he,hd]
    exact ⟨j,he,hg.le,fun _ => hg⟩
  change ¬0 < u^2 + v^2 at h
  have hu : u = 0 := by nlinarith [sq_nonneg v]
  have hv : v = 0 := by nlinarith [sq_nonneg u]
  obtain ⟨j,he,_⟩ := aux 1 0 (by norm_num) (by simp [hu])
  refine ⟨j,he,?_,fun ht => (h ht).elim⟩
  unfold rho
  unfold u at hu
  unfold v at hv
  rw [sub_eq_zero.mp hu, sub_eq_zero.mp hv] at he ⊢
  linarith only [he]
#print axioms outward_step

theorem rho_upper (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3*x i ∧
    y i ≤ Real.sqrt 3*(L-x i)) (i : Fin m) : rho L x y i ≤ L^2/3 := by
  obtain ⟨h,hx,hy⟩ := inside i
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := mul_le_mul hx hy h (h.trans hx)
  have hq := mul_le_mul_of_nonneg_left (add_le_add hx hy) h
  unfold rho
  linear_combination hp / 3 + hq / 3 +
    (L^2/36 + x i*(L-x i)/3) * hs
#print axioms rho_upper

theorem outward_chain (hp : Peak L x y p q r)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3*x i ∧ y i ≤ Real.sqrt 3*(L-x i))
    (k : ℕ) (i : Fin m) (hk : L^2/3 < rho L x y i + k + 1) :
    ∃ (n : ℕ) (f : ℕ → Fin m), n ≤ k ∧ f 0 = i ∧ terminal L x y p q r (f n) ∧
      ∀ t < n, (x (f t)-x (f (t+1)))^2 + (y (f t)-y (f (t+1)))^2 = 1 ∧
        rho L x y (f t) + 1 ≤ rho L x y (f (t+1)) := by
  induction k generalizing i with
  | zero =>
    refine ⟨0,fun _ => i,le_rfl,rfl,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    by_contra hn
    obtain ⟨j,_,hj,_⟩ := outward_step hp i hn
    norm_num at hk
    linarith [rho_upper inside j]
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
#print axioms outward_chain

/-- In particular the twenty-point one-vacancy regime has contact depth
at most eight from any interior site to the pins or walls. -/
theorem outward_depth (hp : Peak L x y p q r) (h0 : 0 ≤ L) (hL : L < 5)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3*x i ∧ y i ≤ Real.sqrt 3*(L-x i))
    (i : Fin m) :
    ∃ (n : ℕ) (f : ℕ → Fin m), n ≤ 8 ∧ f 0 = i ∧ terminal L x y p q r (f n) ∧
      ∀ t < n, (x (f t)-x (f (t+1)))^2 + (y (f t)-y (f (t+1)))^2 = 1 ∧
        rho L x y (f t) + 1 ≤ rho L x y (f (t+1)) := by
  apply outward_chain hp inside
  have h : 0 ≤ rho L x y i := by unfold rho; positivity
  norm_num
  nlinarith
#print axioms outward_depth
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Active
