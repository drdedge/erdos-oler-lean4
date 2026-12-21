import AxisPin

/-! Localize grid motion to breaks in two rows. Orthogonal projection
along a row is monotone. Two pinned endpoints therefore fix that
component throughout the intervening occupied segment. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m D : ℕ} [NeZero D] {X Y : Fin m → ℝ} {g : Pattern m}

omit [NeZero D] in
theorem clean_in_segment (B : Finset (ZMod D)) {i j n : ℕ}
    (len : 2*B.card ≤ n) (bound : i+n < D) :
    ∃ t ∈ Icc i (i+n), (t : ZMod D) ∉ B ∧ ((t+j:ℕ) : ZMod D) ∉ B := by
  classical
  let U := B ∪ (B.image fun x => x-j)
  let T := Icc i (i+n)
  have inj : Set.InjOn (fun t : ℕ => (t : ZMod D)) T := by
    intro a ha b hb eq
    have h := congrArg ZMod.val eq
    have aa := (mem_Icc.mp ha).2.trans_lt bound
    have bb := (mem_Icc.mp hb).2.trans_lt bound
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt aa,Nat.mod_eq_of_lt bb] using h
  have small : U.card ≤ 2*B.card := (card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le B.card).trans (by omega))
  have big : U.card < (T.image fun t : ℕ => (t : ZMod D)).card := by
    rw [card_image_of_injOn inj]
    unfold T
    rw [Nat.card_Icc]
    omega
  obtain ⟨x,hx,miss⟩ := exists_mem_notMem_of_card_lt_card big
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  refine ⟨t,ht,fun h => miss (mem_union_left _ h), fun h => ?_⟩
  exact miss (mem_union_right _ (mem_image.mpr ⟨_,h,by simp⟩))
#print axioms clean_in_segment

omit [NeZero D] in
theorem sandwiched (B : Finset (ZMod D)) (a : ℕ → ℝ) {i j n : ℕ}
    (len : 2*B.card ≤ n) (low : n ≤ i) (bound : i+n < D)
    (zero : ∀ t ∈ Icc (i-n) (i+n), (t : ZMod D) ∉ B →
      ((t+j:ℕ) : ZMod D) ∉ B → a t = 0)
    (step : ∀ t, i-n ≤ t → t < i+n → a t ≤ a (t+1)) : a i = 0 := by
  obtain ⟨l,hl,p,q⟩ := clean_in_segment (j:=j) (i:=i-n) B len (by omega)
  obtain ⟨r,hr,u,v⟩ := clean_in_segment (j:=j) B len bound
  rw [mem_Icc] at hl hr
  have mono (x y : ℕ) (hx : i-n ≤ x) (h : x ≤ y) (hy : y ≤ i+n) : a x ≤ a y := by
    induction y, h using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact (ih (by omega)).trans (step t (by omega) (by omega))
  have zl := zero l (mem_Icc.mpr (by omega)) p q
  have zr := zero r (mem_Icc.mpr (by omega)) u v
  exact le_antisymm ((mono i r (by omega) hr.1 hr.2).trans zr.le)
    (zl.ge.trans (mono l i hl.1 (by omega) (by omega)))
#print axioms sandwiched

theorem LimitTest.local_pin (Z : LimitTest D X Y g)
    (hm : m+1 = (D+1)*(D+2)/2) (ne : (islands X Y).Nonempty)
    {i j n : ℕ} (len : 4*((vacancies D X Y).card+1) ≤ n)
    (li : n ≤ i) (lj : n ≤ j) (top : i+j+n ≤ D)
    (row : ∀ t ∈ Icc (i-n) (i+n), (t,j) ∉ vacancies D X Y)
    (col : ∀ t ∈ Icc (j-n) (j+n), (i,t) ∉ vacancies D X Y)
    (u : Fin m) (xu : X u = (i:ℝ)+j/2) (yu : Y u = Real.sqrt 3*j/2) :
    Z.a u = 0 ∧ Z.b u = 0 := by
  classical
  let : Nonempty (Fin m) := ⟨u⟩
  obtain ⟨B,hB,miss⟩ := Z.forest_cover hm ne
  obtain ⟨_,pin⟩ := Z.pin_clean B (by omega) miss
  have occupied (p q : ℕ) (h : p+q ≤ D) (v : (p,q) ∉ vacancies D X Y) :
      ∃ z, X z = (p:ℝ)+q/2 ∧ Y z = Real.sqrt 3*q/2 :=
    Classical.byContradiction fun h' => v (mem_filter.mpr ⟨(grid_mem _ _ _).mpr h,h'⟩)
  choose! f hf using occupied
  have R (t) (h : i-n ≤ t ∧ t ≤ i+n) := hf t j (by omega) (row t (mem_Icc.mpr h))
  have C (t) (h : j-n ≤ t ∧ t ≤ j+n) := hf i t (by omega) (col t (mem_Icc.mpr h))
  have eq : u = f i j := by
    by_contra bad
    have := Z.sep _ _ bad
    obtain ⟨h₁,h₂⟩ := R i (by omega)
    rw [xu,yu,h₁,h₂] at this
    norm_num at this
  rw [eq]
  have a0 : Z.a (f i j) = 0 := by
    apply sandwiched B (fun t => Z.a (f t j)) (j:=j) (n:=n) (by omega) li (by omega)
    · intro t ht h₁ h₂
      have bounds := mem_Icc.mp ht
      obtain ⟨x,y⟩ := R t bounds
      exact (pin t j (by omega) (.inr (.inl ⟨h₁,h₂⟩)) _ x y).1
    · intro t lo hi
      obtain ⟨x,y⟩ := R t (by omega)
      obtain ⟨xx,yy⟩ := R (t+1) (by omega)
      have h := Z.unit_step (u:=f t j) (v:=f (t+1) j) (s:=1) (t:=0)
        (by rw [xx,x];push_cast;ring) (by rw [yy,y];ring) (by norm_num)
      simpa using h
  have b0 : Z.a (f i j)/2+Real.sqrt 3/2*Z.b (f i j) = 0 := by
    apply sandwiched B (fun t => Z.a (f i t)/2+Real.sqrt 3/2*Z.b (f i t))
      (j:=i) (n:=n) (by omega) lj (by omega)
    · intro t ht h₁ h₂
      have bounds := mem_Icc.mp ht
      obtain ⟨x,y⟩ := C t bounds
      rw [Nat.add_comm t i] at h₂
      obtain ⟨a,b⟩ := pin i t (by omega) (.inr (.inr ⟨h₁,h₂⟩)) _ x y
      rw [a,b]
      ring
    · intro t lo hi
      obtain ⟨x,y⟩ := C t (by omega)
      obtain ⟨xx,yy⟩ := C (t+1) (by omega)
      have h := Z.unit_step (u:=f i t) (v:=f i (t+1)) (s:=1/2) (t:=Real.sqrt 3/2)
        (by rw [xx,x];push_cast;ring) (by rw [yy,y];push_cast;ring)
        (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
      linarith only [h]
  rw [a0,zero_div,zero_add] at b0
  exact ⟨a0,(mul_eq_zero.mp b0).resolve_left (by positivity)⟩
#print axioms LimitTest.local_pin
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
