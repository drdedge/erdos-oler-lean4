import LocalPin

/-! A positive projection propagates along a unit row. At a boundary
it reflects into the next row. Three legs suffice to reach a pinned
site unless some vacancy interrupts the trajectory first. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m D : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

theorem two_avoid (B : Finset ℕ) (n : ℕ) (len : 2*B.card ≤ n)
    (p q : ℕ → ℕ) (ip : Set.InjOn p (Icc 0 n : Finset ℕ))
    (iq : Set.InjOn q (Icc 0 n : Finset ℕ)) :
    ∃ t ≤ n, p t ∉ B ∧ q t ∉ B := by
  let T := Icc 0 n
  have bound (f : ℕ → ℕ) (inj : Set.InjOn f T) :
      (T.filter fun t => f t ∈ B).card ≤ B.card := by
    rw [← card_image_of_injOn (inj.mono (show ↑(T.filter fun t => f t ∈ B) ⊆ (T : Set ℕ)
      from fun _ h => (mem_filter.mp h).1))]
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  by_contra! bad
  have sub : T ⊆ (T.filter fun t => p t ∈ B) ∪ (T.filter fun t => q t ∈ B) := by
    intro t ht
    by_cases h : p t ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,bad t (mem_Icc.mp ht).2 h⟩)
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (bound p ip) (bound q iq)))
  unfold T at b
  rw [Nat.card_Icc] at b
  omega
#print axioms two_avoid

def Clear (V : Finset (ℕ × ℕ)) (i j r : ℕ) : Prop :=
  ∀ a b, a ≤ i+r → i ≤ a+r → b ≤ j+r → j ≤ b+r → (a,b) ∉ V

theorem positive_leg (B : Finset ℕ) (n l : ℕ) (len : 2*B.card ≤ n)
    (p q : ℕ → ℕ) (ip : Set.InjOn p (Icc 0 l : Finset ℕ))
    (iq : Set.InjOn q (Icc 0 l : Finset ℕ))
    (u : ℕ → ℝ) (beginning : 0 < u 0)
    (step : ∀ t, t < min n l → u t ≤ u (t+1))
    (pin : ∀ t, t ≤ min n l → p t ∉ B → q t ∉ B → u t = 0) :
    l < n ∧ 0 < u l := by
  have pos (t) (h : t ≤ min n l) : 0 < u t := by
    induction t with
    | zero => exact beginning
    | succ t ih => exact (ih (by omega)).trans_le (step t h)
  have lt : l < n := by
    by_contra! h
    have sub : ↑(Icc 0 n : Finset ℕ) ⊆ ↑(Icc 0 l : Finset ℕ) := by
      intro t ht
      exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp ht).2.trans h⟩
    obtain ⟨t,ht,hp,hq⟩ := two_avoid B n len p q (ip.mono sub) (iq.mono sub)
    exact (pos t (by omega)).ne' (pin t (by omega) hp hq)
  exact ⟨lt,pos l (by omega)⟩
#print axioms positive_leg

section Routes
variable {n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}
noncomputable def Pr (Z : LimitTest D X Y g) (u : Fin m) := 2*Z.a u
noncomputable def Qr (Z : LimitTest D X Y g) (u : Fin m) := -Z.a u-Real.sqrt 3*Z.b u
noncomputable def Rr (Z : LimitTest D X Y g) (u : Fin m) := -Z.a u+Real.sqrt 3*Z.b u

structure Routes (Z : LimitTest D X Y g) (f : ℕ → ℕ → Fin m)
    (B : Finset ℕ) (n : ℕ) : Prop where
  len : 2*B.card ≤ n
  site : ∀ i j, i+j ≤ D → (i,j) ∉ vacancies D X Y →
    X (f i j) = (i:ℝ)+j/2 ∧ Y (f i j) = Real.sqrt 3*j/2
  pin : ∀ i j, i+j ≤ D → (i,j) ∉ vacancies D X Y →
    ((i ∉ B ∧ j ∉ B) ∨ (i ∉ B ∧ i+j ∉ B) ∨ (j ∉ B ∧ i+j ∉ B)) →
    Z.a (f i j) = 0 ∧ Z.b (f i j) = 0

variable {Z : LimitTest D X Y g} {f : ℕ → ℕ → Fin m} {B : Finset ℕ}
  {i j : ℕ}

theorem Routes.right (H : Routes Z f B n) (box : i+j ≤ D)
    (safe : ∀ t ≤ min n (D-(i+j)), (i+t,j) ∉ vacancies D X Y) (h : 0 < Pr Z (f i j)) :
    D-(i+j) < n ∧ 0 < Qr Z (f (D-j) j) := by
  have leg := positive_leg B n (D-(i+j)) H.len (fun t => i+t) (fun t => i+t+j)
    (fun a _ b _ e => by dsimp at e; omega) (fun a _ b _ e => by dsimp at e; omega)
    (fun t => Pr Z (f (i+t) j)) (by simpa using h)
  have step (t : ℕ) (ht : t < min n (D-(i+j))) :
      Pr Z (f (i+t) j) ≤ Pr Z (f (i+(t+1)) j) := by
    obtain ⟨a,b⟩ := H.site (i+t) j (by omega) (safe t (by omega))
    obtain ⟨c,d⟩ := H.site (i+(t+1)) j (by omega) (safe _ ht)
    have e := Z.unit_step (u:=f (i+t) j) (v:=f (i+(t+1)) j) (s:=1) (t:=0)
      (by rw [a,c];push_cast;ring) (by rw [b,d];ring) (by norm_num)
    unfold Pr
    linarith only [e]
  obtain ⟨lt,pos⟩ := leg step (fun t ht a b => by
    unfold Pr
    rw [(H.pin (i+t) j (by omega) (safe t ht) (.inr (.inl ⟨a,b⟩))).1,mul_zero])
  rw [show i+(D-(i+j))=D-j by omega] at pos
  obtain ⟨x,y⟩ := H.site (D-j) j (by omega) (by simpa only [show i+(D-(i+j))=D-j by omega] using safe (D-(i+j)) (by omega))
  have r := Z.right (f (D-j) j) (by rw [x,y,Nat.cast_sub (by omega : j ≤ D)]; ring)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold Pr at pos
  unfold Qr
  exact ⟨lt,by linarith only [pos,Z.nonneg,mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg 3), congrArg (fun z : ℝ => z*(Z.a (f (D-j) j)+Z.c)) e]⟩

theorem Routes.down (H : Routes Z f B n) (box : i+j ≤ D)
    (safe : ∀ t ≤ min n j, (i,j-t) ∉ vacancies D X Y) (h : 0 < Qr Z (f i j)) :
    j < n ∧ 0 < Rr Z (f i 0) := by
  have leg := positive_leg B n j H.len (fun t => j-t) (fun t => i+(j-t))
    (fun a ha b hb e => by dsimp at e; have aa := (mem_Icc.mp ha).2; have bb := (mem_Icc.mp hb).2; omega)
    (fun a ha b hb e => by dsimp at e; have aa := (mem_Icc.mp ha).2; have bb := (mem_Icc.mp hb).2; omega)
    (fun t => Qr Z (f i (j-t))) (by simpa using h)
  have step (t : ℕ) (ht : t < min n j) :
      Qr Z (f i (j-t)) ≤ Qr Z (f i (j-(t+1))) := by
    obtain ⟨a,b⟩ := H.site i (j-t) (by omega) (safe t (by omega))
    obtain ⟨c,d⟩ := H.site i (j-(t+1)) (by omega) (safe _ ht)
    have e := Z.unit_step (u:=f i (j-t)) (v:=f i (j-(t+1))) (s:=-1/2) (t:=-Real.sqrt 3/2)
      (by rw [a,c,Nat.cast_sub (by omega : t ≤ j),Nat.cast_sub (by omega : t+1 ≤ j)];push_cast;ring)
      (by rw [b,d,Nat.cast_sub (by omega : t ≤ j),Nat.cast_sub (by omega : t+1 ≤ j)];push_cast;ring)
      (by linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
    unfold Qr
    linarith only [e]
  obtain ⟨lt,pos⟩ := leg step (fun t ht a b => by
    obtain ⟨x,y⟩ := H.pin i (j-t) (by omega) (safe t ht) (.inr (.inr ⟨a,b⟩))
    simp only [Qr,x,y,neg_zero,mul_zero,sub_zero])
  rw [Nat.sub_self] at pos
  obtain ⟨_,y⟩ := H.site i 0 (by omega) (by simpa using safe j (by omega))
  have r := Z.base (f i 0) (by rw [y];simp)
  unfold Qr at pos
  unfold Rr
  exact ⟨lt,by linarith only [pos,mul_nonneg (Real.sqrt_nonneg 3) r]⟩

theorem Routes.left (H : Routes Z f B n) (box : i+j ≤ D)
    (safe : ∀ t ≤ min n i, (i-t,j+t) ∉ vacancies D X Y) (h : 0 < Rr Z (f i j)) :
    i < n ∧ 0 < Pr Z (f 0 (j+i)) := by
  have leg := positive_leg B n i H.len (fun t => i-t) (fun t => j+t)
    (fun a ha b hb e => by dsimp at e; have aa := (mem_Icc.mp ha).2; have bb := (mem_Icc.mp hb).2; omega)
    (fun a _ b _ e => by dsimp at e; omega)
    (fun t => Rr Z (f (i-t) (j+t))) (by simpa using h)
  have step (t : ℕ) (ht : t < min n i) :
      Rr Z (f (i-t) (j+t)) ≤ Rr Z (f (i-(t+1)) (j+(t+1))) := by
    obtain ⟨a,b⟩ := H.site (i-t) (j+t) (by omega) (safe t (by omega))
    obtain ⟨c,d⟩ := H.site (i-(t+1)) (j+(t+1)) (by omega) (safe _ ht)
    have e := Z.unit_step (u:=f (i-t) (j+t)) (v:=f (i-(t+1)) (j+(t+1))) (s:=-1/2) (t:=Real.sqrt 3/2)
      (by rw [a,c,Nat.cast_sub (by omega : t ≤ i),Nat.cast_sub (by omega : t+1 ≤ i)];push_cast;ring)
      (by rw [b,d];push_cast;ring)
      (by linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
    unfold Rr
    linarith only [e]
  obtain ⟨lt,pos⟩ := leg step (fun t ht a b => by
    obtain ⟨x,y⟩ := H.pin (i-t) (j+t) (by omega) (safe t ht) (.inl ⟨a,b⟩)
    simp only [Rr,x,y,neg_zero,mul_zero,add_zero])
  rw [Nat.sub_self] at pos
  obtain ⟨x,y⟩ := H.site 0 (j+i) (by omega) (by simpa using safe i (by omega))
  have r := Z.left (f 0 (j+i)) (by rw [x,y];push_cast;ring)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold Rr at pos
  unfold Pr
  exact ⟨lt,by linarith only [pos,mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg 3), congrArg (fun z : ℝ => z*Z.a (f 0 (j+i))) e]⟩

theorem Routes.no_motion (H : Routes Z f B n) (big : 2*n ≤ D)
    (box : i+j ≤ D) (cl : Clear (vacancies D X Y) i j n) :
    Z.a (f i j) = 0 ∧ Z.b (f i j) = 0 := by
  have hp : Pr Z (f i j) ≤ 0 := by
    by_contra! p
    obtain ⟨h,q⟩ := H.right box (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) p
    obtain ⟨l,r⟩ := H.down (by omega) (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) q
    have := (H.left (by omega) (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) r).1
    omega
  have hq : Qr Z (f i j) ≤ 0 := by
    by_contra! q
    obtain ⟨h,r⟩ := H.down box (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) q
    obtain ⟨l,p⟩ := H.left (by omega) (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) r
    have := (H.right (by omega) (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) p).1
    omega
  have hr : Rr Z (f i j) ≤ 0 := by
    by_contra! r
    obtain ⟨h,p⟩ := H.left box (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) r
    obtain ⟨l,q⟩ := H.right (by omega) (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) p
    have := (H.down (by omega) (fun t ht => cl _ _ (by omega) (by omega) (by omega) (by omega)) q).1
    omega
  unfold Pr at hp
  unfold Qr at hq
  unfold Rr at hr
  have e : Real.sqrt 3 * Z.b (f i j) = 0 := by linarith
  exact ⟨by linarith,(mul_eq_zero.mp e).resolve_left (by positivity)⟩
#print axioms Routes.no_motion
end Routes

/-- An occupied site, including a wall site, can move only close to a
vacancy. The distance here is the maximum difference in the two lattice
coordinates. No hypothesis on how far the label is from a wall. -/
theorem LimitTest.reflect_pin [NeZero D] (Z : LimitTest D X Y g)
    (hm : m+1 = (D+1)*(D+2)/2) (ne : (islands X Y).Nonempty)
    {i j : ℕ} (box : i+j ≤ D)
    (big : 8*(vacancies D X Y).card+12 ≤ D)
    (cl : Clear (vacancies D X Y) i j (4*(vacancies D X Y).card+6))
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
  have eq : u = f i j := by
    by_contra bad
    have := Z.sep _ _ bad
    obtain ⟨h₁,h₂⟩ := hf i j box (cl i j (by omega) (by omega) (by omega) (by omega))
    rw [xu,yu,h₁,h₂] at this
    norm_num at this
  rw [eq]
  have route : Routes Z f (dirtyLifts B) (4*(vacancies D X Y).card+6) := by
    have bound : (dirtyLifts B).card ≤ B.card+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    refine ⟨by omega,hf,?_⟩
    intro p q pq occ pair
    obtain ⟨x,y⟩ := hf p q pq occ
    apply pin p q pq _ _ x y
    have clean (a : ℕ) (ha : a ≤ D) (hn : a ∉ dirtyLifts B) : (a : ZMod D) ∉ B :=
      fun mem => hn (dirtyLifts_mem B a ha mem)
    rcases pair with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
    · exact .inl ⟨clean _ (by omega) l,clean _ (by omega) r⟩
    · exact .inr (.inl ⟨clean _ (by omega) l,clean _ pq r⟩)
    · exact .inr (.inr ⟨clean _ (by omega) l,clean _ pq r⟩)
  exact route.no_motion (by omega) box cl
#print axioms LimitTest.reflect_pin
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
