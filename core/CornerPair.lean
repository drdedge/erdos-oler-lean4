import FaceForest
import FaceCore

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

lemma corner_pair {x y u v s t a b : ℝ}
    (h : (x-s)^2+(y-t)^2 ≤ (1-a)^2)
    (k : (u-s)^2+(v-t)^2 ≤ (1-b)^2) (ha : a ≤ 1) (hb : b ≤ 1)
    (sep : 1 ≤ (x-u)^2+(y-v)^2) : a+b ≤ 1 := by
  have hk := mul_le_mul h k (by positivity) (by positivity)
  have dot : -(1-a)*(1-b) ≤ (x-s)*(u-s)+(y-t)*(v-t) := by
    by_contra! hn
    have hlt := mul_self_lt_mul_self (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (show (1-a)*(1-b) < -((x-s)*(u-s)+(y-t)*(v-t)) by linarith only [hn])
    linarith only [hlt,hk,sq_nonneg ((x-s)*(v-t)-(y-t)*(u-s))]
  by_contra! he
  linarith only [h,k,dot,sep,
    mul_pos (sub_pos.mpr he) (show 0 < 3-a-b by linarith only [ha,hb])]
#print axioms corner_pair

lemma FacePosition.up_radii {x y f g : ℝ} {i j : ℕ}
    (h : FacePosition x y i j true f g) :
    ((x-((i:ℝ)+j/2))^2+(y-Real.sqrt 3*j/2)^2 ≤ (1-(1-f-g))^2 ∧ 1-f-g ≤ 1) ∧
    ((x-(((i+1:ℕ):ℝ)+j/2))^2+(y-Real.sqrt 3*j/2)^2 ≤ (1-f)^2 ∧ f ≤ 1) ∧
    ((x-((i:ℝ)+((j+1:ℕ):ℝ)/2))^2+(y-Real.sqrt 3*((j+1:ℕ):ℝ)/2)^2 ≤ (1-g)^2 ∧ g ≤ 1) := by
  obtain ⟨hf,hg,hfg,rfl,rfl,_⟩ := h
  simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have p := sub_nonneg.mpr hfg
  refine ⟨⟨?_,by linarith⟩,⟨?_,by linarith⟩,⟨?_,by linarith⟩⟩
  · linarith only [mul_nonneg hf hg,congrArg (fun z : ℝ => z*g^2) r]
  · linarith only [mul_nonneg p hg,congrArg (fun z : ℝ => z*g^2) r]
  · linarith only [mul_nonneg p hf,congrArg (fun z : ℝ => z*(g-1)^2) r]
#print axioms FacePosition.up_radii

/-- Three down faces spaced two steps apart cannot be joined on
all three sides by pairs of up faces. -/
theorem no_down_three {A : Finset Face} {x y f g : Face → ℝ}
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    (i j : ℕ)
    (h0 : (i,j,false) ∈ A)
    (h1 : (i+2,j,false) ∈ A)
    (h2 : (i,j+2,false) ∈ A)
    (h3 : (i+1,j,true) ∈ A)
    (h4 : (i+2,j,true) ∈ A)
    (h5 : (i,j+1,true) ∈ A)
    (h6 : (i,j+2,true) ∈ A)
    (h7 : (i+2,j+1,true) ∈ A)
    (h8 : (i+1,j+2,true) ∈ A) : False := by
  have p0 := h _ h0
  have p1 := h _ h1
  have p2 := h _ h2
  have p3 := h _ h3
  have p4 := h _ h4
  have p5 := h _ h5
  have p6 := h _ h6
  have p7 := h _ h7
  have p8 := h _ h8
  have e3 := (p3.adjacent p0 (sep _ h3 _ h0 (by simp))).2.1 rfl rfl
  have e4 := (p4.adjacent p1 (sep _ h4 _ h1 (by simp))).1 rfl rfl
  have e5 := (p5.adjacent p0 (sep _ h5 _ h0 (by simp))).2.2 rfl rfl
  have e6 := (p6.adjacent p2 (sep _ h6 _ h2 (by simp))).1 rfl rfl
  have e7 := (p7.adjacent p1 (sep _ h7 _ h1 (by simp))).2.2 rfl rfl
  have e8 := (p8.adjacent p2 (sep _ h8 _ h2 (by simp))).2.1 rfl rfl
  have b3 := corner_pair p3.up_radii.2.1.1 p4.up_radii.1.1
    p3.up_radii.2.1.2 p4.up_radii.1.2 (sep _ h3 _ h4 (by intro e; obtain ⟨a,b⟩ := Prod.mk.inj e; obtain ⟨c,d⟩ := Prod.mk.inj b; omega))
  have b5 := corner_pair p5.up_radii.2.2.1 p6.up_radii.1.1
    p5.up_radii.2.2.2 p6.up_radii.1.2 (sep _ h5 _ h6 (by intro e; obtain ⟨a,b⟩ := Prod.mk.inj e; obtain ⟨c,d⟩ := Prod.mk.inj b; omega))
  have b7 := corner_pair p7.up_radii.2.2.1 p8.up_radii.2.1.1
    p7.up_radii.2.2.2 p8.up_radii.2.1.2 (sep _ h7 _ h8 (by intro e; obtain ⟨a,b⟩ := Prod.mk.inj e; obtain ⟨c,d⟩ := Prod.mk.inj b; omega))
  linarith only [e3,e4,e5,e6,e7,e8,b3,b5,b7,p0.2.2.1,p1.1,p2.2.1]
#print axioms no_down_three


/-- In a side-eight patch with all upward cells present, at most seven of
the ten downward cells in the even-even sublattice can be occupied. -/
theorem even_down_bound {A : Finset Face} {x y f g : Face → ℝ}
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    (i j : ℕ) (D : Finset (ℕ × ℕ))
    (up : ∀ a b : ℕ, a+b < 8 → (i+a,j+b,true) ∈ A)
    (down : ∀ p ∈ D, p.1+p.2 ≤ 3 ∧ (i+2*p.1,j+2*p.2,false) ∈ A) :
    D.card ≤ 7 := by
  let T : Finset (ℕ × ℕ) := {(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)}
  have mem (p : ℕ × ℕ) (hp : p.1+p.2 ≤ 3) : p ∈ T := by
    obtain ⟨a,b⟩ := p
    simp [T]
    change a+b ≤ 3 at hp
    omega
  have miss (a b : ℕ) (hs : a+b ≤ 2) :
      ∃ p ∈ T \ D, p = (a,b) ∨ p = (a+1,b) ∨ p = (a,b+1) := by
    by_contra! bad
    have allD (p : ℕ × ℕ) (r : p = (a,b) ∨ p = (a+1,b) ∨ p = (a,b+1)) :
        (i+2*p.1,j+2*p.2,false) ∈ A := by
      have hp : p ∈ T := mem p (by rcases r with rfl|rfl|rfl <;> omega)
      by_cases hd : p ∈ D
      · exact (down p hd).2
      have hh := bad p (Finset.mem_sdiff.mpr ⟨hp,hd⟩)
      tauto
    apply no_down_three h sep (i+2*a) (j+2*b)
    · exact allD (a,b) (.inl rfl)
    · simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using allD (a+1,b) (.inr (.inl rfl))
    · simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using allD (a,b+1) (.inr (.inr rfl))
    all_goals simp only [Nat.add_assoc]; apply up; omega
  obtain ⟨p,hp,P⟩ := miss 0 0 (by decide)
  obtain ⟨q,hq,Q⟩ := miss 2 0 (by decide)
  obtain ⟨r,hr,R⟩ := miss 0 2 (by decide)
  have pq : p ≠ q := by rcases P with rfl|rfl|rfl <;> rcases Q with rfl|rfl|rfl <;> decide
  have pr : p ≠ r := by rcases P with rfl|rfl|rfl <;> rcases R with rfl|rfl|rfl <;> decide
  have qr : q ≠ r := by rcases Q with rfl|rfl|rfl <;> rcases R with rfl|rfl|rfl <;> decide
  have sub : ({p,q,r} : Finset (ℕ × ℕ)) ⊆ T \ D := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have hc := Finset.card_le_card sub
  simp [pq,pr,qr] at hc
  have ht : T.card = 10 := by unfold T; decide
  have hd : D ⊆ T := fun p hp => mem p (down p hp).1
  have := Finset.card_sdiff_add_card_eq_card hd
  omega
#print axioms even_down_bound
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
