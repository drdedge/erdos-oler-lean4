import ChainOler

/-! Filling a formal chain. Insert each unused point covered by a closed
face. A small displacement toward the face centroid avoids degenerate
subtriangles, and a dilation before insertion leaves enough separation.
The final bound follows by continuity as the dilation tends to one. -/

open OlerProof ChainOler Filter Topology
noncomputable section
namespace FanPacking

variable {m : ℕ}

def side (A B X : P2) := det2 (B-A) (X-A)

def inside (A B C X : P2) :=
  0 ≤ side A B X ∧ 0 ≤ side B C X ∧ 0 ≤ side C A X

theorem cycle (A B C : P2) : side B C A = side A B C := by
  simp only [side,det2,PiLp.sub_apply]; ring

theorem reverse (A B X : P2) : side B A X = -side A B X := by
  simp only [side,det2,PiLp.sub_apply]; ring

#print axioms cycle
#print axioms reverse

/-- Moving toward the centroid gives a strict interior site in any ball. -/
theorem move_inside {A B C X : P2} {δ : ℝ} (hp : 0 < side A B C)
    (hx : inside A B C X) (hd : 0 < δ) :
    ∃ Y : P2, dist Y X < δ ∧ 0 < side A B Y ∧ 0 < side B C Y ∧ 0 < side C A Y := by
  let f (t : ℝ) := (1-3*t) • X + t • A + t • B + t • C
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 X) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/3 := by
    exact (eventually_lt_nhds (show (0 : ℝ) < 1/3 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',hδ⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (hsmall.and (hlim.eventually (Metric.ball_mem_nhds X hd)))).exists
  change 0 < t at ht
  have good (U V : P2) (h : 0 ≤ side U V X) (e : side U V (f t) =
      (1-3*t)*side U V X + t*side A B C) : 0 < side U V (f t) := by
    rw [e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h) (mul_pos ht hp)
  refine ⟨f t,hδ,good A B hx.1 ?_,good B C hx.2.1 ?_,good C A hx.2.2 ?_⟩
  all_goals
    simp only [side,det2,f,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring

#print axioms move_inside

theorem subdivision {A B C X : P2} (Y : P2) (hx : inside A B C X)
    (h₁ : 0 < side A B Y) (h₂ : 0 < side B C Y) (h₃ : 0 < side C A Y) :
    inside A B Y X ∨ inside B C Y X ∨ inside C A Y X := by
  unfold inside
  rw [reverse A Y X,reverse B Y X,reverse C Y X]
  obtain ⟨a,b,c⟩ := hx
  have he : side A Y X * side B C Y + side B Y X * side C A Y +
      side C Y X * side A B Y = 0 := by
    simp only [side,det2,PiLp.sub_apply]; ring
  by_cases hu : 0 ≤ side A Y X
  · by_cases hw : side C Y X ≤ 0
    · exact .inr (.inr ⟨c,hu,neg_nonneg.mpr hw⟩)
    have hw' := lt_of_not_ge hw
    by_cases hv : side B Y X ≤ 0
    · exact .inr (.inl ⟨b,hw'.le,neg_nonneg.mpr hv⟩)
    exfalso
    linarith only [he,mul_nonneg hu h₂.le,mul_pos (lt_of_not_ge hv) h₃,mul_pos hw' h₁]
  have hu' := lt_of_not_ge hu
  by_cases hv : 0 ≤ side B Y X
  · exact .inl ⟨a,hv,neg_nonneg.mpr hu'.le⟩
  have hv' := lt_of_not_ge hv
  by_cases hw : 0 ≤ side C Y X
  · exact .inr (.inl ⟨b,hw,neg_nonneg.mpr hv'.le⟩)
  exfalso
  linarith only [he,mul_neg_of_neg_of_pos hu' h₂,mul_neg_of_neg_of_pos hv' h₃,
    mul_neg_of_neg_of_pos (lt_of_not_ge hw) h₁]

#print axioms subdivision

def unused (S : Finset (Fin m)) (F : List (Tri m)) :=
  ∀ t ∈ F, t.1 ∉ S ∧ t.2.1 ∉ S ∧ t.2.2 ∉ S

def covered (q : Fin m → P2) (F : List (Tri m)) (X : P2) :=
  ∃ t ∈ F, inside (q t.1) (q t.2.1) (q t.2.2) X

variable {q : Fin m → P2} {F : List (Tri m)} {B : Form m → ℝ}

theorem fill (S : Finset (Fin m)) (p : Fin m → P2) {δ : ℝ} (hd : 0 < δ)
    (hp : Positive q F) (hb : Matches F B) (hu : unused S F)
    (hc : ∀ i ∈ S, covered q F (p i)) :
    ∃ (q' : Fin m → P2) (G : List (Tri m)), Positive q' G ∧ Matches G B ∧
      G.length = F.length + 2*S.card ∧ (∀ i ∈ S, dist (q' i) (p i) < δ) ∧
      ∀ i ∉ S, q' i = q i := by
  induction S using Finset.induction_on generalizing q F with
  | empty => exact ⟨q,F,hp,hb,by simp,by simp,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨⟨a,b,c⟩,ht,hx⟩ := hc i (Finset.mem_insert_self _ _)
    obtain ⟨Y,hy,ha,hb',hc'⟩ := move_inside (A := q a) (B := q b) (C := q c)
      (X := p i) (hp (a,b,c) ht) hx hd
    let q₁ := Function.update q i Y
    have hv (t : Tri m) (h : t ∈ F) :
        q₁ t.1 = q t.1 ∧ q₁ t.2.1 = q t.2.1 ∧ q₁ t.2.2 = q t.2.2 := by
      obtain ⟨h₁,h₂,h₃⟩ := hu _ h
      simp only [Finset.mem_insert,not_or] at h₁ h₂ h₃
      simp [q₁,h₁.1,h₂.1,h₃.1]
    have hv' := hv _ ht
    change q₁ a = q a ∧ q₁ b = q b ∧ q₁ c = q c at hv'
    have hi' : q₁ i = Y := Function.update_self _ _ _
    let R := F.erase (a,b,c)
    let G : List (Tri m) := (a,b,i)::(b,c,i)::(c,a,i)::R
    have hperm : F.Perm ((a,b,c)::R) := List.perm_cons_erase ht
    have hR : ∀ t ∈ R, t ∈ F := fun t h => hperm.mem_iff.mpr (List.mem_cons_of_mem _ h)
    have hpos : Positive q₁ G := by
      intro t h
      simp only [G,List.mem_cons] at h
      rcases h with rfl|rfl|rfl|h
      · change 0 < side (q₁ a) (q₁ b) (q₁ i)
        rw [hv'.1,hv'.2.1,hi']; exact ha
      · change 0 < side (q₁ b) (q₁ c) (q₁ i)
        rw [hv'.2.1,hv'.2.2,hi']; exact hb'
      · change 0 < side (q₁ c) (q₁ a) (q₁ i)
        rw [hv'.2.2,hv'.1,hi']; exact hc'
      · obtain ⟨ea,eb,ec⟩ := hv _ (hR t h)
        rw [ea,eb,ec]
        exact hp _ (hR t h)
    have hmatch : Matches G B := by
      intro w hw
      rw [← hb w hw,(hperm.map _).sum_eq]
      simp only [G,List.map_cons,List.sum_cons,around]
      linarith only [hw a i,hw b i,hw c i]
    have hfree : unused S G := by
      have sub (t) (h : t ∈ F) := hu t h
      have ht' := sub _ ht
      simp only [Finset.mem_insert,not_or] at ht'
      intro t h
      simp only [G,List.mem_cons] at h
      rcases h with rfl|rfl|rfl|h
      · exact ⟨ht'.1.2,ht'.2.1.2,hi⟩
      · exact ⟨ht'.2.1.2,ht'.2.2.2,hi⟩
      · exact ⟨ht'.2.2.2,ht'.1.2,hi⟩
      · have h' := sub t (hR _ h)
        simp only [Finset.mem_insert,not_or] at h'
        exact ⟨h'.1.2,h'.2.1.2,h'.2.2.2⟩
    have hcover (j) (hj : j ∈ S) : covered q₁ G (p j) := by
      obtain ⟨t,htj,hj'⟩ := hc j (Finset.mem_insert_of_mem hj)
      rcases List.mem_cons.mp (hperm.mem_iff.mp htj) with rfl|h
      · change inside (q a) (q b) (q c) (p j) at hj'
        rcases subdivision Y hj' ha hb' hc' with e|e|e
        · refine ⟨(a,b,i),by simp [G],?_⟩
          simpa only [hv'.1,hv'.2.1,hi'] using e
        · refine ⟨(b,c,i),by simp [G],?_⟩
          simpa only [hv'.2.1,hv'.2.2,hi'] using e
        · refine ⟨(c,a,i),by simp [G],?_⟩
          simpa only [hv'.2.2,hv'.1,hi'] using e
      · obtain ⟨ea,eb,ec⟩ := hv _ htj
        refine ⟨t,by simp [G,h],?_⟩
        rw [ea,eb,ec]
        exact hj'
    obtain ⟨q',G',p',b',l',d',e'⟩ := ih hpos hmatch hfree hcover
    refine ⟨q',G',p',b',?_,?_,?_⟩
    · rw [l',Finset.card_insert_of_notMem hi,hperm.length_eq]
      simp only [G,List.length_cons]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [e' _ hi,hi']; exact hy
      exact d' _ h
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [e' _ hj.2]
      exact Function.update_of_ne hj.1 _ _

#print axioms fill


theorem scale_side (s : ℝ) (A B X : P2) :
    side (s • A) (s • B) (s • X) = s^2 * side A B X := by
  simp only [side,det2,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

#print axioms scale_side

/-- Only edges with distinct, fixed endpoints may contribute to the boundary. -/
def supported (S : Finset (Fin m)) (B : Form m → ℝ) :=
  ∀ f g : Form m, (∀ i j, i ∉ S → j ∉ S → i ≠ j → f i j ≤ g i j) → B f ≤ B g

def weight (q : Fin m → P2) (s : ℝ) : Form m :=
  fun i j => s^2 * det2 (q i) (q j) / Real.sqrt 3 + (s * dist (q i) (q j)-1)/2

theorem scaled_bound {S : Finset (Fin m)}
    (hp : Positive q F) (hb : Matches F B) (hu : unused S F)
    (hc : ∀ i ∈ S, covered q F (q i)) (hs : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hm : supported S B) {s : ℝ} (h : 1 < s) :
    ((F.length : ℝ) + 2*S.card)/2 ≤ B (weight q s) := by
  let p (i : Fin m) := s • q i
  have hs0 : 0 < s := by linarith
  have hp' : Positive p F := by
    intro t ht
    change 0 < side (s • q t.1) (s • q t.2.1) (s • q t.2.2)
    rw [scale_side]
    exact mul_pos (by positivity) (hp _ ht)
  have hc' (i) (hi : i ∈ S) : covered p F (p i) := by
    obtain ⟨t,ht,a,b,c⟩ := hc i hi
    refine ⟨t,ht,?_⟩
    simp only [inside,p,scale_side]
    exact ⟨mul_nonneg (sq_nonneg _) a,mul_nonneg (sq_nonneg _) b,mul_nonneg (sq_nonneg _) c⟩
  obtain ⟨q',G,hg,bg,hl,hd,he⟩ :=
    fill S p (show 0 < (s-1)/2 by linarith) hp' hb hu hc'
  have close (i) : dist (q' i) (p i) < (s-1)/2 := by
    by_cases hi : i ∈ S
    · exact hd i hi
    · rw [he i hi,dist_self]; linarith
  have sep (i j) (hn : i ≠ j) : 1 ≤ dist (q' i) (q' j) := by
    have ha : s ≤ dist (p i) (p j) := by
      unfold p
      rw [dist_smul₀,Real.norm_of_nonneg hs0.le]
      exact le_mul_of_one_le_right hs0.le (hs i j hn)
    have hi := close i
    rw [dist_comm] at hi
    linarith only [ha,hi,close j,dist_triangle (p i) (q' i) (p j),
      dist_triangle (q' i) (q' j) (p j)]
  obtain ⟨w,_,hcap,hw⟩ := ChainOler.bound hg bg sep
  rw [hl,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hw
  refine hw.trans (hm w _ ?_)
  intro i j hi hj hn
  apply (hcap i j hn).trans
  rw [he _ hi,he _ hj]
  unfold p weight
  rw [dist_smul₀,Real.norm_of_nonneg hs0.le]
  apply le_of_eq
  simp only [det2,PiLp.smul_apply,smul_eq_mul]
  ring

#print axioms scaled_bound

/-- Polygonal bound from a covering chain with uninserted points. A point
on a shared or exterior edge is allowed. -/
theorem filled_bound {S : Finset (Fin m)}
    (hp : Positive q F) (hb : Matches F B) (hu : unused S F)
    (hc : ∀ i ∈ S, covered q F (q i)) (hs : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hm : supported S B) (hB : Continuous B) :
    ((F.length : ℝ) + 2*S.card)/2 ≤ B (weight q 1) := by
  have hw : Continuous (weight q) := by
    unfold weight
    fun_prop
  have hf : Tendsto (B ∘ weight q) (𝓝[>] 1) (𝓝 (B (weight q 1))) :=
    (hB.comp hw).continuousWithinAt.tendsto
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact scaled_bound hp hb hu hc hs hm hs'

#print axioms filled_bound

end FanPacking
