import Oler

/-! A polygonal estimate for positive formal sums of triangles.

Use the local Folkman–Graham estimate and flip identity from OlerProof.
Minimize the sum of lifted volumes over lists of fixed length with the
same signed boundary. Repeated faces are allowed. This keeps the flip
argument valid without general position or a topological disk hypothesis. -/

open OlerProof
noncomputable section
namespace ChainOler

variable {m : ℕ}
abbrev Form (m : ℕ) := Fin m → Fin m → ℝ

def Skew (d : Form m) := ∀ i j, d i j = -d j i

def around (d : Form m) (t : Tri m) :=
  d t.1 t.2.1 + d t.2.1 t.2.2 + d t.2.2 t.1

def Positive (q : Fin m → P2) (F : List (Tri m)) :=
  ∀ t ∈ F, 0 < det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1)

def Matches (F : List (Tri m)) (B : Form m → ℝ) :=
  ∀ d, Skew d → (F.map (around d)).sum = B d

def Optimal (q : Fin m → P2) (F : List (Tri m)) :=
  ∀ G : List (Tri m), Positive q G → G.length = F.length →
    (∀ d, Skew d → (G.map (around d)).sum = (F.map (around d)).sum) →
    (F.map (psiTri q)).sum ≤ (G.map (psiTri q)).sum

def uses (F : List (Tri m)) (a b c : Fin m) :=
  (a,b,c) ∈ F ∨ (b,c,a) ∈ F ∨ (c,a,b) ∈ F

variable {q : Fin m → P2} {F : List (Tri m)} {a b c d : Fin m}

theorem minimize {B : Form m → ℝ} (hp : Positive q F) (hb : Matches F B) :
    ∃ G, Positive q G ∧ Matches G B ∧ G.length = F.length ∧ Optimal q G := by
  classical
  let S := (List.finite_length_eq (Tri m) F.length).toFinset.filter (fun G =>
    Positive q G ∧ Matches G B)
  have iffS (G) : G ∈ S ↔ G.length = F.length ∧ Positive q G ∧ Matches G B := by
    simp [S]
  obtain ⟨G,hg,hmin⟩ := Finset.exists_min_image S (fun l => (l.map (psiTri q)).sum)
    ⟨F,(iffS F).mpr ⟨rfl,hp,hb⟩⟩
  obtain ⟨hl,hp',hb'⟩ := (iffS G).mp hg
  exact ⟨G,hp',hb',hl,fun U hu he h => hmin U ((iffS U).mpr
    ⟨he.trans hl,hu,fun w hw => (h w hw).trans (hb' w hw)⟩)⟩

#print axioms minimize

theorem uses.info (hp : Positive q F) (h : uses F a b c) :
    0 < det2 (q b - q a) (q c - q a) ∧
      ∃ t ∈ F, psiTri q t = psiTri q (a,b,c) ∧
        ∀ w : Form m, around w t = around w (a,b,c) := by
  rcases h with h|h|h
  · exact ⟨hp (a,b,c) h,(a,b,c),h,rfl,fun _ => rfl⟩
  · have H := hp (b,c,a) h
    refine ⟨?_,(b,c,a),h,?_,?_⟩
    · simp only [det2,PiLp.sub_apply] at H ⊢
      linarith only [H]
    · simp only [psiTri,triAreaPt,det2,PiLp.sub_apply]; ring
    · intro w; unfold around; ring
  · have H := hp (c,a,b) h
    refine ⟨?_,(c,a,b),h,?_,?_⟩
    · simp only [det2,PiLp.sub_apply] at H ⊢
      linarith only [H]
    · simp only [psiTri,triAreaPt,det2,PiLp.sub_apply]; ring
    · intro w; unfold around; ring

#print axioms uses.info

/-- Two occurrences in opposite directions cannot violate the local angle
test. Otherwise exchanging the diagonal decreases the lifted volume. -/
theorem optimal_pair (hp : Positive q F) (ho : Optimal q F)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) (ht : uses F a b c) (hu : uses F b a d) :
    edgeTau (q a) (q b) (q c) + edgeTau (q b) (q a) (q d) ≤ 0 := by
  obtain ⟨pt,t,ht,et,bt⟩ := ht.info hp
  obtain ⟨pu,u,hu,eu,bu⟩ := hu.info hp
  have hh : 0 ≤ cosAngle (q a) (q b) (q c) + cosAngle (q b) (q a) (q d) := by
    by_contra! hn
    obtain ⟨h₁,h₂,h₃⟩ := delaunay_flip_algebra pt pu hn
    have hne : u ≠ t := by
      intro he
      subst u
      obtain ⟨hab,hbc,hac⟩ := tri_distinct_of_det2_pos pt
      obtain ⟨_,had,hbd⟩ := tri_distinct_of_det2_pos pu
      have hid := (bu (fun i j => if i = a ∧ j = b then 1 else 0)).symm.trans
        (bt (fun i j => if i = a ∧ j = b then 1 else 0))
      simp [around, hab.symm,hac.symm,hbd.symm,had.symm] at hid
    let R := (F.erase t).erase u
    have hperm : F.Perm (t::u::R) := (List.perm_cons_erase ht).trans
      (List.Perm.cons _ (List.perm_cons_erase ((List.mem_erase_of_ne hne).mpr hu)))
    let G := (a,d,c)::(d,b,c)::R
    have hpos : Positive q G := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact h₁
      rcases List.mem_cons.mp hw with rfl|hw
      · exact h₂
      exact hp _ (hperm.mem_iff.mpr (by simp [hw]))
    have hl : G.length = F.length := hperm.length_eq.symm
    have hb (w : Form m) (hw : Skew w) :
        (G.map (around w)).sum = (F.map (around w)).sum := by
      rw [(hperm.map _).sum_eq]
      simp only [G,List.map_cons,List.sum_cons,bt,bu]
      unfold around
      linarith only [hw a b,hw d c]
    have bad := ho G hpos hl hb
    rw [(hperm.map _).sum_eq] at bad
    simp only [G,List.map_cons,List.sum_cons,et,eu] at bad
    unfold psiTri at bad
    linarith only [bad,h₃]
  have hd := sub_nonneg.mpr (hs _ _ (tri_distinct_of_det2_pos pt).1)
  unfold edgeTau
  rw [dist_comm (q b) (q a)]
  linarith only [mul_nonneg hd hh]

#print axioms optimal_pair


/-- A single antisymmetric form majorizes every angle correction in the
minimizer and is bounded on all nontrivial edges. -/
theorem prices (hp : Positive q F) (ho : Optimal q F)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) :
    ∃ w : Form m, Skew w ∧ (∀ i j, i ≠ j → w i j ≤ (dist (q i) (q j)-1)/2) ∧
      ∀ i j k, uses F i j k → edgeTau (q i) (q j) (q k) ≤ w i j := by
  classical
  let T (i j : Fin m) := (dist (q i) (q j)-1)/2
  let S (i j : Fin m) := insert (-T i j) ((Finset.univ.filter (uses F i j)).image
    (fun k => edgeTau (q i) (q j) (q k)))
  have sn (i j) : (S i j).Nonempty := Finset.insert_nonempty _ _
  let f (i j : Fin m) := (S i j).max' (sn i j)
  have lo (i j) : -T i j ≤ f i j := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hi (i j) (h : i ≠ j) : f i j ≤ T i j := by
    have hmem : f i j ∈ S i j := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hmem with h₁|h₁
    · unfold T at *
      linarith only [h₁,hs i j h]
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h₁
    have p := ((Finset.mem_filter.mp hk).2.info hp).1
    unfold T
    linarith only [he,edgeTau_le_boundary p (hs i j h)]
  have pair (i j) (h : i ≠ j) : f i j + f j i ≤ 0 := by
    have h₁ : f i j ∈ S i j := Finset.max'_mem _ _
    have h₂ : f j i ∈ S j i := Finset.max'_mem _ _
    have ht : T i j = T j i := by unfold T; rw [dist_comm]
    rcases Finset.mem_insert.mp h₁ with a|a
    · linarith only [a,ht,hi j i h.symm]
    rcases Finset.mem_insert.mp h₂ with b|b
    · linarith only [b,ht,hi i j h]
    obtain ⟨k,hk,ek⟩ := Finset.mem_image.mp a
    obtain ⟨l,hl,el⟩ := Finset.mem_image.mp b
    rw [← ek,← el]
    exact optimal_pair hp ho hs (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
  refine ⟨fun i j => (f i j - f j i)/2, fun i j => by ring, ?_, ?_⟩
  · intro i j h
    have a := lo j i
    have b := hi i j h
    unfold T at a b
    rw [dist_comm (q j)] at a
    linarith only [a,b]
  · intro i j k hk
    have hne := (tri_distinct_of_det2_pos (hk.info hp).1).1
    have hx : edgeTau (q i) (q j) (q k) ∈ S i j := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩)
    have ha : edgeTau (q i) (q j) (q k) ≤ f i j := Finset.le_max' _ _ hx
    linarith only [ha,pair i j hne]

#print axioms prices


/-- A signed edge estimate with twice the area term included. -/
theorem bound {B : Form m → ℝ} (hp : Positive q F) (hb : Matches F B)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) :
    ∃ w : Form m, Skew w ∧
      (∀ i j, i ≠ j → w i j ≤ det2 (q i) (q j) / Real.sqrt 3 + (dist (q i) (q j)-1)/2) ∧
      (F.length : ℝ)/2 ≤ B w := by
  obtain ⟨G,hg,bg,hl,ho⟩ := minimize hp hb
  obtain ⟨w,hw,hu,hτ⟩ := prices hg ho hs
  let f : Form m := fun i j => det2 (q i) (q j) / Real.sqrt 3 + w i j
  have hf : Skew f := by
    intro i j
    unfold f det2
    rw [hw i j]
    ring
  refine ⟨f,hf,fun i j h => add_le_add le_rfl (hu i j h),?_⟩
  rw [← hl,← bg f hf]
  have per (t : Tri m) (ht : t ∈ G) : 1/2 ≤ around f t := by
    obtain ⟨i,j,k⟩ := t
    have h := hg (i,j,k) ht
    change 0 < det2 (q j - q i) (q k - q i) at h
    obtain ⟨a,b,c⟩ := tri_distinct_of_det2_pos h
    have he := folkman_graham_local_ineq h (hs j k b) (hs i k c) (hs i j a)
    rw [← edgeTau_symm (q i) (q k)] at he
    have hd : det2 (q j - q i) (q k - q i) =
        det2 (q i) (q j) + det2 (q j) (q k) + det2 (q k) (q i) := by
      simp only [det2,PiLp.sub_apply]; ring
    rw [triAreaPt,hd] at he
    simp only [around,f,div_eq_mul_inv] at he ⊢
    linarith only [he,hτ i j k (.inl ht),hτ j k i (.inr (.inr ht)),hτ k i j (.inr (.inl ht))]
  clear hg bg hl ho hτ
  induction G with
  | nil => simp
  | cons t G ih =>
    have a := per t (by simp)
    have b := ih (fun u hu => per u (List.mem_cons_of_mem _ hu))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith only [a,b]

#print axioms bound

end ChainOler
