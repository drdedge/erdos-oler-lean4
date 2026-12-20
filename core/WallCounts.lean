import FanPacking
import HexagonOler
import DelaunayBoundary

/-! Lemma 2.4. Replace a single side by its wall. The fan from the
opposite corner covers all remaining points. The resulting polygonal
estimate controls the wall loss directly. -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
noncomputable section
open OlerProof ChainOler FanPacking
namespace Normalized
variable {m n k : ℕ} {L : ℝ}

def vec (P : Normalized m L) (i : Fin m) : P2 := !₂[P.x i,P.y i]

theorem vec_sep (P : Normalized m L) (i j : Fin m) (h : i ≠ j) :
    1 ≤ dist (P.vec i) (P.vec j) := by
  rw [plane_dist]
  exact Real.one_le_sqrt.mpr (P.sep i j h)

#print axioms vec_sep

local notation "r" => Real.sqrt 3

theorem width_ge (P : Normalized m L) : 1 ≤ L := by
  obtain ⟨a,ha,ua⟩ := P.left
  obtain ⟨b,hb,ub⟩ := P.right
  have hne : a ≠ b := by
    intro h
    rw [h,hb] at ha
    exact P.pos.ne' ha
  have h := P.sep a b hne
  rw [ha,hb,ua,ub] at h
  nlinarith only [h,P.pos]

#print axioms width_ge

theorem top_high (P : Normalized m L) (t : Fin m) (ht : P.y t = r*L/2) :
    1/2 < P.y t := by
  have hr : 1 < r := by nlinarith only [Rhombus.radical,Rhombus.positive]
  linarith only [ht,mul_lt_mul_of_pos_right hr P.pos,P.width_ge]

#print axioms top_high

theorem side_formula (P : Normalized m L) (a b c : Fin m) :
    side (P.vec a) (P.vec b) (P.vec c) =
      (P.x b-P.x a)*(P.y c-P.y a) - (P.y b-P.y a)*(P.x c-P.x a) := rfl

#print axioms side_formula

theorem high_in_sector {A B T X : P2} (ha : A 1 < 1/2) (hb : B 1 < 1/2)
    (ht : 1/2 < T 1) (hx : 1/2 ≤ X 1)
    (ho : 0 < side A B T) (hl : 0 ≤ side T A X) (hr : side T B X ≤ 0) :
    FanPacking.inside A B T X := by
  have hu : 0 ≤ side B T X := by rw [FanPacking.reverse]; exact neg_nonneg.mpr hr
  have he : (X 1-1/2)*side A B T = (A 1-1/2)*side B T X +
      (B 1-1/2)*side T A X + (T 1-1/2)*side A B X := by
    simp only [side,det2,PiLp.sub_apply]; ring
  refine ⟨?_,hu,hl⟩
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ht)
  linarith only [he,mul_nonneg (sub_nonneg.mpr hx) ho.le,
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) hu,
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le) hl]

#print axioms high_in_sector

theorem sign_change (f : Fin (n+1) → ℝ) (hn : 0 < n) (hl : 0 ≤ f 0)
    (hr : f (Fin.last n) ≤ 0) :
    ∃ i : Fin n, 0 ≤ f i.castSucc ∧ f i.succ ≤ 0 := by
  by_contra! h
  have hpos (i : Fin (n+1)) : 0 ≤ f i := by
    induction i using Fin.induction with
    | zero => exact hl
    | succ j ih => exact (h j ih).le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact hr.not_gt (h (Fin.last n) (hpos _))

#print axioms sign_change

namespace Wall

variable {P : Normalized m L} (W : P.Wall n)

def fan (t : Fin m) : List (Tri m) :=
  (List.finRange n).map (fun i => (W.site i.castSucc,W.site i.succ,t))

theorem fan_positive (t : Fin m) (hx : P.x t = L/2) (hy : P.y t = r*L/2)
    (i : Fin n) : 0 < side (P.vec (W.site i.castSucc)) (P.vec (W.site i.succ)) (P.vec t) := by
  let a := W.site i.castSucc
  let b := W.site i.succ
  have ha : P.y a < 1/2 := W.low _
  have hb : P.y b < 1/2 := W.low _
  have hz : |P.y b - P.y a| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [(P.inside b).1],by linarith [(P.inside a).1]⟩
  have hu : |P.x t - P.x a| ≤ L/2 := by
    obtain ⟨h₁,h₂⟩ := P.x_bounds a
    exact abs_le.mpr ⟨by linarith only [hx,h₂],by linarith only [hx,h₁]⟩
  have hprod : (P.y b-P.y a)*(P.x t-P.x a) ≤ 1/2 * (L/2) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul hz hu (abs_nonneg _) (by norm_num)
  have hgap : r/2 < P.x b - P.x a := W.gap_gt i
  have hv := mul_lt_mul_of_pos_right hgap (sub_pos.mpr (ha.trans (P.top_high t hy)))
  have hbase : L/4 < r/2 * (P.y t-P.y a) := by
    rw [hy]
    have he : r*r*L = 3*L := by rw [← sq,Rhombus.radical]
    have hr : r < 2 := by nlinarith only [Rhombus.radical]
    nlinarith only [he,hr,P.width_ge,mul_lt_mul_of_pos_left ha Rhombus.positive]
  rw [side_formula]
  change 0 < (P.x b-P.x a)*(P.y t-P.y a) - (P.y b-P.y a)*(P.x t-P.x a)
  linarith only [hbase,hv,hprod]

#print axioms fan_positive

theorem fan_oriented (t : Fin m) (hx : P.x t = L/2) (hy : P.y t = r*L/2) :
    Positive P.vec (W.fan t) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact W.fan_positive t hx hy i

#print axioms fan_oriented

theorem fan_cover (t : Fin m) (hx : P.x t = L/2) (hy : P.y t = r*L/2)
    (j : Fin m) (hj : 1/2 ≤ P.y j) : covered P.vec (W.fan t) (P.vec j) := by
  obtain ⟨_,hl,hr⟩ := P.inside j
  let f (i : Fin (n+1)) := side (P.vec t) (P.vec (W.site i)) (P.vec j)
  have h₁ : 0 ≤ f 0 := by
    unfold f
    rw [side_formula,W.first_site.1,W.first_site.2,hx,hy]
    nlinarith only [mul_le_mul_of_nonneg_left hl P.pos.le]
  have h₂ : f (Fin.last n) ≤ 0 := by
    unfold f
    rw [side_formula,W.last_site.1,W.last_site.2,hx,hy]
    nlinarith only [mul_le_mul_of_nonneg_left hr P.pos.le]
  obtain ⟨i,a,b⟩ := sign_change f W.links_pos h₁ h₂
  exact ⟨(W.site i.castSucc,W.site i.succ,t), List.mem_map.mpr
    ⟨i,by simp,rfl⟩, high_in_sector (A := P.vec (W.site i.castSucc)) (B := P.vec (W.site i.succ))
      (T := P.vec t) (X := P.vec j) (W.low _) (W.low _) (P.top_high t hy) hj
        (W.fan_positive t hx hy i) a b⟩

#print axioms fan_cover


def boundary (t : Fin m) (w : Form m) : ℝ :=
  (∑ i : Fin n, w (W.site i.castSucc) (W.site i.succ)) +
    w (W.site (Fin.last n)) t + w t (W.site 0)

theorem telescoping (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f,Fin.sum_univ_castSucc f]

#print axioms telescoping

theorem matches_boundary (t : Fin m) : Matches (W.fan t) (W.boundary t) := by
  intro w hw
  rw [fan,List.map_map,← List.ofFn_eq_map,List.sum_ofFn]
  have he (i : Fin n) : around w (W.site i.castSucc,W.site i.succ,t) =
      w (W.site i.castSucc) (W.site i.succ) + (w (W.site i.succ) t - w (W.site i.castSucc) t) := by
    simp only [around]
    rw [hw t (W.site i.castSucc)]
    ring
  simp only [Function.comp_apply,he,Finset.sum_add_distrib,boundary]
  rw [hw t (W.site 0)]
  linarith only [telescoping (fun j => w (W.site j) t)]

#print axioms matches_boundary

def remaining (P : Normalized m L) (t : Fin m) :=
  (P.stripᶜ : Finset (Fin m)).erase t

theorem free (t : Fin m) (i : Fin (n+1)) : W.site i ∉ remaining P t := by
  have h := (P.mem_strip _).mpr (W.low i)
  simp [remaining,h]

#print axioms free

theorem boundary_supported (t : Fin m) (hy : P.y t = r*L/2) :
    supported (remaining P t) (W.boundary t) := by
  intro f g h
  have ht : t ∉ remaining P t := Finset.notMem_erase _ _
  have hn (i) : W.site i ≠ t := fun e => (W.low i).not_ge
    (by rw [e]; exact (P.top_high t hy).le)
  refine add_le_add (add_le_add (Finset.sum_le_sum ?_)
    (h _ _ (W.free t _) ht (hn _))) (h _ _ ht (W.free t _) (hn _).symm)
  intro i _
  exact h _ _ (W.free t _) (W.free t _)
    (fun he => (W.mono Fin.castSucc_lt_succ).ne (congrArg P.x he))

#print axioms boundary_supported

theorem boundary_bound (t : Fin m) (hx : P.x t = L/2) (hy : P.y t = r*L/2) :
    ((n : ℝ) + 2*(remaining P t).card)/2 ≤ W.boundary t (weight P.vec 1) := by
  have hu : unused (remaining P t) (W.fan t) := by
    intro u h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨W.free _ _,W.free _ _,Finset.notMem_erase _ _⟩
  have hc (i) (hi : i ∈ remaining P t) : covered P.vec (W.fan t) (P.vec i) := by
    apply W.fan_cover t hx hy
    exact le_of_not_gt fun h => Finset.mem_compl.mp (Finset.mem_of_mem_erase hi)
      ((P.mem_strip i).mpr h)
  have hb : Continuous (W.boundary t) := by unfold boundary; fun_prop
  have hh := filled_bound (W.fan_oriented t hx hy) (W.matches_boundary t) hu hc
    P.vec_sep (W.boundary_supported t hy) hb
  simpa only [fan,List.length_map,List.length_finRange] using hh

#print axioms boundary_bound

include W in
theorem site_card : P.strip.card = n+1 := by
  have h : Finset.univ.image W.site = P.strip := by
    ext j
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (P.mem_strip _).mpr (W.low i)
    · intro h
      obtain ⟨i,hi⟩ := W.all j ((P.mem_strip _).mp h)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hi : Function.Injective W.site := fun i j he => W.mono.injective (congrArg P.x he)
  rw [← h,Finset.card_image_of_injective _ hi,Finset.card_fin]

#print axioms site_card

theorem link_value (i : Fin n) :
    weight P.vec 1 (W.site i.castSucc) (W.site i.succ) =
      (P.x (W.site i.succ) * P.y (W.site i.succ) / r -
        P.x (W.site i.castSucc) * P.y (W.site i.castSucc) / r) -
      W.loss i + (W.gap i - 1)/2 := by
  have hd : dist (P.vec (W.site i.castSucc)) (P.vec (W.site i.succ)) = W.length i := by
    rw [dist_comm,plane_dist]
    rfl
  unfold weight
  rw [hd]
  simp only [det2,vec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,loss,gap]
  ring

#print axioms link_value

theorem links_sum :
    (∑ i : Fin n, weight P.vec 1 (W.site i.castSucc) (W.site i.succ)) =
      -(∑ i, W.loss i) + (L - n)/2 := by
  simp only [W.link_value,Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_sub_distrib (f := W.gap),W.gap_sum]
  have h := telescoping (fun i => P.x (W.site i) * P.y (W.site i) / r)
  rw [W.first_site.2,W.last_site.2] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [h]
  simp

#print axioms links_sum


theorem boundary_value (t : Fin m) (hx : P.x t = L/2) (hy : P.y t = r*L/2) :
    W.boundary t (weight P.vec 1) = -(∑ i, W.loss i) + (L - n)/2 + L^2/2 + L - 1 := by
  have htop : dist (P.vec (W.site (Fin.last n))) (P.vec t) = L := by
    rw [plane_dist]
    change Real.sqrt ((P.x (W.site (Fin.last n))-P.x t)^2 +
      (P.y (W.site (Fin.last n))-P.y t)^2) = L
    rw [W.last_site.1,W.last_site.2,hx,hy]
    have he : (L-L/2)^2 + (0-r*L/2)^2 = L^2 := by
      linear_combination L^2/4 * Rhombus.radical
    rw [he,Real.sqrt_sq P.pos.le]
  have hleft : dist (P.vec t) (P.vec (W.site 0)) = L := by
    rw [plane_dist]
    change Real.sqrt ((P.x t-P.x (W.site 0))^2 + (P.y t-P.y (W.site 0))^2) = L
    rw [W.first_site.1,W.first_site.2,hx,hy]
    have he : (L/2-0)^2 + (r*L/2-0)^2 = L^2 := by
      linear_combination L^2/4 * Rhombus.radical
    rw [he,Real.sqrt_sq P.pos.le]
  rw [boundary,W.links_sum]
  simp only [weight,htop,hleft]
  simp only [det2,vec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    W.first_site.1,W.first_site.2,W.last_site.1,W.last_site.2,hx,hy]
  have hr := Rhombus.positive.ne'
  field_simp
  ring

#print axioms boundary_value

/-- Oler's polygonal estimate with just this side replaced by its chain.
No count assumption or Delaunay hypothesis is needed. -/
theorem budget : 2 * (m : ℝ) + 2 * (∑ i, W.loss i) ≤ L^2 + 3*L + 2 := by
  obtain ⟨t,hx,hy⟩ := P.top
  have h := W.boundary_bound t hx hy
  rw [W.boundary_value t hx hy] at h
  have ht : t ∈ (P.stripᶜ : Finset (Fin m)) :=
    Finset.mem_compl.mpr (fun e => (P.top_high t hy).not_ge ((P.mem_strip _).mp e).le)
  have hc : (remaining P t).card + 1 + (n+1) = m := by
    unfold remaining
    rw [Finset.card_erase_add_one ht, ← W.site_card, Finset.card_compl_add_card,
      Fintype.card_fin]
  have hc' : ((remaining P t).card : ℝ) + 1 + ((n : ℝ) + 1) = m := by exact_mod_cast hc
  linarith only [h,hc']

#print axioms budget

theorem loss_lt (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    (∑ i, W.loss i) < 1 := by
  have hn : 2*(m : ℝ)+2 = (k : ℝ)^2+k := by exact_mod_cast Rhombus.two_count hk hm
  have ht : L^2 + 3*L + 2 < (k : ℝ)^2+k := by nlinarith only [P.pos,hL]
  linarith only [W.budget,hn,ht]

#print axioms loss_lt

end Wall

variable (P : Normalized m L)

theorem count_bounds (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    k ≤ P.strip.card + 1 ∧ P.strip.card ≤ k := by
  obtain ⟨n,hc,⟨W⟩⟩ := P.exists_wall
  exact ⟨Rhombus.strip_lower P hk hm hL, hc.le.trans (W.count_le (W.loss_lt hk hm hL) hL)⟩

#print axioms count_bounds

theorem far_strip : P.tilt.reverse.tilt.strip = P.reverse.tilt.strip := by
  ext i
  rw [mem_strip,mem_strip]
  have he : P.tilt.reverse.tilt.y i = P.reverse.tilt.y i := by
    change (r * (L - (P.x i + r*P.y i)/2) - (r*P.x i-P.y i)/2)/2 =
      (r*(L-P.x i) - P.y i)/2
    linear_combination -(P.y i)/4 * Rhombus.radical
  rw [he]

#print axioms far_strip

def Full (P : Normalized m L) (k : ℕ) : Prop :=
  P.strip.card = k ∧ P.tilt.strip.card = k ∧ P.reverse.tilt.strip.card = k

/-- Lemma 2.4 in the indexing of R3. Exactly one of the four displayed
count patterns occurs. -/
theorem counts (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    Full P k ∨
    (P.strip.card + 1 = k ∧ P.tilt.strip.card = k ∧ P.reverse.tilt.strip.card = k) ∨
    (P.strip.card = k ∧ P.tilt.strip.card + 1 = k ∧ P.reverse.tilt.strip.card = k) ∨
    (P.strip.card = k ∧ P.tilt.strip.card = k ∧ P.reverse.tilt.strip.card + 1 = k) := by
  have a := P.count_bounds hk hm hL
  have b := P.tilt.count_bounds hk hm hL
  have c := P.reverse.tilt.count_bounds hk hm hL
  have ab := Hexagon.pair_count P hk hm hL
  have ac := Hexagon.pair_count P.reverse hk hm hL
  change 2*k ≤ P.strip.card + P.reverse.tilt.strip.card + 1 at ac
  have bc := Hexagon.pair_count P.tilt.reverse hk hm hL
  rw [P.far_strip] at bc
  change 2*k ≤ P.tilt.strip.card + P.reverse.tilt.strip.card + 1 at bc
  unfold Full
  omega

#print axioms counts

theorem outside_count (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1)
    (hc : P.strip.card + 1 = k) (right : Bool) :
    (P.outsideWall right).strip.card = k := by
  have h := P.counts hk hm hL
  unfold Full at h
  cases right <;> simp only [outsideWall,Bool.false_eq_true,ite_false,ite_true] <;> omega

#print axioms outside_count

/-- The whole triangle or a reflection across the uniquely short list. -/
theorem select_container (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    P.Full k ∨ ∃ Q, WallFrame P Q ∧ Q.strip.card + 1 = k ∧
      Fintype.card Q.Copies + 1 = k^2 ∧ ∀ b, (Q.outsideWall b).strip.card = k := by
  have chooseQ (Q) (f : WallFrame P Q) (h : Q.strip.card + 1 = k) :
      ∃ Q, WallFrame P Q ∧ Q.strip.card + 1 = k ∧
        Fintype.card Q.Copies + 1 = k^2 ∧ ∀ b, (Q.outsideWall b).strip.card = k :=
    ⟨Q,f,h,Q.square_count hk hm h,Q.outside_count hk hm hL h⟩
  rcases P.counts hk hm hL with h|h|h|h
  · exact .inl h
  · exact .inr (chooseQ P (.inl rfl) h.1)
  · exact .inr (chooseQ P.tilt (.inr (.inl rfl)) h.2.1)
  · exact .inr (chooseQ P.reverse.tilt (.inr (.inr rfl)) h.2.2)

#print axioms select_container

theorem Full.frame {P Q : Normalized m L} (hf : P.Full k) (f : WallFrame P Q) :
    Q.strip.card = k := by
  rcases f with rfl|rfl|rfl
  · exact hf.1
  · exact hf.2.1
  · exact hf.2.2

#print axioms Full.frame

theorem Wall.width {P : Normalized m L} (W : P.Wall n) (hc : P.strip.card = k)
    (hL : L < (k : ℝ)-1) : L < n := by
  rw [← hc,W.site_card,Nat.cast_add,Nat.cast_one] at hL
  linarith

#print axioms Wall.width

open ErdosOlerCore.Delaunay

theorem forced_triangle {P Q : Normalized m L} (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hf : P.Full k) (f : WallFrame P Q) (W : Q.Wall n)
    {G : Finset Face} (T : EmptyCover (Set.range P.coord) G) (i : Fin n) :
    ds (P.coord (W.site i.castSucc)) (P.coord (W.site i.succ)) < 3 ∧
      ∃ g ∈ G, P.coord (W.site i.castSucc) ∈ g.vertices ∧
        P.coord (W.site i.succ) ∈ g.vertices :=
  f.links W (W.loss_lt hk hm hL) (W.width (hf.frame f) hL) T i

#print axioms forced_triangle

theorem forced_rhombus (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hc : P.strip.card + 1 = k) (right below : Bool)
    (W : (P.outsideWall right).Wall n)
    {G : Finset Face} (T : EmptyCover (Set.range P.copyCoord) G) (i : Fin n) :
    ds (P.copyCoord (P.outerSite below (W.site i.castSucc)))
      (P.copyCoord (P.outerSite below (W.site i.succ))) < 3 ∧
    ∃ f ∈ G, P.copyCoord (P.outerSite below (W.site i.castSucc)) ∈ f.vertices ∧
      P.copyCoord (P.outerSite below (W.site i.succ)) ∈ f.vertices :=
  P.rhombus_links right below W (W.loss_lt hk hm hL)
    (W.width (P.outside_count hk hm hL hc right) hL) T i

#print axioms forced_rhombus

namespace Wall

end Wall
end Normalized
end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
