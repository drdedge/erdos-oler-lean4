import RhombusOler

/-!
# Two boundary lists in an equilateral packing

The six-sector argument of Lemma 2.4 in Wang, Yue and Zeng,
arXiv:2612.21789v1. First bound the area and perimeter of the convex
hull by the variations of the three side-normal projections. Then
represent the six sectors by permutations of three coordinates.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open OlerProof PolygonOler
noncomputable section

local notation "r" => Real.sqrt 3

def InHexagon (L x y : ℝ) : Prop :=
  |r*x + y| ≤ r*L ∧ |r*x - y| ≤ r*L ∧ |y| ≤ r*L/2

namespace Hexagon

open Rhombus (radical positive u v unit_u unit_v projection_sum project_error)

def w : P2 := !₂[0,1]

theorem unit_w : normSq2 w = 1 := by
  change (0 : ℝ)^2 + (1 : ℝ)^2 = 1
  norm_num

#print axioms unit_w

theorem project_diff (z : P2) : dot2 z w = dot2 z u - dot2 z v := by
  change z 0 * 0 + z 1 * 1 =
    z 0 * (r/2) + z 1 * (1/2) - (z 0 * (r/2) + z 1 * (-1/2))
  ring

#print axioms project_diff

def variation (z : P2) := |dot2 z u| + |dot2 z v| + |dot2 z w|

theorem norm_estimate (a b : ℝ) :
    4 * (a^2 + b^2 - a*b) ≤ (|a| + |b| + |a-b|)^2 := by
  have hu : |a| ≤ |b| + |a-b| := by simpa using abs_add_le b (a-b)
  have hv : |b| ≤ |a| + |a-b| := by
    simpa [abs_sub_comm b a] using abs_add_le a (b-a)
  have hw := abs_sub a b
  nlinarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg a),
    mul_le_mul_of_nonneg_left hv (abs_nonneg b),
    mul_le_mul_of_nonneg_left hw (abs_nonneg (a-b)),sq_abs a,sq_abs b,sq_abs (a-b)]

#print axioms norm_estimate

theorem distance_estimate (p q : P2) : r * dist p q ≤ variation (q-p) := by
  let z := q-p
  have he : 3 * dist p q ^ 2 =
      4 * (dot2 z u ^ 2 + dot2 z v ^ 2 - dot2 z u * dot2 z v) := by
    rw [dist_comm,← normSq2_sub_eq_dist_sq]
    change 3 * (z 0 ^ 2 + z 1 ^ 2) =
      4 * ((z 0 * (r/2) + z 1 * (1/2))^2 + (z 0 * (r/2) + z 1 * (-1/2))^2 -
        (z 0 * (r/2) + z 1 * (1/2)) * (z 0 * (r/2) + z 1 * (-1/2)))
    linear_combination -(z 0)^2 * radical
  apply le_of_sq_le_sq _ (by unfold variation; positivity)
  rw [mul_pow,radical,he,variation,project_diff]
  exact norm_estimate _ _

#print axioms distance_estimate

theorem support_estimate {R x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hz : |x-y| ≤ R) (a b : ℝ) :
    2 * (y*a - x*b) ≤ R * (|a| + |b| + |a-b|) := by
  have bound {s : ℝ} (h : |s| ≤ R) (t : ℝ) : -R * |t| ≤ s*t ∧ s*t ≤ R * |t| := by
    rw [neg_mul]
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h₁ : y*a - x*b ≤ R*(|a| + |b|) := by
    linarith only [(bound hy a).2, (bound hx b).1]
  have h₂ : y*a - x*b ≤ R*(|a| + |a-b|) := by
    linarith only [(bound hx (a-b)).2, (bound hz a).1]
  have h₃ : y*a - x*b ≤ R*(|b| + |a-b|) := by
    linarith only [(bound hy (a-b)).2, (bound hz b).1]
  have h : |a-b| = |a| + |b| ∨ |b| = |a| + |a-b| ∨ |a| = |b| + |a-b| := by
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> first | left; linarith | right; left; linarith | right; right; linarith
  rcases h with h|h|h
  · rw [h]; linarith only [h₁]
  · rw [h]; linarith only [h₂]
  · rw [h]; linarith only [h₃]

#print axioms support_estimate

def Box (p : P2) (R : ℝ) : Prop :=
  |dot2 p u| ≤ R ∧ |dot2 p v| ≤ R ∧ |dot2 p w| ≤ R

theorem cross_estimate (p q : P2) {R : ℝ} (h : Box p R) :
    r * crossO 0 p q ≤ R * variation (q-p) := by
  have he : r * crossO 0 p q =
      2 * (dot2 p v * dot2 (q-p) u - dot2 p u * dot2 (q-p) v) := by
    simp only [crossO,det2,sub_zero,dot2,u,v,PiLp.sub_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  rw [he, variation, project_diff]
  obtain ⟨a,b,c⟩ := h
  rw [project_diff] at c
  exact support_estimate a b c _ _

#print axioms cross_estimate

variable {m : ℕ} {p : Fin m → P2} {B : Finset (Fin m × Fin m)}

theorem hull_estimate (h : Hull p B) {S : ℝ} (hs : 0 ≤ S)
    (hp : ∀ i, Box (p i) (r*S/2))
    (hb : (m : ℝ) ≤ 1 + (1/r) * ∑ e ∈ B, crossO 0 (p e.1) (p e.2) +
      (∑ e ∈ B, dist (p e.1) (p e.2))/2) :
    (m : ℝ) ≤ 3*S^2 + 3*S + 1 := by
  have hr := positive
  have hn : 0 ≤ r*S/2 := by positivity
  have ht : ∑ e ∈ B, variation (p e.2 - p e.1) ≤ 6*r*S := by
    unfold variation
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith only [projection_sum h 0 u unit_u hn (fun i => by rw [sub_zero]; exact (hp i).1),
      projection_sum h 0 v unit_v hn (fun i => by rw [sub_zero]; exact (hp i).2.1),
      projection_sum h 0 w unit_w hn (fun i => by rw [sub_zero]; exact (hp i).2.2)]
  have hd : ∑ e ∈ B, dist (p e.1) (p e.2) ≤ 6*S := by
    have h₁ := Finset.sum_le_sum (s := B) (fun e _ => distance_estimate (p e.1) (p e.2))
    rw [← Finset.mul_sum] at h₁
    apply le_of_mul_le_mul_left _ hr
    linarith only [h₁,ht]
  have ha : (1/r) * ∑ e ∈ B, crossO 0 (p e.1) (p e.2) ≤ 3*S^2 := by
    have h₂ := Finset.sum_le_sum (s := B) (fun e _ => cross_estimate (p e.1) (p e.2) (hp e.1))
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h₂
    rw [one_div,inv_mul_le_iff₀ hr]
    apply le_of_mul_le_mul_left _ hr
    linarith only [h₂,mul_le_mul_of_nonneg_left ht hn]
  linarith only [hb,ha,hd]

#print axioms hull_estimate

theorem project_box (z : P2) {L : ℝ} (hz : InHexagon L (z 0) (z 1)) :
    Box z (r*L/2) := by
  obtain ⟨a,b,c⟩ := hz
  have hu : dot2 z u = (r*z 0+z 1)/2 := by
    change z 0 * (r/2) + z 1 * (1/2) = _; ring
  have hv : dot2 z v = (r*z 0-z 1)/2 := by
    change z 0 * (r/2) + z 1 * (-1/2) = _; ring
  have hw : dot2 z w = z 1 := by rw [project_diff,hu,hv]; ring
  unfold Box
  rw [hu,hv,hw,abs_div,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨by linarith,by linarith,c⟩

#print axioms project_box

theorem perturb {δ L : ℝ} (hd : 0 < δ) (z b a : P2) (hw : normSq2 b = 1)
    (hz : |dot2 z b| ≤ r*L/2) (ha : ‖a - (1+2*δ) • z‖ ≤ δ) :
    |dot2 a b| ≤ r*((1+2*δ)*L+2*δ)/2 := by
  have hh := (project_error _ b hw).trans ha
  have he : dot2 (a - (1+2*δ) • z) b = dot2 a b - (1+2*δ)*dot2 z b := by
    simp only [dot2,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [he] at hh
  have hsc : 0 ≤ 1+2*δ := by positivity
  have hr : 1 ≤ r := by nlinarith only [radical,positive]
  have h₁ : |(1+2*δ)*dot2 z b| ≤ (1+2*δ)*(r*L/2) := by
    rw [abs_mul,abs_of_nonneg hsc]
    exact mul_le_mul_of_nonneg_left hz hsc
  have h₂ := abs_sub_le (dot2 a b) ((1+2*δ)*dot2 z b) 0
  rw [sub_zero,sub_zero] at h₂
  linarith only [h₁, h₂, hh, mul_le_mul_of_nonneg_right hr hd.le]

#print axioms perturb

open Filter Topology

/-- Oler's convex packing bound in the regular hexagon of side L. -/
theorem oler {L : ℝ} (hL : 0 ≤ L) (hm : 3 ≤ m)
    (hi : ∀ i, InHexagon L (p i 0) (p i 1))
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    (m : ℝ) ≤ 3*L^2 + 3*L + 1 := by
  let f (δ : ℝ) := 3*((1+2*δ)*L+2*δ)^2 + 3*((1+2*δ)*L+2*δ) + 1
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (3*L^2+3*L+1)) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  obtain ⟨q,E,hE,hq,hb⟩ := nearby_hull hm hs hd
  apply hull_estimate hE (S := (1+2*δ)*L+2*δ) (by positivity) _ (hb 0)
  intro i
  obtain ⟨j,hj⟩ := hq i
  obtain ⟨a,b,c⟩ := project_box _ (hi j)
  exact ⟨perturb hd _ u _ unit_u a hj, perturb hd _ v _ unit_v b hj,
    perturb hd _ w _ unit_w c hj⟩

#print axioms oler

theorem oler_finite {ι : Type} [Fintype ι] {L : ℝ} (hL : 0 ≤ L)
    (hm : 3 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hi : ∀ i, InHexagon L (x i) (y i))
    (hs : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) :
    (Fintype.card ι : ℝ) ≤ 3*L^2 + 3*L + 1 := by
  let f := (Fintype.equivFin ι).symm
  let q (i : Fin (Fintype.card ι)) : P2 := !₂[x (f i),y (f i)]
  refine oler (p := q) hL hm (fun i => hi (f i)) ?_
  intro i j hij
  rw [plane_dist]
  exact Real.one_le_sqrt.mpr (hs _ _ (f.injective.ne hij))

#print axioms oler_finite

/-! ## Folding the six sectors -/

abbrev Triple := Fin 3 → ℝ
abbrev Perm := Equiv.Perm (Fin 3)

def coordinates (x y : ℝ) : Triple := ![r*x, (-r*x+3*y)/2, (-r*x-3*y)/2]

def first (a : Triple) := r*a 0/3
def second (a : Triple) := (a 1-a 2)/3

def energy (a b : Triple) := ∑ i, (a i - b i)^2

theorem coordinates_sum (x y : ℝ) (σ : Perm) :
    ∑ i, coordinates x y (σ i) = 0 := by
  rw [Equiv.sum_comp σ,Fin.sum_univ_three]
  simp [coordinates]
  ring

#print axioms coordinates_sum

theorem coordinates_iso (x y z t : ℝ) :
    energy (coordinates x y) (coordinates z t) =
      9/2 * ((x-z)^2 + (y-t)^2) := by
  simp [energy,Fin.sum_univ_three,coordinates]
  linear_combination (3/2)*(x-z)^2*radical

#print axioms coordinates_iso

theorem plane_iso (a b : Triple) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    energy a b = 9/2 * ((first a - first b)^2 + (second a - second b)^2) := by
  rw [Fin.sum_univ_three] at ha hb
  rw [energy, Fin.sum_univ_three]
  unfold first second
  rw [show a 2 = -(a 0+a 1) by linarith, show b 2 = -(b 0+b 1) by linarith]
  linear_combination -(a 0-b 0)^2/2 * radical

#print axioms plane_iso

/-- Folding to a common chamber cannot increase distance. -/
theorem fold (a b : Triple) (ha : Antitone a) (hb : Antitone b) (σ τ : Perm) :
    energy a b ≤ energy (a ∘ σ) (b ∘ τ) := by
  have h := (ha.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := σ.symm.trans τ)
  rw [← Equiv.sum_comp σ (fun i => a i * b (σ.symm.trans τ i))] at h
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply] at h
  have he (u v : Triple) :
      energy u v = (∑ i, u i ^ 2) - 2 * ∑ i, u i*v i + ∑ i, v i ^ 2 := by
    unfold energy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he,he]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => a i ^ 2),Equiv.sum_comp τ (fun i => b i ^ 2)]
  linarith

#print axioms fold

/-- Two different permutations move at least two coordinates. -/
theorem free_separation (a : Triple) (h : ∀ i j, i ≠ j → 3/2 ≤ |a i - a j|)
    (σ τ : Perm) (hne : σ ≠ τ) : 9/2 ≤ energy (a ∘ σ) (a ∘ τ) := by
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ τ i := by
    by_contra! he
    exact hne (Equiv.ext he)
  obtain ⟨j,hj⟩ := τ.surjective (σ i)
  have hij : i ≠ j := by rintro rfl; exact hi hj.symm
  have hnj : σ j ≠ τ j := by rw [hj]; exact σ.injective.ne hij.symm
  have hs (k : Fin 3) (hk : σ k ≠ τ k) : 9/4 ≤ (a (σ k)-a (τ k))^2 := by
    have he := h _ _ hk
    nlinarith only [he,sq_abs (a (σ k)-a (τ k))]
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => (a (σ k)-a (τ k))^2)
    (Finset.subset_univ {i,j}) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair hij] at ht
  exact le_trans (by linarith only [hs i hi,hs j hnj]) ht

#print axioms free_separation

/-- Even permutations are the rotations. Composing with one reflection
produces the remaining three sectors. -/
def turn (k : Fin 3) : Perm where
  toFun i := i+k
  invFun i := i-k
  left_inv i := by simp
  right_inv i := by simp

def flip (k : Fin 3) : Perm where
  toFun i := k-i
  invFun i := k-i
  left_inv i := by simp
  right_inv i := by simp

theorem turn_ne_flip (k l : Fin 3) : turn k ≠ flip l := by
  intro h
  have e : 0+k = l-0 := DFunLike.congr_fun h 0
  have f : 1+k = l-1 := DFunLike.congr_fun h 1
  fin_cases k <;> fin_cases l <;> revert e f <;> decide

#print axioms turn_ne_flip

theorem flip_inj : Function.Injective flip := by
  intro k l h
  have e : k-0 = l-0 := DFunLike.congr_fun h 0
  simpa using e

#print axioms flip_inj

theorem rotated_energy (a : Triple) (ha : ∑ i, a i = 0) (k l : Fin 3) (h : k ≠ l) :
    energy (a ∘ turn k) (a ∘ turn l) = 3 * energy a 0 := by
  rw [Fin.sum_univ_three] at ha
  have he : (a 0-a 1)^2+(a 1-a 2)^2+(a 2-a 0)^2 =
      3 * (a 0^2+a 1^2+a 2^2) := by
    linear_combination -(a 0+a 1+a 2)*ha
  fin_cases k <;> fin_cases l <;> try contradiction
  all_goals (norm_num [energy,Fin.sum_univ_three,turn]; linarith only [he])

#print axioms rotated_energy
variable {L : ℝ} (P : Normalized m L)

def origin : Fin m := P.left.choose

theorem origin_xy : P.x (origin P) = 0 ∧ P.y (origin P) = 0 := P.left.choose_spec

#print axioms origin_xy

def freeSites := (P.strip ∪ P.tilt.strip)ᶜ

theorem free_high (i : ↥(freeSites P)) : 1/2 ≤ P.y i ∧ 1/2 ≤ P.tilt.y i := by
  have h := i.property
  simp only [freeSites,Finset.mem_compl,Finset.mem_union,Normalized.mem_strip,
    not_or,not_lt] at h
  exact h

#print axioms free_high

theorem free_ne_origin (i : ↥(freeSites P)) : i.val ≠ origin P := by
  have h := (free_high P i).1
  intro e
  rw [e,(origin_xy P).2] at h
  norm_num at h

#print axioms free_ne_origin

theorem inter_eq : P.strip ∩ P.tilt.strip = {origin P} := by
  ext i
  rw [Finset.mem_inter,Finset.mem_singleton,P.mem_strip,P.tilt.mem_strip]
  obtain ⟨hx,hy⟩ := origin_xy P
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨hx',hy'⟩ := P.strip_intersection i h k
    by_contra he
    have hd := P.sep i (origin P) he
    rw [hx',hy',hx,hy] at hd
    norm_num at hd
  · rintro rfl
    change P.y (origin P) < 1/2 ∧ (r*P.x (origin P)-P.y (origin P))/2 < 1/2
    rw [hx,hy]
    norm_num

#print axioms inter_eq

/-- The origin is retained once. Other sites are retained in three
rotated sectors. Sites away from both walls also use the reflected sectors. -/
abbrev Copies := Option ((Fin 3 × ↥(Finset.univ.erase (origin P))) ⊕
    (Fin 3 × ↥(freeSites P)))

def site : Copies P → Fin m
  | none => origin P
  | some (.inl (_, i)) => i.val
  | some (.inr (_, i)) => i.val

def sector : Copies P → Perm
  | none => Equiv.refl _
  | some (.inl (k, _)) => turn k
  | some (.inr (k, _)) => flip k

theorem copies_card :
    Fintype.card (Copies P) + 3*(P.strip.card + P.tilt.strip.card) = 6*m+1 := by
  have hh := Finset.card_union_add_card_inter P.strip P.tilt.strip
  rw [inter_eq P,Finset.card_singleton] at hh
  have hl : (P.strip ∪ P.tilt.strip).card ≤ m := by
    simpa using Finset.card_le_univ (P.strip ∪ P.tilt.strip)
  have hm := (origin P).isLt
  unfold Copies
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    freeSites, Finset.card_compl, Fintype.card_fin]
  omega

#print axioms copies_card

def localPoint (i : Fin m) := coordinates (P.x i) (P.y i)
def placed (i : Copies P) : Triple := localPoint P (site P i) ∘ sector P i

theorem ordered (i : Fin m) : Antitone (localPoint P i) := by
  obtain ⟨a,b,_⟩ := P.inside i
  intro j k hjk
  fin_cases j <;> fin_cases k <;> norm_num at hjk <;> norm_num [localPoint,coordinates] <;>
    linarith only [a,b]

#print axioms ordered

theorem width (i : Fin m) (a b : Fin 3) :
    |localPoint P i a - localPoint P i b| ≤ 3*r*L/2 := by
  have he : localPoint P i 0 - localPoint P i 2 ≤ 3*r*L/2 := by
    change r*P.x i - (-r*P.x i-3*P.y i)/2 ≤ _
    linarith only [(P.inside i).2.2]
  have ha := ordered P i (Fin.zero_le a)
  have hb := ordered P i (Fin.zero_le b)
  have hc : localPoint P i 2 ≤ localPoint P i a := ordered P i (Fin.le_last a)
  have hd : localPoint P i 2 ≤ localPoint P i b := ordered P i (Fin.le_last b)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms width

theorem free_gap (i : ↥(freeSites P)) (a b : Fin 3) (h : a ≠ b) :
    3/2 ≤ |localPoint P i a - localPoint P i b| := by
  obtain ⟨h₁,h₂⟩ := free_high P i
  change 1/2 ≤ (r*P.x i-P.y i)/2 at h₂
  apply le_abs.mpr
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals
    simp [localPoint,coordinates]
    first | left; linarith only [h₁,h₂] | right; linarith only [h₁,h₂]

#print axioms free_gap

theorem placed_sum (i : Copies P) : ∑ j, placed P i j = 0 :=
  coordinates_sum _ _ _

#print axioms placed_sum

theorem placed_inside (i : Copies P) :
    InHexagon L (first (placed P i)) (second (placed P i)) := by
  let a := placed P i
  have hw (j k : Fin 3) : |a j - a k| ≤ 3*r*L/2 :=
    width P _ (sector P i j) (sector P i k)
  have hs : a 0+a 1+a 2 = 0 := by rw [← Fin.sum_univ_three]; exact placed_sum P i
  have h₁ : r*first a = a 0 := by unfold first; linear_combination a 0/3*radical
  change |r*first a + second a| ≤ _ ∧ |r*first a - second a| ≤ _ ∧ |second a| ≤ _
  rw [h₁,second]
  obtain ⟨l₁,u₁⟩ := abs_le.mp (hw 0 2)
  obtain ⟨l₂,u₂⟩ := abs_le.mp (hw 0 1)
  obtain ⟨l₃,u₃⟩ := abs_le.mp (hw 1 2)
  simp only [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms placed_inside
theorem away (i : Fin m) (h : i ≠ origin P) : 9/2 ≤ energy (localPoint P i) 0 := by
  have hx := P.sep i (origin P) h
  rw [(origin_xy P).1,(origin_xy P).2] at hx
  have hz : coordinates 0 0 = 0 := by
    funext j
    fin_cases j <;> simp [coordinates]
  unfold localPoint
  rw [← hz,coordinates_iso]
  linarith only [hx]

#print axioms away

theorem same_site (i j : Copies P) (hne : i ≠ j) (hs : site P i = site P j) :
    9/2 ≤ energy (placed P i) (placed P j) := by
  unfold placed
  rw [← hs]
  rcases i with _ | (⟨k,a⟩ | ⟨k,a⟩) <;> rcases j with _ | (⟨l,b⟩ | ⟨l,b⟩)
  · exact (hne rfl).elim
  · exact ((Finset.mem_erase.mp b.property).1 hs.symm).elim
  · exact (free_ne_origin P b hs.symm).elim
  · exact ((Finset.mem_erase.mp a.property).1 hs).elim
  · have he : a = b := Subtype.ext hs
    subst b
    have hkl : k ≠ l := by rintro rfl; exact hne rfl
    have hsum : ∑ j, localPoint P a.val j = 0 :=
      coordinates_sum _ _ (Equiv.refl _)
    change 9/2 ≤ energy (localPoint P a.val ∘ turn k) (localPoint P a.val ∘ turn l)
    rw [rotated_energy _ hsum k l hkl]
    linarith only [away P a.val (Finset.mem_erase.mp a.property).1]
  · rw [hs]
    exact free_separation _ (free_gap P b) _ _ (turn_ne_flip k l)
  · exact (free_ne_origin P a hs).elim
  · exact free_separation _ (free_gap P a) _ _ (turn_ne_flip l k).symm
  · have he : a = b := Subtype.ext hs
    subst b
    have hkl : k ≠ l := by rintro rfl; exact hne rfl
    exact free_separation _ (free_gap P a) _ _ (flip_inj.ne hkl)

#print axioms same_site

theorem placed_sep (i j : Copies P) (h : i ≠ j) :
    1 ≤ (first (placed P i) - first (placed P j))^2 +
      (second (placed P i) - second (placed P j))^2 := by
  have h₁ : 9/2 ≤ energy (placed P i) (placed P j) := by
    by_cases he : site P i = site P j
    · exact same_site P i j h he
    apply le_trans _ (fold _ _ (ordered P _) (ordered P _) (sector P i) (sector P j))
    unfold localPoint
    rw [coordinates_iso]
    linarith only [P.sep _ _ he]
  rw [plane_iso _ _ (placed_sum P i) (placed_sum P j)] at h₁
  linarith only [h₁]

#print axioms placed_sep

theorem hexagon_bound (hm : 3 ≤ m) :
    (Fintype.card (Copies P) : ℝ) ≤ 3*L^2+3*L+1 := by
  have h : 3 ≤ Fintype.card (Copies P) := by
    have hh := Finset.card_union_add_card_inter P.strip P.tilt.strip
    rw [inter_eq P,Finset.card_singleton] at hh
    have hl : (P.strip ∪ P.tilt.strip).card ≤ m := by
      simpa using Finset.card_le_univ (P.strip ∪ P.tilt.strip)
    have hc := copies_card P
    omega
  exact oler_finite P.pos.le h (first ∘ placed P) (second ∘ placed P)
    (placed_inside P) (placed_sep P)

#print axioms hexagon_bound

/-- With the triangular-number indexing of the reduction, the two lists
through a corner contain at least 2k−1 sites counted with multiplicity. -/
theorem pair_count {k : ℕ} (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) : 2*k ≤ P.strip.card + P.tilt.strip.card + 1 := by
  have h := Rhombus.two_count hk hm
  have hsq : 16 ≤ k^2 := by nlinarith
  have hb := hexagon_bound P (by omega)
  have hstrict : (Fintype.card (Copies P) : ℝ) + 3*k < 3*(k : ℝ)^2 + 1 := by
    nlinarith only [hb,P.pos,hL]
  have hn : Fintype.card (Copies P) + 3*k < 3*k^2 + 1 := by exact_mod_cast hstrict
  have hc := copies_card P
  omega

#print axioms pair_count

end Hexagon
end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
