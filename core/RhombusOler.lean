import PolygonOler
import Rhombus

/-! Oler's inequality for the 60-degree rhombus.
Use the two oblique coordinates obtained by projection onto the unit
normals to the sides. Their total variations control both perimeter and area. -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open OlerProof PolygonOler
noncomputable section

namespace Rhombus

local notation "r" => Real.sqrt 3

theorem radical : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem positive : 0 < r := Real.sqrt_pos.mpr (by norm_num)

#print axioms radical
#print axioms positive

def u : P2 := !₂[r/2,1/2]
def v : P2 := !₂[r/2,-1/2]

theorem unit_u : normSq2 u = 1 := by
  change (r/2)^2 + (1/2 : ℝ)^2 = 1
  nlinarith only [radical]

theorem unit_v : normSq2 v = 1 := by
  change (r/2)^2 + (-1/2 : ℝ)^2 = 1
  nlinarith only [radical]

#print axioms unit_u
#print axioms unit_v

def variation (p : P2) := |dot2 p u| + |dot2 p v|

theorem distance_estimate (p q : P2) : r * dist p q ≤ 2 * variation (q-p) := by
  let z := q-p
  have he : 3 * dist p q ^ 2 =
      4 * (dot2 z u ^ 2 + dot2 z v ^ 2 - dot2 z u * dot2 z v) := by
    rw [dist_comm,← normSq2_sub_eq_dist_sq]
    change 3 * (z 0 ^ 2 + z 1 ^ 2) =
      4 * ((z 0 * (r/2) + z 1 * (1/2))^2 + (z 0 * (r/2) + z 1 * (-1/2))^2 -
        (z 0 * (r/2) + z 1 * (1/2)) * (z 0 * (r/2) + z 1 * (-1/2)))
    linear_combination -(z 0)^2 * radical
  apply le_of_sq_le_sq _ (by unfold variation; positivity)
  rw [mul_pow,radical,he]
  change _ ≤ (2 * (|dot2 z u| + |dot2 z v|))^2
  have hh := neg_le_abs (dot2 z u * dot2 z v)
  rw [abs_mul] at hh
  nlinarith only [hh,mul_nonneg (abs_nonneg (dot2 z u)) (abs_nonneg (dot2 z v)),
    sq_abs (dot2 z u),sq_abs (dot2 z v)]

#print axioms distance_estimate

theorem cross_estimate (o p q : P2) {R : ℝ}
    (hu : |dot2 (p-o) u| ≤ R) (hv : |dot2 (p-o) v| ≤ R) :
    r * crossO o p q ≤ 2 * R * variation (q-p) := by
  have he : r * crossO o p q = 2 *
      (dot2 (p-o) v * dot2 (q-p) u - dot2 (p-o) u * dot2 (q-p) v) := by
    simp only [crossO,det2,dot2,u,v,PiLp.sub_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  rw [he]
  have h₁ := (le_abs_self (dot2 (p-o) v * dot2 (q-p) u))
  have h₂ := neg_le_abs (dot2 (p-o) u * dot2 (q-p) v)
  rw [abs_mul] at h₁ h₂
  unfold variation
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hv (abs_nonneg (dot2 (q-p) u)),
    mul_le_mul_of_nonneg_right hu (abs_nonneg (dot2 (q-p) v))]

#print axioms cross_estimate

variable {m : ℕ} {p : Fin m → P2} {B : Finset (Fin m × Fin m)} {R : ℝ}

theorem projection_sum (h : Hull p B) (o w : P2) (hw : normSq2 w = 1)
    (hr : 0 ≤ R) (hb : ∀ i, |dot2 (p i - o) w| ≤ R) :
    ∑ e ∈ B, |dot2 (p e.2 - p e.1) w| ≤ 4*R := by
  have ha (i : Fin m) : dot2 o w - R ≤ dot2 (p i) w ∧ dot2 (p i) w ≤ dot2 o w + R := by
    have hd : dot2 (p i - o) w = dot2 (p i) w - dot2 o w := by
      simp only [dot2,PiLp.sub_apply]; ring
    obtain ⟨a,b⟩ := abs_le.mp (hb i)
    constructor <;> linarith
  have hx : dot2 o w - R ≤ dot2 o w + R := by linarith
  linarith only [sum_abs_proj_le h.gp h.distinct h.balanced h.support hw hx ha]

#print axioms projection_sum


theorem hull_estimate (h : Hull p B) (o : P2) {S : ℝ} (hs : 0 ≤ S)
    (hp : ∀ i, |dot2 (p i-o) u| ≤ r*S/4 ∧ |dot2 (p i-o) v| ≤ r*S/4)
    (hb : (m : ℝ) ≤ 1 + (1/r) * ∑ e ∈ B, crossO o (p e.1) (p e.2) +
      (∑ e ∈ B, dist (p e.1) (p e.2))/2) :
    (m : ℝ) ≤ (S+1)^2 := by
  have hr := positive
  have hn : 0 ≤ r*S/4 := by positivity
  have ht : ∑ e ∈ B, variation (p e.2 - p e.1) ≤ 2*r*S := by
    unfold variation
    rw [Finset.sum_add_distrib]
    linarith only [projection_sum h o u unit_u hn (fun i => (hp i).1),
      projection_sum h o v unit_v hn (fun i => (hp i).2)]
  have hd : ∑ e ∈ B, dist (p e.1) (p e.2) ≤ 4*S := by
    have h₁ := Finset.sum_le_sum (s := B) (fun e _ => distance_estimate (p e.1) (p e.2))
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h₁
    apply le_of_mul_le_mul_left _ hr
    linarith only [h₁,ht]
  have ha : (1/r) * ∑ e ∈ B, crossO o (p e.1) (p e.2) ≤ S^2 := by
    have h₂ := Finset.sum_le_sum (s := B) (fun e _ => cross_estimate o (p e.1) (p e.2)
      (hp e.1).1 (hp e.1).2)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h₂
    rw [one_div,inv_mul_le_iff₀ hr]
    apply le_of_mul_le_mul_left _ hr
    linarith only [h₂,mul_le_mul_of_nonneg_left ht hn]
  linarith only [hb,ha,hd]

#print axioms hull_estimate

theorem project_error (z w : P2) (hw : normSq2 w = 1) : |dot2 z w| ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := det2_lagrange z w
  rw [hw,mul_one] at he
  rw [sq_abs,norm_sq_eq]
  exact (le_add_of_nonneg_left (sq_nonneg (det2 z w))).trans_eq he

#print axioms project_error

theorem project_box (z : P2) {L : ℝ} (hz : InRhombus L (z 0) (z 1)) :
    (0 ≤ dot2 z u ∧ dot2 z u ≤ r*L/2) ∧ (0 ≤ dot2 z v ∧ dot2 z v ≤ r*L/2) := by
  obtain ⟨a,b⟩ := abs_le.mp hz.1
  obtain ⟨c,d⟩ := abs_le.mp hz.2
  simp only [dot2,u,v,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms project_box

theorem project_perturbed {δ L : ℝ} (hd : 0 < δ) (z w a o : P2) (hw : normSq2 w = 1)
    (hz : 0 ≤ dot2 z w ∧ dot2 z w ≤ r*L/2)
    (ha : ‖a - (1+2*δ) • z‖ ≤ δ) (ho : dot2 o w = r*((1+2*δ)*L)/4) :
    |dot2 (a-o) w| ≤ r*((1+2*δ)*L+4*δ)/4 := by
  have hh := (project_error _ w hw).trans ha
  have he : dot2 (a - (1+2*δ) • z) w =
      dot2 (a-o) w + dot2 o w - (1+2*δ) * dot2 z w := by
    simp only [dot2,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [he,ho] at hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  have hsc : 0 ≤ 1+2*δ := by positivity
  have hr : 1 ≤ r := by nlinarith only [radical,positive]
  apply abs_le.mpr
  constructor
  · linarith only [h₁,mul_nonneg hsc hz.1,mul_le_mul_of_nonneg_right hr hd.le]
  · linarith only [h₂,mul_le_mul_of_nonneg_left hz.2 hsc,mul_le_mul_of_nonneg_right hr hd.le]

#print axioms project_perturbed

open Filter Topology

/-- Oler's inequality in a 60-degree rhombus, including degenerate
configurations of the point set. -/
theorem oler {L : ℝ} (hL : 0 ≤ L) (hm : 3 ≤ m)
    (hi : ∀ i, InRhombus L (p i 0) (p i 1))
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    (m : ℝ) ≤ (L+1)^2 := by
  let f (δ : ℝ) := ((1+2*δ)*L+4*δ+1)^2
  have hf : Tendsto f (𝓝[>] 0) (𝓝 ((L+1)^2)) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  obtain ⟨q,E,hE,hq,hb⟩ := nearby_hull hm hs hd
  let o : P2 := !₂[(1+2*δ)*L/2,0]
  apply hull_estimate hE o (S := (1+2*δ)*L+4*δ) (by positivity) _ (hb o)
  intro i
  obtain ⟨j,hj⟩ := hq i
  obtain ⟨a,b⟩ := project_box _ (hi j)
  refine ⟨project_perturbed hd _ u _ o unit_u a hj ?_,
    project_perturbed hd _ v _ o unit_v b hj ?_⟩
  · change (1+2*δ)*L/2 * (r/2) + 0*(1/2) = _
    ring
  · change (1+2*δ)*L/2 * (r/2) + 0*(-1/2) = _
    ring

#print axioms oler

/-- Reindex a finite configuration by a standard finite ordinal. -/
theorem oler_finite {ι : Type} [Fintype ι] {L : ℝ} (hL : 0 ≤ L)
    (hm : 3 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hi : ∀ i, InRhombus L (x i) (y i))
    (hs : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) :
    (Fintype.card ι : ℝ) ≤ (L+1)^2 := by
  let f := (Fintype.equivFin ι).symm
  let q (i : Fin (Fintype.card ι)) : P2 := !₂[x (f i),y (f i)]
  refine oler (p := q) hL hm (fun i => hi (f i)) ?_
  intro i j hij
  rw [plane_dist]
  exact Real.one_le_sqrt.mpr (hs _ _ (f.injective.ne hij))

#print axioms oler_finite


variable {L : ℝ} (P : Normalized m L) {k : ℕ}

theorem two_count (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) :
    2*m+2 = k^2+k := by
  have he : 2 * (k*(k+1)/2) = k*(k+1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd k with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  rw [Nat.mul_add, mul_one, ← sq] at he hm
  have hs : 16 ≤ k^2 := by nlinarith
  omega

#print axioms two_count

theorem copy_count_ge (hm : 3 ≤ m) : 3 ≤ Fintype.card P.Copies := by
  have h : P.strip.card ≤ m := by simpa using Finset.card_le_univ P.strip
  have hd := P.copies_card
  omega

#print axioms copy_count_ge

theorem doubled_bound (hm : 3 ≤ m) :
    (Fintype.card P.Copies : ℝ) ≤ (L+1)^2 :=
  oler_finite P.pos.le (copy_count_ge P hm) P.X P.Y P.copies_inside P.copies_sep

#print axioms doubled_bound

/-- Lower bound for each list in Lemma 2.4, with k denoting the triangular
number index of the reduction. -/
theorem strip_lower (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    k ≤ P.strip.card + 1 := by
  have h := two_count hk hm
  have hsq : 16 ≤ k^2 := by nlinarith
  have hb := doubled_bound P (by omega)
  have hstrict : (Fintype.card P.Copies : ℝ) < (k : ℝ)^2 := by
    nlinarith only [hb,P.pos,hL]
  have hn : Fintype.card P.Copies < k^2 := by exact_mod_cast hstrict
  have hc := P.copies_card
  omega

#print axioms strip_lower

/-- When the mirror list is short the doubled set is saturated. -/
theorem doubled_saturated (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1)
    (hc : P.strip.card + 1 = k) (x y : ℝ) (hi : InRhombus L x y) :
    ∃ i, (x-P.X i)^2 + (y-P.Y i)^2 < 1 := by
  by_contra! hn
  let X : Option P.Copies → ℝ := fun i => Option.elim i x P.X
  let Y : Option P.Copies → ℝ := fun i => Option.elim i y P.Y
  have hcard : Fintype.card (Option P.Copies) = k^2 := by
    rw [Fintype.card_option,P.square_count hk hm hc]
  have hge : 3 ≤ Fintype.card (Option P.Copies) := by rw [hcard]; nlinarith
  have hmem (i) : InRhombus L (X i) (Y i) := by
    cases i with
    | none => exact hi
    | some j => exact P.copies_inside j
  have hsep (i j) (h : i ≠ j) : 1 ≤ (X i-X j)^2+(Y i-Y j)^2 := by
    cases i <;> cases j
    · contradiction
    · exact hn _
    · rename_i i
      change 1 ≤ (P.X i-x)^2+(P.Y i-y)^2
      nlinarith only [hn i]
    · exact P.copies_sep _ _ (fun e => h (congrArg some e))
  have hb := oler_finite P.pos.le hge X Y hmem hsep
  rw [hcard,Nat.cast_pow] at hb
  nlinarith only [hb,P.pos,hL]

#print axioms doubled_saturated

end Rhombus
end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
