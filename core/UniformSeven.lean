import SevenSites
import Noncrystal

/-!
# Uniform separation of seven labelled sites from the infinite lattice

The seven labels are chosen at the limit. Closedness of the infinite
triangular lattice supplies a positive gap, and one tail works for every
label and every pair of signed lattice indices.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset Filter Topology Metric
variable {m k : ℕ}

theorem crystal_closed : IsClosed {p : ℝ × ℝ | Crystal p.1 p.2} := by
  let Z := Set.range ((↑) : ℤ → ℝ)
  have hz : IsClosed Z := Real.isClosed_range_intCast
  let f := fun p : ℝ × ℝ => p.1 - p.2 / Real.sqrt 3
  let g := fun p : ℝ × ℝ => 2*p.2 / Real.sqrt 3
  have e : {p : ℝ × ℝ | Crystal p.1 p.2} = (f ⁻¹' Z) ∩ (g ⁻¹' Z) := by
    ext ⟨x,y⟩
    change Crystal x y ↔ (x-y/Real.sqrt 3 ∈ Z ∧ 2*y/Real.sqrt 3 ∈ Z)
    have h : Real.sqrt 3 ≠ 0 := by positivity
    constructor
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨⟨a,by field_simp; ring⟩,⟨b,by field_simp⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨a,b,?_,?_⟩
      · rw [ha,hb]; ring
      · rw [hb]; field_simp
  rw [e]
  exact (hz.preimage (show Continuous f by unfold f; fun_prop)).inter
    (hz.preimage (show Continuous g by unfold g; fun_prop))
#print axioms crystal_closed

theorem Frozen.many_islands (F : Frozen k m) : 7 ≤ (islands F.X F.Y).card := by
  obtain ⟨T⟩ := F.test
  have hk := (F.critical 0).large
  have hm := (F.critical 0).size
  have hT : LimitTest (↑(k-1 : ℕ)) F.X F.Y (pattern (F.packing 0)) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    exact T
  have size : m+1 = (k-1+1)*(k-1+2)/2 := by
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega]
    have hmul : 2 ≤ k*(k+1) := by nlinarith
    omega
  obtain ⟨p,q,r,hp,hp',hq,hq',hr,hr',_⟩ := (F.critical 0).pins
  obtain ⟨u,hu⟩ := hT.noncrystal size p q r (by
    refine ⟨mem_filter.mpr ⟨mem_univ _,hp'⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,hq'⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · simp only [hp,hp',mul_zero]
    · simp only [hq,hq',sub_self,mul_zero]
    · rw [hr,hr']; ring
    · rw [hr,hr']; ring)
  exact hT.seven_sites size ⟨u,(mem_islands u).mpr hu⟩
#print axioms Frozen.many_islands

theorem Frozen.uniform_seven (F : Frozen k m) :
    ∃ ε : ℝ, 0 < ε ∧ 7 ≤ (islands F.X F.Y).card ∧
      ∀ᶠ t in atTop, ∀ i ∈ islands F.X F.Y, ∀ a b : ℤ,
        ε ≤ ((F.packing t).x i - ((a:ℝ)+b/2))^2 +
          ((F.packing t).y i - Real.sqrt 3*b/2)^2 := by
  let C := {p : ℝ × ℝ | Crystal p.1 p.2}
  have hn : C.Nonempty := ⟨(0,0),0,0,by simp,by simp⟩
  let d := fun i => infDist (F.X i,F.Y i) C
  have many := F.many_islands
  obtain ⟨u,hu,hmin⟩ := (islands F.X F.Y).exists_min_image d (card_pos.mp (by omega))
  have hd : 0 < d u := (crystal_closed.notMem_iff_infDist_pos hn).mp ((mem_islands u).mp hu)
  let r := d u / 2
  have hr : 0 < r := half_pos hd
  refine ⟨r^2,by positivity,many,?_⟩
  apply (eventually_all_finset _).mpr
  intro i hi
  have hT : Tendsto (fun t => infDist ((F.packing t).x i,(F.packing t).y i) C)
      atTop (𝓝 (d i)) :=
    ((continuous_infDist_pt C).tendsto _).comp ((F.hx i).prodMk_nhds (F.hy i))
  filter_upwards [hT.eventually (lt_mem_nhds ((half_lt_self hd).trans_le (hmin i hi)))]
    with t ht
  intro a b
  let p : ℝ × ℝ := ((a:ℝ)+b/2,Real.sqrt 3*b/2)
  have h : r < dist ((F.packing t).x i,(F.packing t).y i) p :=
    lt_of_lt_of_le ht (infDist_le_dist_of_mem (show p ∈ C from ⟨a,b,rfl,rfl⟩))
  simp only [Prod.dist_eq,Real.dist_eq,p,lt_max_iff] at h
  rcases h with h|h
  · exact le_add_of_le_of_nonneg ((pow_le_pow_left₀ hr.le h.le 2).trans_eq (sq_abs _))
      (sq_nonneg _)
  · exact le_add_of_nonneg_of_le (sq_nonneg _)
      ((pow_le_pow_left₀ hr.le h.le 2).trans_eq (sq_abs _))
#print axioms Frozen.uniform_seven

theorem uniform_seven_of_failure (bad : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ (k m : ℕ) (S : Finset (Fin m)) (ε : ℝ),
      6 ≤ k ∧ m = k*(k+1)/2-1 ∧ 7 ≤ S.card ∧ 0 < ε ∧
      ∀ B : ℕ, ∃ (n : ℕ) (L : ℝ) (P : Normalized m L), B < n ∧ Critical k n P ∧
        ∀ i ∈ S, ∀ a b : ℤ, ε ≤ (P.x i - ((a:ℝ)+b/2))^2 +
          (P.y i - Real.sqrt 3*b/2)^2 := by
  obtain ⟨k,m,⟨F⟩⟩ := frozen_of_failure bad
  obtain ⟨ε,he,hs,ht⟩ := F.uniform_seven
  refine ⟨k,m,islands F.X F.Y,ε,(F.critical 0).large,(F.critical 0).size,hs,he,?_⟩
  intro B
  obtain ⟨t,hgap,hB⟩ := (ht.and (F.grows.tendsto_atTop.eventually
    (eventually_gt_atTop B))).exists
  exact ⟨F.denom t,F.length t,F.packing t,hB,F.critical t,hgap⟩
#print axioms uniform_seven_of_failure
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
