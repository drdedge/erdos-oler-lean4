import StripCount
import WallCounts

/-! Convert the single-strip lower bound to a strictly wide interval on each
ordered wall. Distinct additional points require distinct wide intervals. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
open OMA.S_wp_erdos_oler_conjecture Finset
variable {m n k : ℕ} {L : ℝ} {P : Normalized m L}

theorem Wall.wide_gap (W : P.Wall n) (j : Fin m) (lo : 1/2 ≤ P.y j)
    (hi : P.y j < Real.sqrt 3/2) :
    ∃ i : Fin n, 1 < W.gap i ∧
      P.x (W.site i.castSucc)+1/2 < P.x j ∧ P.x j+1/2 < P.x (W.site i.succ) := by
  have apart (a : Fin (n+1)) : 1/4 < (P.x j-P.x (W.site a))^2 := by
    have l := (P.inside (W.site a)).1
    have u := W.low a
    have e : j ≠ W.site a := fun h => by rw [h] at lo; linarith only [lo,u]
    have h := pow_lt_pow_left₀ (by linarith only [hi,l] : P.y j-P.y (W.site a) < Real.sqrt 3/2)
      (by linarith only [lo,u]) (by decide : 2 ≠ 0)
    linarith only [P.sep _ _ e,h,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨a,b⟩ := P.x_bounds j
  obtain ⟨i,il,ir⟩ := sign_change (fun l => P.x j-P.x (W.site l)) W.links_pos
    (by rw [W.first_site.1]; linarith only [a]) (by rw [W.last_site.1]; linarith only [b])
  have hl : P.x (W.site i.castSucc)+1/2 < P.x j := by
    nlinarith only [il,apart i.castSucc]
  have hr : P.x j+1/2 < P.x (W.site i.succ) := by
    nlinarith only [ir,apart i.succ]
  exact ⟨i,by unfold gap;linarith only [hl,hr],hl,hr⟩
#print axioms Wall.wide_gap

theorem Wall.extra_count (W : P.Wall n) (h : ∑ i, W.loss i < 1) (hw : L < n) :
    #{j | 2*P.y j/Real.sqrt 3 < 1} ≤
      P.strip.card + #{i | 1 < W.gap i} := by
  let S := univ.filter fun j => 2*P.y j/Real.sqrt 3 < 1
  have high (j) (hj : j ∈ S \ P.strip) : 1/2 ≤ P.y j ∧ P.y j < Real.sqrt 3/2 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hj
    have hu := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)).mp (mem_filter.mp u).2
    exact ⟨le_of_not_gt (fun hl => v ((P.mem_strip _).mpr hl)),by linarith only [hu]⟩
  choose f hf using fun j (hj : j ∈ S \ P.strip) => W.wide_gap j (high j hj).1 (high j hj).2
  have count : (S \ P.strip).card ≤ #{i | 1 < W.gap i} := by
    apply card_le_card_of_injOn (fun j => if hj : j ∈ S \ P.strip then f j hj else ⟨0,W.links_pos⟩)
    · intro j hj
      change j ∈ S \ P.strip at hj
      simp only [SetLike.mem_coe,dite_eq_left hj,mem_filter,mem_univ,true_and]
      exact (hf j hj).1
    intro j hj l hl eq
    change j ∈ S \ P.strip at hj
    change l ∈ S \ P.strip at hl
    simp only [dite_eq_left hj,dite_eq_left hl] at eq
    obtain ⟨_,a,b⟩ := hf j hj
    obtain ⟨_,c,d⟩ := hf l hl
    rw [← eq] at c d
    by_contra ne
    have hh := W.length_lt h hw (f j hj)
    have hg : W.gap (f j hj) < Real.sqrt 3 := by
      nlinarith only [hh,W.length_ge (f j hj),W.pythagoras (f j hj),W.gap_gt (f j hj),
        Real.sqrt_nonneg 3,sq_nonneg (P.y (W.site (f j hj).succ) - P.y (W.site (f j hj).castSucc))]
    unfold gap at hg
    have hr : Real.sqrt 3 < 1.74 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hx : |P.x j-P.x l| ≤ 0.74 := abs_le.mpr ⟨by linarith only [a,d,hg,hr],by linarith only [b,c,hg,hr]⟩
    have hy : |P.y j-P.y l| ≤ 0.37 := abs_le.mpr
      ⟨by linarith only [hr,(high j hj).1,(high l hl).2],by linarith only [hr,(high j hj).2,(high l hl).1]⟩
    have x := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have y := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at x y
    linarith only [x,y,P.sep _ _ ne]
  change S.card ≤ _
  have he := card_le_card (show S ⊆ P.strip ∪ (S \ P.strip) by intro j hj; simp [hj])
  exact he.trans ((card_union_le _ _).trans (Nat.add_le_add_left count _))
#print axioms Wall.extra_count

theorem Wall.forced_gap (W : P.Wall n) (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1)
    (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a) :
    ∃ i : Fin n, 1 < W.gap i ∧ ∃ j, 1/2 ≤ P.y j ∧ P.y j < Real.sqrt 3/2 ∧
      P.x (W.site i.castSucc)+1/2 < P.x j ∧ P.x j+1/2 < P.x (W.site i.succ) := by
  have a := (Extremal.single_strip_counts hm (by omega) small P.sep hL P.inside).2.1
  have b := (P.count_bounds hk hm hL).2
  obtain ⟨j,mj,nj⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt b (Nat.lt_of_succ_le a))
  have lo : 1/2 ≤ P.y j := le_of_not_gt (fun h => nj ((P.mem_strip j).mpr h))
  have hi : P.y j < Real.sqrt 3/2 := by
    have hu := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)).mp (mem_filter.mp mj).2
    linarith only [hu]
  obtain ⟨i,hg,hl,hr⟩ := W.wide_gap _ lo hi
  exact ⟨i,hg,j,lo,hi,hl,hr⟩
#print axioms Wall.forced_gap
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
