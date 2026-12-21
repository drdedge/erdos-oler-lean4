import GapSupport
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Finset
variable {m n k N : ℕ} {L : ℝ} {P : Normalized m L}

theorem Extremal.Critical.collapse (H : Extremal.Critical k N P)
    (u v : Fin m) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (pos : 0 < P.y u) (tiny : 16*k*P.y u < 1)
    (hx : s*P.x u ≤ s*P.x v)
    (endpt : ∃ j, 1 < s*P.x j-s*P.x v)
    (cut : ∀ j, P.y j < 1/2 → s*P.x v < s*P.x j → 1 < s*P.x j-s*P.x v) :
    ∃ i j, s*P.x u < s*P.x i ∧ s*P.x i ≤ s*P.x v ∧ P.y i < 1/2 ∧
      1/2 ≤ P.y j ∧ s*P.x i < s*P.x j ∧
      (P.x i-P.x j)^2+(P.y i-P.y j)^2 = 1 := by
  obtain ⟨p,q,r,xp,yp,xq,yq,_,yr,peak,_⟩ := H.pins
  have hk : (6:ℝ) ≤ k := by exact_mod_cast H.large
  have hL : 4 < L := by linarith only [hk,H.small]
  have ht : P.y u < 1/10 := by nlinarith only [tiny,hk,pos]
  have hr : 1.7 < Real.sqrt 3 := by
    nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have rt := mul_lt_mul_of_pos_right hr P.pos
  let X := fun j => s*P.x j
  let S := P.strip.filter (fun j => X u ≤ X j ∧ X j ≤ X v)
  have mem (i) : i ∈ S ↔ P.y i < 1/2 ∧ X u ≤ X i ∧ X i ≤ X v := by
    simp only [S,mem_filter,P.mem_strip]
  have hu := (mem u).mpr ⟨by linarith only [ht],le_rfl,hx⟩
  have near (i j) (hi : P.y i < 1/2) (hj : P.y j < 1/2) (h : X i < X j) :
      1/2 < X j-X i := by
    have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ h
    have d := P.strip_gap _ _ hj hi ne
    unfold X at h ⊢
    rcases hs with rfl|rfl <;> rcases lt_abs.mp d with d|d <;> linarith only [h,d,hr]
  have ux := P.x_bounds u
  have up := P.strip_gap u p (by linarith only [ht]) (by linarith only [yp])
    (by rintro rfl; linarith only [pos,yp])
  have uq := P.strip_gap u q (by linarith only [ht]) (by linarith only [yq])
    (by rintro rfl; linarith only [pos,yq])
  rw [xp,sub_zero,abs_of_nonneg ux.1] at up
  rw [xq,abs_of_nonpos (sub_nonpos.mpr ux.2)] at uq
  obtain ⟨w,hw⟩ := endpt
  have inside (i) (hi : i ∈ S) : 1/2 < P.x i ∧ 1/2 < L-P.x i := by
    obtain ⟨_,a,b⟩ := (mem i).mp hi
    unfold X at a b
    obtain ⟨l,d⟩ := P.x_bounds w
    rcases hs with rfl|rfl <;> constructor <;> linarith only [up,uq,a,b,l,d,hw,hr]
  have free : ∀ j, j = p ∨ j = q ∨ j = r → j ∉ S := by
    intro j e hj
    obtain ⟨l,d⟩ := inside j hj
    have hh := ((mem j).mp hj).1
    rcases e with rfl|rfl|rfl <;> linarith only [xp,xq,yr,l,d,hh,rt,hL]
  let a := fun i => if i = u then 2*P.y u else 4*P.y u
  let b := fun i => if i = u then (-1:ℝ) else 0
  have motion (i j) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
      0 ≤ (P.x i-P.x j)*(s*a i-s*a j)+(P.y i-P.y j)*(b i-b j) := by
    obtain ⟨il,ix,_⟩ := (mem i).mp hi
    obtain ⟨jl,jx,_⟩ := (mem j).mp hj
    have strict (l) (hl : P.y l < 1/2) (h : X u ≤ X l) (e : l ≠ u) : 1/2 < X l-X u := by
      apply near _ _ ((mem u).mp hu).1 hl
      apply lt_of_le_of_ne h
      intro eq
      apply e
      apply P.strip_inj ((P.mem_strip l).mpr hl) ((P.mem_strip u).mpr ((mem u).mp hu).1)
      unfold X at eq
      rcases hs with rfl|rfl <;> linarith only [eq]
    by_cases h : i = u
    · subst i
      simp only [a,b,↓reduceIte,ite_eq_right ne.symm]
      have e := mul_lt_mul_of_pos_right (strict j jl jx ne.symm) pos
      unfold X at e
      linarith only [e,(P.inside j).1]
    by_cases h' : j = u
    · subst j
      simp only [a,b,↓reduceIte,ite_eq_right h]
      have e := mul_lt_mul_of_pos_right (strict i il ix h) pos
      unfold X at e
      linarith only [e,(P.inside i).1]
    simp [a,b,h,h']
  have hout : 0 ≤ ∑ i ∈ S, ((P.x i-L/2)*(s*a i)+(P.y i-Real.sqrt 3*L/6)*b i) := by
    have low (i) : -2*L*P.y u ≤ (P.x i-L/2)*(s*a i) := by
      obtain ⟨l,d⟩ := P.x_bounds i
      have f := mul_nonneg l pos.le
      have g := mul_le_mul_of_nonneg_right d pos.le
      unfold a
      split <;> rcases hs with rfl|rfl <;> linarith only [f,g]
    have sum := sum_le_sum (s := S) fun i _ => low i
    rw [sum_const,nsmul_eq_mul] at sum
    have card : (S.card:ℝ) ≤ k := by
      exact_mod_cast
        (card_le_card (filter_subset _ _)).trans (P.count_bounds (by have := H.large; omega) H.size H.short).2
    have v : (∑ i ∈ S, (P.y i-Real.sqrt 3*L/6)*b i) = Real.sqrt 3*L/6-P.y u := by
      rw [sum_eq_single_of_mem u hu]
      · simp [b]
      · intro j _ h; simp [b,h]
    rw [sum_add_distrib,v]
    linarith only [mul_lt_mul_of_pos_right tiny P.pos,mul_le_mul_of_nonneg_right card
      (mul_nonneg P.pos.le pos.le),sum,rt,hL,ht]
  obtain ⟨i,c,d,⟨hi,e⟩,drop⟩ := Active.blocked peak free (fun i => s*a i) b
    ⟨u,hu,by simp [b]; positivity⟩ (fun i hi j hj ne _ => motion i j hi hj ne) hout
  obtain ⟨il,ix,iv⟩ := (mem i).mp hi
  obtain ⟨l,r'⟩ := inside i hi
  rcases e with ((⟨eq,es,et⟩|⟨eq,_⟩|⟨eq,_⟩)|⟨j,hj,he,es,et⟩)
  · have ne : i ≠ u := by rintro rfl; linarith only [eq,pos]
    simp [es,b,ne] at drop
  · nlinarith only [il,l,hr,eq]
  · nlinarith only [il,r',hr,eq]
  rw [es,et] at drop
  have diff : (X i-X j)^2 + (P.y i-P.y j)^2 = 1 := by
    unfold X
    rcases hs with rfl|rfl <;> linarith only [he]
  have right : X j ≤ X v+1 := by nlinarith only [diff,iv,sq_nonneg (P.y i-P.y j)]
  have high : 1/2 ≤ P.y j := by
    by_contra! jl
    have jv : X j ≤ X v := by
      by_contra! jv
      have e : 1 < X j-X v := cut j jl jv
      linarith only [e,right]
    have ju : X j < X u := lt_of_not_ge fun h => hj ((mem j).mpr ⟨jl,h,jv⟩)
    have sep := near j i jl il (ju.trans_le ix)
    have sep' := mul_lt_mul_of_pos_right sep pos
    unfold X at sep'
    unfold a b at drop
    split at drop
    · next h => subst i; linarith only [drop,sep',(P.inside j).1]
    · linarith only [drop,sep',pos]
  have ne : i ≠ u := by
    rintro rfl
    simp only [a,b,↓reduceIte] at drop
    have one : X j-X i ≤ 1 := by nlinarith only [diff,sq_nonneg (P.y i-P.y j)]
    unfold X at one
    linarith only [drop,high,ht,mul_le_mul_of_nonneg_right one pos.le]
  have lt : X u < X i := by
    apply lt_of_le_of_ne ix
    intro eq
    apply ne
    apply P.strip_inj ((P.mem_strip i).mpr il) ((P.mem_strip u).mpr ((mem u).mp hu).1)
    unfold X at eq
    rcases hs with rfl|rfl <;> linarith only [eq]
  refine ⟨i,j,lt,iv,il,high,?_,he⟩
  simp only [a,b,ite_eq_right ne] at drop
  by_contra! h
  linarith only [drop,mul_le_mul_of_nonneg_right h pos.le]
#print axioms Extremal.Critical.collapse
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
