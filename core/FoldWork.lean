import FrozenContacts
import LimitContacts

/-! Test a critical configuration against every drawing of the marked
graph with short edges and prescribed supporting lines. The drawing may
identify labels and need not itself pack. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset Filter Topology
variable {m k N : ℕ} {D L : ℝ} {X Y : Fin m → ℝ} {g : Pattern m}

structure Drawing (D : ℝ) (X Y : Fin m → ℝ) (g : Pattern m) : Prop where
  base : ∀ i ∈ g.1, Y i = 0
  left : ∀ i ∈ g.2.1, Y i = Real.sqrt 3 * X i
  right : ∀ i ∈ g.2.2.1, Y i = Real.sqrt 3 * (D-X i)
  edge : ∀ i j, (i,j) ∈ g.2.2.2 → (X i-X j)^2+(Y i-Y j)^2 ≤ 1

theorem LimitTest.drawing (Z : LimitTest D X Y g) : Drawing D X Y g :=
  ⟨fun i h => (Z.baseEq i h).1,fun i h => (Z.leftEq i h).1,
   fun i h => (Z.rightEq i h).1,fun i j h => (Z.pairEq i j h).1.le⟩

theorem fold_edge {a b x y : ℝ} (h : a^2+b^2=1) (u : x^2+y^2 ≤ 1)
    (l : 0 ≤ L) (d : L ≤ D) :
    0 ≤ a*(D*a-L*x)+b*(D*b-L*y) := by
  have bound : a*x+b*y ≤ 1 := by nlinarith [sq_nonneg (a-x),sq_nonneg (b-y)]
  linarith only [d,congrArg (fun z => D*z) h,mul_le_mul_of_nonneg_left bound l]

theorem Critical.fold_work {P : Normalized m L} (H : Critical k N P)
    (d : L ≤ D) (Q : Drawing D X Y (pattern P)) :
    ∑ i, ((P.x i-L/2)*(D*P.x i-L*X i)+(P.y i-Real.sqrt 3*L/6)*(D*P.y i-L*Y i)) ≤ 0 := by
  classical
  let a := fun i => D*P.x i-L*X i
  let b := fun i => D*P.y i-L*Y i
  obtain ⟨p,q,r,hp,hp',hq,hq',hr,hr',peak,_⟩ := H.pins
  have base (i) (h : P.y i = 0) : b i = 0 := by
    have e := Q.base i (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [b,h,e]
  have left (i) (h : P.y i = Real.sqrt 3*P.x i) : b i = Real.sqrt 3*a i := by
    have e := Q.left i (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold a b
    rw [h,e]
    ring
  have right (i) (h : P.y i = Real.sqrt 3*(L-P.x i)) : b i = -Real.sqrt 3*a i := by
    have e := Q.right i (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold a b
    rw [h,e]
    ring
  have pins (i) (hi : i=p ∨ i=q ∨ i=r) : a i = 0 ∧ b i = 0 := by
    have pos : 0 < Real.sqrt 3 := by positivity
    rcases hi with rfl|rfl|rfl
    · have h := base i hp'
      exact ⟨(mul_eq_zero.mp ((left i (by rw [hp,hp'];ring)).symm.trans h)).resolve_left pos.ne',h⟩
    · have h := base i hq'
      exact ⟨(mul_eq_zero.mp ((right i (by rw [hq,hq'];ring)).symm.trans h)).resolve_left (neg_ne_zero.mpr pos.ne'),h⟩
    · have l := left i (by rw [hr,hr'];ring)
      have t := right i (by rw [hr,hr'];ring)
      exact ⟨(mul_eq_zero.mp (show Real.sqrt 3*a i = 0 by linarith)).resolve_left pos.ne',by linarith⟩
  have edge (i j) (ne : i ≠ j) (h : (P.x i-P.x j)^2+(P.y i-P.y j)^2=1) :
      0 ≤ (P.x i-P.x j)*(a i-a j)+(P.y i-P.y j)*(b i-b j) := by
    have sub : (X i-X j)^2+(Y i-Y j)^2 ≤ 1 := by
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact Q.edge i j (mem_filter.mpr ⟨mem_univ _,lt,.inl (mem_univ _),h⟩)
      · rw [sub_sq_comm (X i),sub_sq_comm (Y i)]
        rw [sub_sq_comm (P.x i),sub_sq_comm (P.y i)] at h
        exact Q.edge j i (mem_filter.mpr ⟨mem_univ _,gt,.inl (mem_univ _),h⟩)
    unfold a b
    linarith only [fold_edge h sub P.pos.le d]
  by_cases nz : ∃ i, 0 < (a i)^2+(b i)^2
  · exact (peak a b pins (fun i h => (base i h).ge) (fun i h => (left i h).le)
      (fun i h => (right i h).le) edge nz).le
  push Not at nz
  apply sum_nonpos
  intro i _
  have ha : a i = 0 := by nlinarith [nz i,sq_nonneg (b i)]
  have hb : b i = 0 := by nlinarith [nz i,sq_nonneg (a i)]
  simp [show D*P.x i-L*X i = 0 from ha,show D*P.y i-L*Y i = 0 from hb]
#print axioms Critical.fold_work

def FoldBound (D : ℝ) (X Y : Fin m → ℝ) (g : Pattern m) : Prop :=
  ∀ U V : Fin m → ℝ, Drawing D U V g →
    ∑ i, ((X i-D/2)*(X i-U i)+(Y i-Real.sqrt 3*D/6)*(Y i-V i)) ≤ 0

theorem Frozen.fold_bound (F : Frozen k m) :
    FoldBound ((k:ℝ)-1) F.X F.Y (pattern (F.packing 0)) := by
  intro U V Q
  let d := (k:ℝ)-1
  have pos : 0 < d := (F.packing 0).pos.trans (F.critical 0).short
  have work (t : ℕ) := (F.critical t).fold_work (F.critical t).short.le
    (show Drawing d U V (pattern (F.packing t)) by rw [F.fixed t];exact Q)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero,mul_sum]
  have lim (i : Fin m) :
      Tendsto (fun t => ((F.packing t).x i-F.length t/2)*(d*(F.packing t).x i-F.length t*U i)+
        ((F.packing t).y i-Real.sqrt 3*F.length t/6)*(d*(F.packing t).y i-F.length t*V i))
        atTop (𝓝 (d*((F.X i-d/2)*(F.X i-U i)+(F.Y i-Real.sqrt 3*d/6)*(F.Y i-V i)))) := by
    rw [show d*((F.X i-d/2)*(F.X i-U i)+(F.Y i-Real.sqrt 3*d/6)*(F.Y i-V i)) =
      (F.X i-d/2)*(d*F.X i-d*U i)+(F.Y i-Real.sqrt 3*d/6)*(d*F.Y i-d*V i) by ring]
    exact (((F.hx i).sub (F.hl.div_const 2)).mul (((F.hx i).const_mul d).sub
      (F.hl.mul_const (U i)))).add (((F.hy i).sub ((F.hl.const_mul (Real.sqrt 3)).div_const 6)).mul
        (((F.hy i).const_mul d).sub (F.hl.mul_const (V i))))
  exact le_of_tendsto (tendsto_finsetSum univ (fun i _ => lim i)) (Eventually.of_forall work)
#print axioms Frozen.fold_bound

def Inward (D : ℝ) (X Y a b : Fin m → ℝ) (c : ℝ) : Prop :=
  ∑ i, ((X i-D/2)*(D*a i+c*X i)+(Y i-Real.sqrt 3*D/6)*(D*b i+c*Y i)) ≤ 0

theorem Frozen.inward (F : Frozen k m)
    (Q : Drawing ((k:ℝ)-1) F.X F.Y (pattern (F.packing 0)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ} (hpos : ∀ t, 0 < s t)
    {a b : Fin m → ℝ} {c : ℝ}
    (ha : ∀ i, Tendsto (fun t => ((F.packing (φ t)).x i-F.X i)/s t) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun t => ((F.packing (φ t)).y i-F.Y i)/s t) atTop (𝓝 (b i)))
    (hc : Tendsto (fun t => (((k:ℝ)-1)-F.length (φ t))/s t) atTop (𝓝 c)) :
    Inward ((k:ℝ)-1) F.X F.Y a b c := by
  let d := (k:ℝ)-1
  have hl := F.hl.comp hφ.tendsto_atTop
  have lim (i : Fin m) :=
    ((((F.hx i).comp hφ.tendsto_atTop).sub (hl.div_const 2)).mul
      (((ha i).const_mul d).add (hc.mul_const (F.X i)))).add
    ((((F.hy i).comp hφ.tendsto_atTop).sub ((hl.const_mul (Real.sqrt 3)).div_const 6)).mul
      (((hb i).const_mul d).add (hc.mul_const (F.Y i))))
  apply le_of_tendsto (tendsto_finsetSum univ (fun i _ => lim i))
  apply Eventually.of_forall
  intro t
  have w := (F.critical (φ t)).fold_work (F.critical (φ t)).short.le
    (show Drawing d F.X F.Y (pattern (F.packing (φ t))) by rw [F.fixed];exact Q)
  apply le_trans _ (div_nonpos_of_nonpos_of_nonneg w (hpos t).le)
  rw [sum_div]
  apply sum_le_sum
  intro i _
  apply le_of_eq
  simp only [Function.comp_apply,d]
  ring
#print axioms Frozen.inward
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
