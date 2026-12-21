import FoldWork
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m : ℕ} {D : ℝ} {X Y : Fin m → ℝ} {g : Pattern m}

def Link (g : Pattern m) (i j : Fin m) := (i,j) ∈ g.2.2.2 ∨ (j,i) ∈ g.2.2.2

noncomputable def score (D : ℝ) (X Y : Fin m → ℝ) (a b : ℝ) (i : Fin m) :=
  (X i-D/2)*a + (Y i-Real.sqrt 3*D/6)*b

def Anchor (g : Pattern m) (a b : ℝ) (i : Fin m) :=
  (i ∈ g.1 ∧ b ≠ 0) ∨ (i ∈ g.2.1 ∧ b ≠ Real.sqrt 3*a) ∨
    (i ∈ g.2.2.1 ∧ b ≠ -Real.sqrt 3*a)

lemma uniform_drop {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, f j < f i → ε ≤ f i-f j := by
  classical
  let P := (univ : Finset (ι × ι)).filter fun e => f e.2 < f e.1
  by_cases h : P.Nonempty
  · obtain ⟨p,hp,lo⟩ := exists_min_image P (fun e => f e.1-f e.2) h
    exact ⟨_,sub_pos.mpr (mem_filter.mp hp).2,fun i j e =>
      lo (i,j) (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  · exact ⟨1,by norm_num,fun i j e =>
      (h ⟨(i,j),mem_filter.mpr ⟨mem_univ _,e⟩⟩).elim⟩

theorem FoldBound.cut (H : FoldBound D X Y g) (Q : Drawing D X Y g)
    (S : Finset (Fin m)) (a b : ℝ) (unit : a^2+b^2=1)
    (pos : 0 < ∑ i ∈ S, score D X Y a b i)
    (free : ∀ i ∈ S, ¬ Anchor g a b i) :
    ∃ i ∈ S, ∃ j ∉ S, Link g i j ∧ score D X Y a b i ≤ score D X Y a b j := by
  classical
  by_contra! bad
  obtain ⟨ε,pe,drop⟩ := uniform_drop (score D X Y a b)
  let U := fun i => if i ∈ S then X i-ε*a else X i
  let V := fun i => if i ∈ S then Y i-ε*b else Y i
  have cross (i j) (hi : i ∈ S) (hj : j ∉ S) (link : Link g i j)
      (d : (X i-X j)^2+(Y i-Y j)^2 ≤ 1) :
      (U i-U j)^2+(V i-V j)^2 ≤ 1 := by
    have l := drop i j (bad i hi j hj link)
    unfold score at l
    simp only [U,V,ite_eq_left hi,ite_eq_right hj]
    linarith only [d,mul_le_mul_of_nonneg_left l pe.le,sq_nonneg ε,
      congrArg (fun x => ε^2*x) unit]
  have draw : Drawing D U V g := by
    constructor
    · intro i h
      by_cases hi : i ∈ S
      · have z : b = 0 := Classical.byContradiction fun ne => free i hi (.inl ⟨h,ne⟩)
        simp [V,z,Q.base i h]
      · simp [V,hi,Q.base i h]
    · intro i h
      by_cases hi : i ∈ S
      · have z : b = Real.sqrt 3*a := Classical.byContradiction fun ne => free i hi (.inr (.inl ⟨h,ne⟩))
        simp only [U,V,ite_eq_left hi,z,Q.left i h]
        ring
      · simp [U,V,hi,Q.left i h]
    · intro i h
      by_cases hi : i ∈ S
      · have z : b = -Real.sqrt 3*a := Classical.byContradiction fun ne => free i hi (.inr (.inr ⟨h,ne⟩))
        simp only [U,V,ite_eq_left hi,z,Q.right i h]
        ring
      · simp [U,V,hi,Q.right i h]
    · intro i j e
      have d := Q.edge i j e
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simpa [U,V,hi,hj] using d
      · exact cross i j hi hj (.inl e) d
      · rw [sub_sq_comm,sub_sq_comm (V i)]
        exact cross j i hj hi (.inr e) (by rwa [sub_sq_comm,sub_sq_comm (Y j)])
      · simpa [U,V,hi,hj] using d
  have w := H U V draw
  apply (mul_pos pe pos).not_ge
  apply le_trans _ w
  rw [mul_sum]
  apply le_of_eq
  rw [← sum_subset (subset_univ S) (f:=fun i => (X i-D/2)*(X i-U i)+(Y i-Real.sqrt 3*D/6)*(Y i-V i))
    (by intro i _ hi; simp [U,V,hi])]
  exact sum_congr rfl fun i hi => by simp only [U,V,ite_eq_left hi,score]; ring
#print axioms FoldBound.cut

/-- Every positive projection reaches a wall that is not tangent to the
chosen direction. Plateaux in the limit are permitted. -/
theorem FoldBound.escape (H : FoldBound D X Y g) (Q : Drawing D X Y g)
    (a b : ℝ) (unit : a^2+b^2=1) (i : Fin m) (pos : 0 < score D X Y a b i) :
    ∃ j, Anchor g a b j ∧ Relation.ReflTransGen
      (fun u v => Link g u v ∧ score D X Y a b u ≤ score D X Y a b v) i j := by
  classical
  let R := fun u v => Link g u v ∧ score D X Y a b u ≤ score D X Y a b v
  let S := univ.filter (Relation.ReflTransGen R i)
  have start : i ∈ S := mem_filter.mpr ⟨mem_univ _,.refl⟩
  have allpos (j) (hj : j ∈ S) : 0 < score D X Y a b j := by
    have t := (mem_filter.mp hj).2
    clear hj
    induction t with
    | refl => exact pos
    | tail _ h ih => exact ih.trans_le h.2
  by_contra! bad
  have free (j) (hj : j ∈ S) : ¬ Anchor g a b j :=
    fun h => bad j h (mem_filter.mp hj).2
  obtain ⟨u,hu,v,hv,e⟩ := H.cut Q S a b unit (sum_pos allpos ⟨i,start⟩) free
  exact hv (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2).tail e⟩)
#print axioms FoldBound.escape
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
