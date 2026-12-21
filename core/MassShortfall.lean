import MeshMass

/-! Separate the physical area estimate from the boundary length term.
The available budget for all wall heights is precisely the area between
the full lattice reference count and the actual container. -/
namespace ErdosOlerCore.Delaunay
variable {V T I W : Type} [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
  {M : Mesh V T I W} {L : Walls M} {z : V → Point} {K : Set Point}
  {listed : Face → Prop} {A B : ℝ}

theorem Developed.area_mass (D : Developed z K listed A B M L) :
    2*(∑ i, L.u i) + (∑ f, (M.area f-1)) ≤ A + Fintype.card W + 2 - 2*Fintype.card V := by
  have lo (i : W) :
      L.u i + L.u (M.s i) ≤ 4 * wallTrapezoid (L.u i) (L.u (M.s i)) (L.g i) / Real.sqrt 3 := by
    rw [le_div_iff₀ r_pos]
    have h := L.pyth i
    have hl := M.len_ge i
    obtain ⟨a,b⟩ := L.height i
    obtain ⟨c,d⟩ := L.height (M.s i)
    have hg : Real.sqrt 3/2 ≤ L.g i := by
      nlinarith only [r_sq,r_pos,L.run i,h,hl,
        mul_nonneg (show 0 ≤ 1/2-(L.u (M.s i)-L.u i) by linarith only [a,d])
          (show 0 ≤ 1/2+(L.u (M.s i)-L.u i) by linarith only [b,c])]
    unfold wallTrapezoid
    linarith only [mul_le_mul_of_nonneg_right hg (add_nonneg a c)]
  have lc := Finset.sum_le_sum (s := Finset.univ) fun i _ => lo i
  rw [Finset.sum_add_distrib,Equiv.sum_comp M.s L.u] at lc
  have bud := L.budget D.tight
  unfold Mesh.meshSurplus wallBudget wallCost Walls.surplus containerSurplus at bud
  rw [D.area] at bud
  unfold Walls.perimeter at bud
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at bud ⊢
  linarith only [lc,bud]
#print axioms Developed.area_mass

theorem Developed.height_cap (D : Developed z K listed A B M L) {a : ℝ}
    (ha : a ≤ ∑ i, L.u i) :
    2*a ≤ A + Fintype.card W + 2 - 2*Fintype.card V := by
  have hf := Finset.sum_nonneg (s := Finset.univ) fun f _ => sub_nonneg.mpr (M.area_ge f)
  linarith only [D.area_mass,ha,hf]
#print axioms Developed.height_cap

theorem Developed.reserve_cap (D : Developed z K listed A B M L) {a : ℝ}
    (ha : a ≤ ∑ i, L.u i) :
    max (0.9+(2*Real.sqrt 3-3.2)*a) (0.6+(2*Real.sqrt 3-2.6)*a)
      ≤ A+B+2-2*Fintype.card V := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp (D.mass_bound ha)
  have low : (2:ℝ) ≤ (posExcess L.defect:ℝ) := by exact_mod_cast D.lower
  exact max_le h1 (by linarith only [low,h2])
#print axioms Developed.reserve_cap
end ErdosOlerCore.Delaunay

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
open ErdosOlerCore ErdosOlerCore.Delaunay
variable {m k : ℕ} {L : ℝ}

theorem simultaneous_deficit (P : Normalized m L) (hk : 4 ≤ k)
    (hm : m = k*(k+1)/2-1) (hL : L < (k:ℝ)-1) :
    let δ := (k:ℝ)-1-L
    let z := Real.sqrt (δ-δ^2/4)
    (P.Full k ∧ 6*z + δ*(2*k-2-δ) ≤ 2 ∧
      max (0.9+(2*Real.sqrt 3-3.2)*(3*z)) (0.6+(2*Real.sqrt 3-2.6)*(3*z))
        + δ*(2*k+1-δ) ≤ 2) ∨
    (¬P.Full k ∧ 8*z + 2*δ*(2*k-2-δ) ≤ 2 ∧
      max (0.9+(2*Real.sqrt 3-3.2)*(4*z)) (0.6+(2*Real.sqrt 3-2.6)*(4*z))
        + 2*δ*(2*k-δ) ≤ 2) := by
  intro δ z
  have he : 2*(m:ℝ)+2 = (k:ℝ)^2+k := by exact_mod_cast Rhombus.two_count hk hm
  have hn : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  by_cases hf : P.Full k
  · obtain ⟨T,I,hT,hI,M,H,D,hY⟩ := P.triangle_mass hk hm hL hf
    have a := D.height_cap hY
    have b := D.reserve_cap hY
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat,hn] at a
    rw [Fintype.card_fin] at b
    refine .inl ⟨hf,?_,?_⟩
    · unfold z δ
      linarith only [a,he]
    · unfold z δ
      linarith only [b,he]
  · obtain hf'|⟨Q,_,hc,hc',_⟩ := P.select_container hk hm hL
    · exact (hf hf').elim
    obtain ⟨T,I,hT,hI,M,H,D,hY⟩ := Q.reflected_mass hk hm hL hc hc'
    have hcard : (Fintype.card Q.Copies:ℝ)+1 = (k:ℝ)^2 := by exact_mod_cast hc'
    have a := D.height_cap hY
    have b := D.reserve_cap hY
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,hn] at a
    refine .inr ⟨hf,?_,?_⟩
    · unfold z δ
      linarith only [a,hcard]
    · unfold z δ
      linarith only [b,hcard]
#print axioms simultaneous_deficit
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
