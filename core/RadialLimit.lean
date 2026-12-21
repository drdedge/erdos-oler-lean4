import Radial
import LimitContacts

/-!
# A marked outward contact at the limiting side length

The blocker can change with the packing. A recurrent blocker still gains
at least one unit of squared radius at the limit. Wall membership is tested
against the frozen pattern, so new wall contacts need a blocker too.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Filter Topology Finset

variable {m k : ℕ}

def MarkedRadial (D : ℝ) (X Y : Fin m → ℝ) (g : Pattern m) : Prop :=
  ∀ i, i ∉ g.1 → i ∉ g.2.1 → i ∉ g.2.2.1 →
    ∃ j, ((i,j) ∈ g.2.2.2 ∨ (j,i) ∈ g.2.2.2) ∧
      (X i-X j)^2+(Y i-Y j)^2 = 1 ∧
      Active.rho D X Y i + 1 ≤ Active.rho D X Y j

theorem Frozen.rho_limit (F : Frozen k m) (i : Fin m) :
    Tendsto (fun t => Active.rho (F.length t) (F.packing t).x (F.packing t).y i)
      atTop (𝓝 (Active.rho ((k:ℝ)-1) F.X F.Y i)) :=
  (((F.hx i).sub (F.hl.div_const 2)).pow 2).add
    (((F.hy i).sub ((F.hl.const_mul (Real.sqrt 3)).div_const 6)).pow 2)
#print axioms Frozen.rho_limit

theorem Frozen.radial (F : Frozen k m) :
    MarkedRadial ((k:ℝ)-1) F.X F.Y (pattern (F.packing 0)) := by
  intro i hb hl hr
  let R (t : ℕ) := Active.rho (F.length t) (F.packing t).x (F.packing t).y
  let G := (pattern (F.packing 0)).2.2.2
  have h (t : ℕ) : ∃ j, ((i,j) ∈ G ∨ (j,i) ∈ G) ∧ R t i + 1 ≤ R t j := by
    obtain ⟨p,q,r,_,hp,_,hq,hrx,hry,hpeak,_⟩ := (F.critical t).pins
    rw [← F.fixed t] at hb hl hr
    have hn : ¬Active.terminal (F.length t) (F.packing t).x (F.packing t).y p q r i := by
      rintro ((e|e|e)|⟨s,u,hw⟩)
      · exact hb (mem_filter.mpr ⟨mem_univ _,e.symm ▸ hp⟩)
      · exact hb (mem_filter.mpr ⟨mem_univ _,e.symm ▸ hq⟩)
      · apply hl
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [e,hry,hrx]
        ring
      · rcases hw with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
        · exact hb (mem_filter.mpr ⟨mem_univ _,he⟩)
        · exact hl (mem_filter.mpr ⟨mem_univ _,he⟩)
        · exact hr (mem_filter.mpr ⟨mem_univ _,he⟩)
    obtain ⟨j,he,hj,_⟩ := Active.outward_step hpeak i hn
    refine ⟨j,?_,hj⟩
    unfold G
    rw [← F.fixed t]
    rcases lt_trichotomy i j with hij|hij|hij
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hij,Or.inl (mem_univ _),he⟩)
    · subst j
      norm_num at he
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _,hij,Or.inl (mem_univ _),?_⟩)
      dsimp only
      linarith only [he]
  obtain ⟨j,hj⟩ := frequently_exists.mp (Eventually.of_forall (f := atTop) h).frequently
  obtain ⟨_,hg,_⟩ := hj.exists
  refine ⟨j,hg,?_,le_of_tendsto_of_tendsto_of_frequently
    ((F.rho_limit i).add_const 1) (F.rho_limit j) (hj.mono fun _ ht => ht.2)⟩
  obtain ⟨T⟩ := F.test
  rcases hg with hg|hg
  · exact (T.pairEq i j hg).1
  · linarith only [(T.pairEq j i hg).1]
#print axioms Frozen.radial
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
