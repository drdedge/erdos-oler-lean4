import CutArea

/-!
# A potential for a cut joining two opposite unit defects

The two developed banks differ by a 60° rotation and a translation.
Subtract the norm of the translation from the determinant potential
to make it vanish wherever the banks coincide. The resulting function
depends only on the signed difference of two point masses.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section

namespace Seam

def potential (p q : Eis) := eisCross q (rot60 p) - hexNorm (q - rot60 p)

theorem diagonal (p : Eis) : potential p p = 0 := by
  simp only [potential,eisCross,hexNorm,rot60,Prod.fst_sub,Prod.snd_sub]
  ring

#print axioms diagonal

theorem difference {p q r s : Eis} (h : s-q = rot60 (r-p)) :
    eisCross p r - eisCross q s = potential p q - potential r s := by
  rw [sub_eq_iff_eq_add.mp h]
  simp only [potential,eisCross,hexNorm,rot60,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  ring

#print axioms difference

abbrev Mass := Eis → ℤ

def delta (p : Eis) : Mass := Pi.single p 1

def pair (p q : Eis) := delta p - delta q

theorem determines {p q r s : Eis} (h : pair p q = pair r s) : potential p q = potential r s := by
  have hp := congrFun h p
  have hq := congrFun h q
  have hr := congrFun h r
  by_cases e : p = q
  · subst q
    have rs : r = s := by
      by_contra ne
      simp [pair,delta,Pi.single_apply,ne] at hr
    rw [rs,diagonal,diagonal]
  have pr : p = r := by
    by_contra ne
    simp [pair,delta,Pi.single_apply,e,ne] at hp
    split at hp <;> omega
  subst r
  have qs : q = s := by
    by_contra ne
    simp [pair,delta,Ne.symm e,ne] at hq
  rw [qs]

#print axioms determines

open scoped Classical in
def energy (m : Mass) :=
  if h : ∃ a : Eis × Eis, pair a.1 a.2 = m then potential h.choose.1 h.choose.2 else 0

theorem energy_pair (p q : Eis) : energy (pair p q) = potential p q := by
  have h : ∃ a : Eis × Eis, pair a.1 a.2 = pair p q := ⟨(p,q),rfl⟩
  rw [energy,dite_eq_left h]
  exact determines h.choose_spec

#print axioms energy_pair

theorem energy_zero : energy 0 = 0 := by
  have e := energy_pair 0 0
  rw [diagonal,pair,sub_self] at e
  exact e

#print axioms energy_zero

variable {V N : Type*} [DecidableEq V] [Fintype N]

theorem point_eval (f : N → V) (hf : Function.Injective f) (a : N → Mass) (v : V) :
    energy ((∑ i, Pi.single (M := fun _ => Mass) (f i) (a i)) v) =
      (∑ i, Pi.single (M := fun _ => ℤ) (f i) (energy (a i))) v := by
  classical
  rw [Finset.sum_apply,Finset.sum_apply]
  by_cases hv : v ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hv
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same,Pi.single_eq_same]
    · intro j _ ne
      exact Pi.single_eq_of_ne (hf.ne ne.symm) _
    · intro j _ ne
      exact Pi.single_eq_of_ne (hf.ne ne.symm) _
  have ne (i : N) : v ≠ f i := fun h => hv ⟨i,h.symm⟩
  simp [ne,energy_zero]

#print axioms point_eval

theorem telescope [Fintype V] {f g : N → V}
    (hf : Function.Injective f) (hg : Function.Injective g) (a b : N → Mass)
    (h : ∑ i, flux (f i) (g i) (a i) (b i) = 0) :
    ∑ i, (energy (a i) - energy (b i)) = 0 := by
  simp only [flux,Finset.sum_sub_distrib,sub_eq_zero] at h
  have he : ∑ i, Pi.single (M := fun _ => ℤ) (f i) (energy (a i)) =
      ∑ i, Pi.single (M := fun _ => ℤ) (g i) (energy (b i)) := by
    funext v
    rw [← point_eval f hf a,← point_eval g hg b,h]
  have hs := congrArg (fun x : V → ℤ => ∑ v, x v) he
  simp only [Finset.sum_apply] at hs
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := V))] at hs
  simpa [Pi.single_apply,Finset.sum_sub_distrib] using sub_eq_zero.mpr hs

#print axioms telescope
end Seam
end
end ErdosOlerCore.Delaunay.Mesh
