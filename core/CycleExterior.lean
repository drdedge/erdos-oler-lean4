import CycleInterior

/-! Count the exterior using a single additional face for the hole.
The extra binary coefficient is copied to all selected triangles.
Their paired sides cancel, so the resulting chain is supported on
the exterior edges together with the rim. The global Euler relation
then converts the exterior bound into the upper Euler inequality. -/

namespace ErdosOlerCore.Delaunay
noncomputable section
open Mesh
open scoped Classical
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {k : ℕ} [NeZero k]

namespace Belt
namespace Filling
variable {B : Belt M k} (F : Filling B)
variable [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]

def outside := F.linksᶜ ∪ B.edges

omit [Fintype T] [DecidableEq V] in
theorem outside_card : F.outside.card + F.links.card =
    Fintype.card (Edge I W) + k := by
  have hd : Disjoint F.linksᶜ B.edges :=
    Finset.disjoint_left.mpr fun e h t => Finset.mem_compl.mp h (F.rim_live t)
  unfold outside
  rw [Finset.card_union_of_disjoint hd,B.edges_card]
  have := Finset.card_compl_add_card F.links
  omega

#print axioms outside_card

omit [Fintype T] [DecidableEq V] in
theorem not_outside {i : I} (hi : Sum.inl i ∉ F.outside) :
    F.u (M.left i).1 ≠ 0 ∧ F.u (M.right i).1 ≠ 0 := by
  have he : Sum.inl i ∈ F.links ∧ Sum.inl i ∉ B.edges := by
    simpa [outside] using hi
  have hu := not_not.mp (mt (F.supported _).mp he.2)
  rw [faceChain,cancel_eq] at hu
  have hh : F.u (M.left i).1 ≠ 0 ∨ F.u (M.right i).1 ≠ 0 :=
    (F.links_iff _).mp he.1
  rw [hu] at hh ⊢
  exact ⟨hh.elim id id,hh.elim id id⟩

#print axioms not_outside

omit [Fintype T] [DecidableEq V] in
theorem out_wall (i : W) : Sum.inr i ∈ F.outside := by
  by_cases h : Sum.inr i ∈ F.links
  · exact Finset.mem_union_right _ ((F.supported _).mp ((F.links_iff _).mp h))
  · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)

#print axioms out_wall

omit [Fintype T] [DecidableEq V] in
theorem out_edge {c : T × Fin 3} (hc : F.u c.1 = 0) : M.edge c ∈ F.outside := by
  by_contra h
  obtain ⟨⟨i,b⟩|i,rfl⟩ := M.e.symm.surjective c
  · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl] at h
    cases b
    · exact (F.not_outside h).2 hc
    · exact (F.not_outside h).1 hc
  · simp only [edge,Equiv.apply_symm_apply,Sum.map_inr] at h
    exact h (F.out_wall i)

#print axioms out_edge

omit [Fintype I] [Fintype W] [DecidableEq V] in
theorem selected_exists : ∃ i, F.u i ≠ 0 := by
  by_contra! h
  have hn := (F.supported _).mpr ((B.mem_edges _).mpr ⟨0,rfl⟩)
  cases e : B.e 0 <;> rw [e] at hn <;> simp [faceChain,h] at hn

#print axioms selected_exists

def pack (x : Supported F.trianglesᶜ × F₂) (t : T) : F₂ :=
  if F.u t = 0 then x.1.val t else x.2

omit [Fintype I] [Fintype W] [DecidableEq V] in
theorem pack_inj : Function.Injective F.pack := by
  intro x y he
  apply Prod.ext
  · apply Subtype.ext
    funext t
    by_cases ht : F.u t = 0
    · simpa [pack,ht] using congrFun he t
    · have hn : t ∉ F.trianglesᶜ := by simp [triangles,ht]
      exact (x.1.property _ hn).trans (y.1.property _ hn).symm
  · obtain ⟨t,ht⟩ := F.selected_exists
    simpa [pack,ht] using congrFun he t

#print axioms pack_inj

omit [DecidableEq V] in
theorem pack_support (x : Supported F.trianglesᶜ × F₂) (e : Edge I W) (h : e ∉ F.outside) :
    M.faceChain (F.pack x) e = 0 := by
  cases e with
  | inl i =>
    obtain ⟨hl,hr⟩ := F.not_outside h
    simp [faceChain,pack,hl,hr,self_cancel]
  | inr i => exact (h (F.out_wall i)).elim

#print axioms pack_support

variable [Fintype V] (H : L.Tight)

include H in
theorem exterior_reach (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) :
    ∀ v ∈ F.innerᶜ, M.Reached F.outside (B.p 0) v := by
  let P (v : V) := M.Reached F.outside (B.p 0) v ∨ v ∈ F.inner
  have hr (i : Fin k) : M.Reached F.outside (B.p 0) (B.p i) := by
    have hs (j : Fin k) (h : M.Reached F.outside (B.p 0) (B.p j)) :
        M.Reached F.outside (B.p 0) (B.p (j+1)) :=
      h.step (B.c j) (Finset.mem_union_right _ ((B.mem_edges _).mpr ⟨j,rfl⟩)) (B.sides j)
    have hm (m : ℕ) : ∀ j : Fin k, j.val = m → M.Reached F.outside (B.p 0) (B.p j) := by
      induction m with
      | zero => intro j hj; rw [show j = 0 from Fin.ext hj]; exact reach_start
      | succ m ih =>
        intro j hj
        let a : Fin k := ⟨m,by omega⟩
        have he : a + (1 : Fin k) = j := by
          have hk := B.wide
          rw [Fin.ext_iff,Fin.val_add]
          change (m + 1%k)%k = j.val
          rw [Nat.mod_eq_of_lt (by omega : 1 < k),Nat.mod_eq_of_lt (by omega),hj]
        rw [← he]; exact hs a (ih a rfl)
    exact hm _ i rfl
  have step : ∀ x y : V, M.Adj x y → P x → P y := by
    rintro x y ⟨c,hc⟩ hx
    by_cases hy : y ∈ B.rim
    · obtain ⟨i,rfl⟩ := (B.mem_rim _).mp hy
      exact .inl (hr i)
    by_cases ht : F.u c.1 = 0
    · have hn : x ∉ F.inner := by
        intro h
        rcases hc with ⟨h1,_⟩|⟨_,h1⟩
        · exact F.inner_live H (c := (c.1,c.2+1)) (by rw [(M.rotate_one c).1,h1]; exact h) ht
        · exact F.inner_live H (c := (c.1,c.2+2)) (by rw [(M.rotate_two c).1,h1]; exact h) ht
      exact .inl ((hx.resolve_right hn).step c (F.out_edge ht) hc)
    · apply Or.inr
      apply (F.inner_iff _).mpr
      refine ⟨hy,?_⟩
      rcases hc with ⟨_,h1⟩|⟨h1,_⟩
      · exact ⟨(c.1,c.2+2),(M.rotate_two c).1.trans h1,ht⟩
      · exact ⟨(c.1,c.2+1),(M.rotate_one c).1.trans h1,ht⟩
  exact fun v hv => (M.connected cycle P step _ v (.inl (hr 0))).resolve_right (Finset.mem_compl.mp hv)

#print axioms exterior_reach

include H in
theorem exterior_count (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) :
    F.trianglesᶜ.card + F.innerᶜ.card ≤ F.outside.card := by
  choose y hy using lift_chain (F.exterior_reach H cycle)
  let f (p : (Supported F.trianglesᶜ × F₂) × Supported F.innerᶜ) : Supported F.outside × F₂ :=
    (⟨M.faceChain (F.pack p.1) + (y p.2).1.val,fun e he =>
      by simp [F.pack_support p.1 e he,(y p.2).1.property e he]⟩,(y p.2).2)
  have read (p : (Supported F.trianglesᶜ × F₂) × Supported F.innerᶜ) :
      M.boundaryMap (f p).1.val + (f p).2 • atom (B.p 0) = p.2.val := by
    simp only [f,map_add,M.cycle_boundary,zero_add]
    exact hy _
  have hi : Function.Injective f := by
    rintro ⟨p,x⟩ ⟨q,z⟩ e
    have ex : x = z := by
      apply Subtype.ext
      exact (read (p,x)).symm.trans (by rw [e,read])
    subst z
    have ev := congrArg (fun p : Supported F.outside × F₂ => p.1.val) e
    change M.faceChain (F.pack p) + (y x).1.val = M.faceChain (F.pack q) + (y x).1.val at ev
    have := F.pack_inj (M.faceChain_inj (add_right_cancel ev))
    rw [this]
  have ht := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,card_supported,card_supported,
    card_supported,ZMod.card,← pow_succ,← pow_add,← pow_succ] at ht
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
  omega

#print axioms exterior_count

include H in
theorem euler_upper (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) :
    F.triangles.card + 2 ≤ 2*F.inner.card + k := by
  have hg : Fintype.card T + Fintype.card V = Fintype.card (Edge I W) + 1 := by
    have h1 := Fintype.card_congr M.e
    have h2 := (L.counts H.turns H.surplus).1
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h1
    unfold Edge
    rw [Fintype.card_sum]
    omega
  have h1 := F.exterior_count H cycle
  have h2 := F.count
  have h3 := F.outside_card
  have h4 := Finset.card_compl_add_card F.triangles
  have h5 := Finset.card_compl_add_card F.inner
  omega

#print axioms euler_upper
end Filling

end Belt
end
end ErdosOlerCore.Delaunay
