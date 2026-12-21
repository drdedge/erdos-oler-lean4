import MeshFlow

/-!
# Integral and modular cycles on the mesh

A flow of zero divergence on the disk, including its boundary, is
the difference of adjacent face potentials with exterior potential
zero. The finite coefficient case follows by counting. For integers,
propagate simultaneous lifts of all the modular potentials from the
boundary. This requires no choice of a spanning tree.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
  [DecidableEq V] [Fintype V] [Fintype T] [Fintype I] [Fintype W]
  {A : Type*} [AddCommGroup A]

theorem prescribe_div (M : Mesh V T I W) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (base : V) (x : V → A) :
    ∃ f, M.divMap f = x - Pi.single base (∑ i, x i) := by
  choose g h using fun i => M.path_flow cycle i base (x i)
  refine ⟨∑ i, g i,?_⟩
  rw [map_sum]
  simp_rw [h,flow]
  funext a
  simp only [Finset.sum_apply,Pi.sub_apply,Finset.sum_sub_distrib,Finset.sum_pi_single,
    Finset.mem_univ,ite_true]
  by_cases e : a = base <;> simp [e]

#print axioms prescribe_div

theorem fill_finite [Fintype A] (H : L.Tight)
    (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) (base : V)
    (u : Edge I W → A) (hu : M.divMap u = 0) :
    ∃ x : T → A, M.faceMap x = u := by
  classical
  choose g h using M.prescribe_div (A := A) cycle base
  let f : (T → A) × (V → A) → (Edge I W → A) × A :=
    fun p => (M.faceMap p.1 + g p.2 - g 0, ∑ v, p.2 v)
  have eval (b : T → A) (x : V → A) :
      M.divMap (f (b,x)).1 = x - Pi.single base (f (b,x)).2 := by
    simp [f,map_sub,map_add,M.boundary_zero,h]
  have inj : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨c,y⟩ e
    have hx := eval b x
    rw [e,eval] at hx
    obtain rfl : y = x := sub_left_inj.mp hx
    have eq := congrArg Prod.fst e
    simp only [f,sub_left_inj,add_left_inj] at eq
    rw [M.faceMap_inj eq]
  have hn : Fintype.card T + Fintype.card V = Fintype.card (Edge I W) + 1 := by
    have h1 := Fintype.card_congr M.e
    have h2 := (L.counts H.turns H.surplus).1
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h1
    unfold Edge
    rw [Fintype.card_sum]
    omega
  have sur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,
      ← pow_add,hn,pow_succ]⟩
  obtain ⟨⟨b,x⟩,e⟩ := sur.2 (u,0)
  have hx := eval b x
  rw [e] at hx
  obtain rfl : x = 0 := by simpa [hu,eq_comm] using hx
  exact ⟨b,by simpa [f] using congrArg Prod.fst e⟩

#print axioms fill_finite

omit [Fintype T] [Fintype V] in
theorem div_apply (M : Mesh V T I W) (u : Edge I W → A) (v : V) :
    M.divMap u v = ∑ i, ((if v = (M.ends i).1 then u i else 0) -
      (if v = (M.ends i).2 then u i else 0)) := by
  simp [divMap,flow,Finset.sum_apply,Pi.single_apply]

#print axioms div_apply

omit [Fintype T] [Fintype V] in
theorem div_comp {B : Type*} [AddCommGroup B] (M : Mesh V T I W)
    (g : A →+ B) {u : Edge I W → A} (hu : M.divMap u = 0) :
    M.divMap (g ∘ u) = 0 := by
  funext v
  have hv := congrArg g (congrFun hu v)
  rw [M.div_apply] at hv ⊢
  simpa [map_sum,map_sub,apply_ite g] using hv

#print axioms div_comp

theorem fill_int (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (base : V) (u : Edge I W → ℤ) (hu : M.divMap u = 0) :
    ∃ x : T → ℤ, M.faceMap x = u := by
  let cast (n : ℕ) := (Int.castRingHom (ZMod (n+1))).toAddMonoidHom
  choose y hy using fun n => fill_finite H cycle base (cast n ∘ u) (M.div_comp (cast n) hu)
  let C (t : T) := ∃ x : ℤ, ∀ n : ℕ, y n t = x
  have he (i : I) : C (M.left i).1 ↔ C (M.right i).1 := by
    have e (n : ℕ) : y n (M.left i).1 - y n (M.right i).1 = (u (.inl i) : ZMod (n+1)) :=
      congrFun (hy n) (.inl i)
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨a - u (.inl i),fun n => ?_⟩
      rw [Int.cast_sub,← ha n,← e n,sub_sub_cancel]
    · rintro ⟨b,hb⟩
      refine ⟨u (.inl i) + b,fun n => ?_⟩
      rw [Int.cast_add,← hb n,← e n,sub_add_cancel]
  have hw (i : W) : C (M.link i).1 := ⟨u (.inr i),fun n => congrFun (hy n) (.inr i)⟩
  have all (t) : C t := not_not.mp
    (M.no_closed (fun s => ¬ C s) (fun i => not_congr (he i)) (fun i => not_not.mpr (hw i)) t)
  unfold C at all
  choose x hx using all
  refine ⟨x,?_⟩
  funext i
  let n := (u i - M.faceMap x i).natAbs
  have e : ((M.faceMap x i : ℤ) : ZMod (n+1)) = (u i : ZMod (n+1)) := by
    change _ = (cast n ∘ u) i
    rw [← hy n]
    cases i <;> simp [faceMap,hx]
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  exact (sub_eq_zero.mp hz).symm

#print axioms fill_int

theorem fill_eis (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (base : V) (u : Edge I W → Eis) (hu : M.divMap u = 0) :
    ∃ x : T → Eis, M.faceMap x = u := by
  obtain ⟨x,hx⟩ := fill_int H cycle base _ (M.div_comp (AddMonoidHom.fst ℤ ℤ) hu)
  obtain ⟨y,hy⟩ := fill_int H cycle base _ (M.div_comp (AddMonoidHom.snd ℤ ℤ) hu)
  refine ⟨fun t => (x t,y t),?_⟩
  funext i
  have a := congrFun hx i
  have b := congrFun hy i
  cases i <;> exact Prod.ext a b

#print axioms fill_eis
end
end ErdosOlerCore.Delaunay.Mesh
