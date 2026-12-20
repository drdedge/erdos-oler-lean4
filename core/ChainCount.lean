import HighGeometry

/-! Cellular chains with coefficients modulo two. The signed area
identity rules out a nonempty closed collection of triangles. -/
namespace ErdosOlerCore.Delaunay
noncomputable section
namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)
variable [Fintype T] [Fintype I] [Fintype W]

theorem no_closed (C : T → Prop)
    (he : ∀ i, C (M.left i).1 ↔ C (M.right i).1)
    (hw : ∀ i, ¬ C (M.link i).1) : ∀ t, ¬ C t := by
  classical
  let f : T × Fin 3 → ℝ := fun c => if C c.1 then M.sideArea c else 0
  have hs := Equiv.sum_comp M.e.symm f
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_bool] at hs
  change (∑ i, (f (M.left i)+f (M.right i))) +
    (∑ i, f (M.link i)) = ∑ i, ∑ j, f (i,j) at hs
  have hh (i : I) : f (M.left i)+f (M.right i) = 0 := by
    by_cases h : C (M.left i).1
    · simp [f,h,(he i).mp h,M.reversed_area]
    · simp [f,h,mt (he i).mpr h]
  have hz (i : T) : (∑ j, f (i,j)) =
      if C i then M.area i * Real.sqrt 3 / 4 else 0 := by
    by_cases h : C i <;> simp [f,h,M.face_area_sum]
  have hk (i : W) : f (M.link i) = 0 := by simp [f,hw]
  simp only [hh,hk,hz,Finset.sum_const_zero,zero_add] at hs
  intro t ht
  have hp (i : T) : 0 < M.area i * Real.sqrt 3 / 4 := by
    have h := M.area_ge i
    positivity
  exact hs.not_lt (Finset.sum_pos' (fun i _ => by split; exact (hp i).le; exact le_rfl)
    ⟨t,Finset.mem_univ _,by simpa only [ht,ite_true] using hp t⟩)

#print axioms no_closed

abbrev F₂ := ZMod 2

theorem self_cancel (x : F₂) : x + x = 0 := by revert x; decide

#print axioms self_cancel

theorem cancel_eq {x y : F₂} : x + y = 0 ↔ x = y := by revert x y; decide

#print axioms cancel_eq

abbrev Edge (I W : Type*) := I ⊕ W

def edge (c : T × Fin 3) : Edge I W :=
  Sum.map Prod.fst id (M.e c)

def ends : Edge I W → V × V
  | .inl i => (M.src (M.left i),M.dst (M.left i))
  | .inr i => (M.src (M.link i),M.dst (M.link i))

def faceChain (u : T → F₂) : Edge I W → F₂
  | .inl i => u (M.left i).1 + u (M.right i).1
  | .inr i => u (M.link i).1

theorem faceChain_inj : Function.Injective M.faceChain := by
  intro u v he
  have hn := M.no_closed (fun i => u i ≠ v i)
    (fun i => by
      have h : u (M.left i).1 + u (M.right i).1 =
          v (M.left i).1 + v (M.right i).1 := congrFun he (.inl i)
      exact not_congr ⟨fun h1 => by rw [h1] at h; exact add_left_cancel h,
        fun h1 => by rw [h1] at h; exact add_right_cancel h⟩)
    (fun i => not_not.mpr (congrFun he (.inr i)))
  exact funext fun t => not_not.mp (hn t)

#print axioms faceChain_inj


variable [DecidableEq V]

def atom (a : V) : V → F₂ := Pi.single a 1

def endsVec (e : Edge I W) : V → F₂ :=
  atom (M.ends e).1 + atom (M.ends e).2

omit [Fintype I] [Fintype W] [Fintype T] in
theorem edgeVec (c : T × Fin 3) :
    M.endsVec (M.edge c) = atom (M.src c) + atom (M.dst c) := by
  obtain ⟨⟨i,b⟩|i,rfl⟩ := M.e.symm.surjective c
  · cases b
    · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl,endsVec,ends]
      change _ = atom (M.src (M.right i)) + atom (M.dst (M.right i))
      rw [M.src_right,M.dst_right,add_comm]
    · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl,endsVec,ends]
      rfl
  · simp only [edge,Equiv.apply_symm_apply,Sum.map_inr,endsVec,ends]
    rfl

#print axioms edgeVec

def boundaryMap : (Edge I W → F₂) →ₗ[F₂] (V → F₂) where
  toFun u := ∑ i, u i • M.endsVec i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

omit [Fintype T] in
theorem edge_boundary [DecidableEq I] [DecidableEq W] (c : T × Fin 3) :
    M.boundaryMap (atom (M.edge c)) = atom (M.src c) + atom (M.dst c) := by
  change (∑ i, atom (M.edge c) i • M.endsVec i) = _
  simp only [atom,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  exact M.edgeVec _

#print axioms edge_boundary

theorem cycle_boundary (u : T → F₂) : M.boundaryMap (M.faceChain u) = 0 := by
  let f : T × Fin 3 → V → F₂ := fun c => u c.1 • (atom (M.src c) + atom (M.dst c))
  have h (i : T) : ∑ j, f (i,j) = 0 := by
    rw [Fin.sum_univ_three]
    change u i • (atom (M.p (i,1)) + atom (M.p (i,2))) +
      u i • (atom (M.p (i,2)) + atom (M.p (i,0))) +
      u i • (atom (M.p (i,0)) + atom (M.p (i,1))) = 0
    rw [← smul_add,← smul_add]
    have hc (a b c : V → F₂) : a+b+(b+c)+(c+a) = 0 := by
      have hq (x : V → F₂) : x+x = 0 := funext fun i => self_cancel _
      rw [show a+b+(b+c)+(c+a) = (a+a)+(b+b)+(c+c) by abel,hq a,hq b,hq c,zero_add,zero_add]
    rw [hc,smul_zero]
  have hs := Equiv.sum_comp M.e.symm f
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_bool,h,Finset.sum_const_zero] at hs
  change (∑ i, (f (M.left i)+f (M.right i))) + (∑ i, f (M.link i)) = 0 at hs
  change (∑ i, M.faceChain u i • M.endsVec i) = 0
  rw [Fintype.sum_sum_type]
  simpa only [f,M.src_right,M.dst_right,
    show ∀ i, atom (M.dst (M.left i)) + atom (M.src (M.left i)) =
      atom (M.src (M.left i)) + atom (M.dst (M.left i)) from fun _ => add_comm _ _,
    faceChain,endsVec,ends,add_smul] using hs

#print axioms cycle_boundary


def Supported {A : Type*} (s : Finset A) := {f : A → F₂ // ∀ a ∉ s, f a = 0}

def supportedEquiv {A : Type*} (s : Finset A) : Supported s ≃ (↥s → F₂) := by
  classical
  exact {
    toFun := fun f x => f.val x
    invFun := fun g => ⟨fun a => if h : a ∈ s then g ⟨a,h⟩ else 0,by
      intro a ha; simp [ha]⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx,f.property x hx]
    right_inv := by intro g; funext x; simp }

instance {A : Type*} (s : Finset A) : Fintype (Supported s) :=
  by
    classical
    exact Fintype.ofEquiv _ (supportedEquiv s).symm

theorem card_supported {A : Type*} (s : Finset A) : Fintype.card (Supported s) = 2^s.card := by
  classical
  rw [Fintype.card_congr (supportedEquiv s),Fintype.card_fun,Fintype.card_coe,ZMod.card]

#print axioms card_supported

def Reached (A : Finset (Edge I W)) (base v : V) : Prop :=
  ∃ f : Supported A, M.boundaryMap f.val + atom base = atom v

variable {M} {A : Finset (Edge I W)} {base v w : V}

omit [Fintype T] in
theorem reach_start : M.Reached A base base :=
  ⟨⟨0,fun _ _ => rfl⟩,by simp⟩

#print axioms reach_start

omit [Fintype T] in
theorem Reached.step (hv : M.Reached A base v) (c : T × Fin 3)
    (he : M.edge c ∈ A) (hd : (M.src c = v ∧ M.dst c = w) ∨ (M.src c = w ∧ M.dst c = v)) :
    M.Reached A base w := by
  classical
  obtain ⟨f,hf⟩ := hv
  refine ⟨⟨f.val + atom (M.edge c),?_⟩,?_⟩
  · intro e hn
    have hne : e ≠ M.edge c := fun h => hn (h.symm ▸ he)
    simp [f.property e hn,atom,hne]
  change M.boundaryMap (f.val + atom (M.edge c)) + _ = _
  have h : M.boundaryMap (atom (M.edge c)) = atom v + atom w := by
    rw [edge_boundary]
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact add_comm _ _
  rw [map_add,h,add_right_comm,hf,← add_assoc]
  have hz : atom v + atom v = 0 := funext fun _ => self_cancel _
  rw [hz,zero_add]

#print axioms Reached.step

variable {X : Finset V} {D : Finset T}

omit [Fintype T] in
theorem lift_chain (hR : ∀ v ∈ X, M.Reached A base v) (x : Supported X) :
    ∃ y : Supported A × F₂, M.boundaryMap y.1.val + y.2 • atom base = x.val := by
  classical
  choose f hf using (fun v : ↥X => hR v v.property)
  let g := fun i : ↥X => x.val i
  let y := ∑ i, g i • (f i).val
  have hy : ∀ e ∉ A, y e = 0 := by
    intro e he
    simp [y,Finset.sum_apply,fun i => (f i).property e he]
  refine ⟨(⟨y,hy⟩,∑ i, g i),?_⟩
  change M.boundaryMap y + (∑ i, g i) • atom base = x.val
  dsimp [y]
  rw [map_sum,Finset.sum_smul,← Finset.sum_add_distrib]
  simp only [map_smul,← smul_add,hf]
  change (∑ i : ↥X, x.val i • atom (i:V)) = _
  rw [← Finset.sum_subtype X (fun i => Iff.rfl) (fun i => x.val i • atom i)]
  funext i
  by_cases hi : i ∈ X <;> simp [Finset.sum_apply,atom,Pi.single_apply,hi,
    show i ∉ X → x.val i = 0 from x.property i]

#print axioms lift_chain


def Fits (M : Mesh V T I W) (D : Finset T) (A : Finset (Edge I W)) : Prop :=
  ∀ u : Supported D, ∀ e ∉ A, M.faceChain u.val e = 0

theorem coding (hR : ∀ v ∈ X, M.Reached A base v) (hF : M.Fits D A) :
    ∃ f : Supported D × Supported X → Supported A × F₂, Function.Injective f ∧
      ∀ z : Supported A × F₂, z.2 = 0 → M.boundaryMap z.1.val = 0 →
        z ∈ Set.range f → ∃ u : T → F₂, M.faceChain u = z.1.val := by
  classical
  choose y hy using lift_chain hR
  let lift (x : Supported X) : Supported A × F₂ :=
    if x.val = 0 then (⟨0,fun _ _ => rfl⟩,0) else y x
  have hl (x : Supported X) :
      M.boundaryMap (lift x).1.val + (lift x).2 • atom base = x.val := by
    dsimp [lift]
    split
    · next h => simp [h]
    · exact hy x
  let f (p : Supported D × Supported X) : Supported A × F₂ :=
    (⟨M.faceChain p.1.val + (lift p.2).1.val,fun e he =>
      by simp [hF p.1 e he,(lift p.2).1.property e he]⟩,(lift p.2).2)
  have read (p : Supported D × Supported X) :
      M.boundaryMap (f p).1.val + (f p).2 • atom base = p.2.val := by
    simp only [f,map_add,M.cycle_boundary,zero_add]
    exact hl _
  refine ⟨f,?_,?_⟩
  · rintro ⟨p,x⟩ ⟨q,z⟩ e
    have ex : x = z := by
      apply Subtype.ext
      exact (read (p,x)).symm.trans (by rw [e,read])
    subst z
    have ev := congrArg (fun p : Supported A × F₂ => p.1.val) e
    change M.faceChain p.val + (lift x).1.val = M.faceChain q.val + (lift x).1.val at ev
    have : p = q := Subtype.ext (M.faceChain_inj (add_right_cancel ev))
    rw [this]
  · rintro _ hz he ⟨p,rfl⟩
    have hp : p.2.val = 0 := by rw [← read p,he,hz,zero_smul,zero_add]
    exact ⟨p.1.val,by simp [f,lift,hp]⟩

#print axioms coding

theorem disk_inequality (hR : ∀ v ∈ X, M.Reached A base v) (hF : M.Fits D A) :
    D.card + X.card ≤ A.card + 1 := by
  obtain ⟨f,hi,_⟩ := coding hR hF
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_prod,card_supported,card_supported,card_supported,
    ZMod.card,← pow_add,← pow_succ] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

#print axioms disk_inequality

variable [Fintype V]

theorem fill_cycle {L : Walls M} (H : L.Tight)
    (connected : ∀ R : V → Prop, (∀ a b, M.Adj a b → R a → R b) → ∀ a b, R a → R b)
    (base : V) (u : Edge I W → F₂) (hu : M.boundaryMap u = 0) :
    ∃ x : T → F₂, M.faceChain x = u := by
  classical
  have hr : ∀ v ∈ Finset.univ, M.Reached Finset.univ base v := by
    intro v _
    refine connected _ ?_ base v reach_start
    rintro a b ⟨c,hc⟩ h
    exact h.step c (Finset.mem_univ _) hc
  have hf : M.Fits Finset.univ Finset.univ := fun _ e hn => False.elim (hn (Finset.mem_univ e))
  obtain ⟨f,hi,hs⟩ := coding hr hf
  have hn : Fintype.card T + Fintype.card V = Fintype.card (Edge I W) + 1 := by
    have h1 := Fintype.card_congr M.e
    have h2 := (L.counts H.turns H.surplus).1
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h1
    unfold Edge
    rw [Fintype.card_sum]
    omega
  have hsur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by
    rw [Fintype.card_prod,Fintype.card_prod,card_supported,card_supported,card_supported,
      ZMod.card,← pow_add,← pow_succ,Finset.card_univ,Finset.card_univ,Finset.card_univ,hn]⟩
  let z : Supported (Finset.univ : Finset (Edge I W)) × F₂ :=
    (⟨u,by simp⟩,0)
  exact hs z rfl hu (hsur.2 z)

#print axioms fill_cycle

end Mesh
end
end ErdosOlerCore.Delaunay
