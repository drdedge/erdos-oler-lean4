import DoubleStrip

/-! Wang, Yue and Zeng, §§5–7. Signed areas of the two banks of a cut
are computed in a single lattice frame. The post-flip development itself
is a geometric input. Parallel interior edges are allowed. -/

namespace ErdosOlerCore.HighDefect.FlipDeficit
open Delaunay
noncomputable section

/-- Face sides are paired in the interior, on the exterior boundary,
or on one of the two banks of an edge path. -/
structure CutDisk (T W : Type*) (n : ℕ) where
  m : ℕ
  e : (T × Fin 3) ≃ ((Fin m × Bool) ⊕ W ⊕ (Fin n × Bool))
  g : T × Fin 3 → ℤ
  unit : ∀ t, ∑ i, g (t,i) = 1
  paired : ∀ i, g (e.symm (.inl (i,true))) + g (e.symm (.inl (i,false))) = 0

namespace CutDisk
variable {T W : Type*} {n : ℕ} (D : CutDisk T W n)

def bank (i : Fin n) (b : Bool) : ℤ := D.g (D.e.symm (.inr (.inr (i,b))))

variable [Fintype W]

def outer : ℤ := ∑ i : W, D.g (D.e.symm (.inr (.inl i)))

theorem balance [Fintype T] :
    D.outer + ∑ i, (D.bank i true + D.bank i false) = Fintype.card T := by
  have h := Equiv.sum_comp D.e.symm D.g
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_bool,D.paired,Finset.sum_const_zero,zero_add,D.unit,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,outer,bank] using h

#print axioms balance

/-- Clockwise rotation about the degree-five tip. -/
def turn (p z : Eis) : Eis := p + ((z-p) - rot60 (z-p))

/-- Area difference on each edge is the change of a linear potential. -/
theorem jump (p z w : Eis) :
    eisCross (turn p w) (turn p z) + eisCross z w = eisCross (rot60 p) (z - rot60 z) -
      eisCross (rot60 p) (w - rot60 w) := by
  simp only [turn,eisCross,rot60,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

#print axioms jump

/-- The n = 0 case covers an uncut disk. -/
def Leg : Prop := ∃ z : Fin (n+1) → Eis, z 0 = 0 ∧
  ∀ i : Fin n,
    D.bank i true = eisCross (turn (z (Fin.last n)) (z i.castSucc))
      (turn (z (Fin.last n)) (z i.succ)) ∧
    D.bank i false = eisCross (z i.succ) (z i.castSucc)

theorem norm_ne_two (p : Eis) : hexNorm p ≠ 2 := by
  intro h
  have e : (p.1-p.2)^2 = 2 - 3*p.1*p.2 := by unfold hexNorm at h; linarith
  have hsq : ∀ x : ZMod 3, x^2 ≠ 2 := by decide
  apply hsq ((p.1-p.2 : ℤ) : ZMod 3)
  rw [← Int.cast_pow,e]
  push_cast
  have zero : (3 : ZMod 3) = 0 := by decide
  rw [zero,zero_mul,zero_mul,sub_zero]

#print axioms norm_ne_two

theorem obstruction [Fintype T] (leg : D.Leg) :
    D.outer ≠ (Fintype.card T : ℤ) + 2 := by
  obtain ⟨z,hz,h⟩ := leg
  let p := z (Fin.last n)
  let f (i : Fin (n+1)) := eisCross (rot60 p) (z i - rot60 (z i))
  have he (i : Fin n) : D.bank i true + D.bank i false =
      f i.succ - f i.castSucc := by
    rw [(h i).1,(h i).2]
    exact jump p _ _
  have s := D.balance
  simp_rw [he] at s
  rw [Finset.sum_sub_distrib] at s
  have hsplit := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have h0 : f 0 = 0 := by simp [f,hz,eisCross,rot60]
  have h1 : f (Fin.last n) = -hexNorm p := by
    change eisCross (rot60 p) (p - rot60 p) = _
    simp only [eisCross,rot60,hexNorm,Prod.fst_sub,Prod.snd_sub]
    ring
  intro ho
  apply norm_ne_two p
  omega

#print axioms obstruction
end CutDisk

section Mass
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem concentrated (d : V → ℤ) (mass : posExcess d = 1) :
    ∃ a, ∀ x, max (d x) 0 = if x = a then 1 else 0 := by
  unfold posExcess at mass
  obtain ⟨a,ha⟩ : ∃ a, 0 < d a := by
    by_contra! h
    have hz : ∑ x, max (d x) 0 = 0 := Finset.sum_eq_zero fun x _ => max_eq_right (h x)
    omega
  have hs : (∑ x, (max (d x) 0 - (if x = a then 1 else 0))) = 0 := by
    rw [Finset.sum_sub_distrib,mass]
    simp
  have hn (x : V) : 0 ≤ max (d x) 0 - (if x = a then 1 else 0) := by
    split
    · subst x; omega
    · omega
  refine ⟨a, fun x => sub_eq_zero.mp ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hn x)).mp hs x (Finset.mem_univ _)

#print axioms concentrated

/-- The only possibilities below the threshold are a regular disk
or a single seven-five pair. -/
def Small (d : V → ℤ) : Prop :=
  (∀ x, d x = 0) ∨ ∃ a b : V, a ≠ b ∧
    ∀ x, d x = (if x = a then 1 else 0) - (if x = b then 1 else 0)

theorem small_of_lt (d : V → ℤ) (bal : ∑ x, d x = 0)
    (h : posExcess d < 2) : Small d := by
  have he (x : V) : max (-d x) 0 = max (d x) 0 - d x := by omega
  have hs : posExcess (fun x => -d x) = posExcess d := by
    simp only [posExcess,he,Finset.sum_sub_distrib,bal,sub_zero]
  by_cases h1 : posExcess d = 1
  · obtain ⟨a,ha⟩ := concentrated d h1
    obtain ⟨b,hb⟩ := concentrated _ (hs.trans h1)
    refine .inr ⟨a,b,?_,fun x => ?_⟩
    · intro e
      subst b
      have hp := ha a
      have hn := hb a
      simp at hp hn
      omega
    · rw [← ha,← hb]
      omega
  left
  have nn : 0 ≤ posExcess d := Finset.sum_nonneg fun x _ => le_max_right _ _
  have zero (f : V → ℤ) (hf : posExcess f = 0) (x : V) : max (f x) 0 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => le_max_right (f y) 0)).mp hf x
      (Finset.mem_univ x)
  intro x
  have hp := zero d (by omega) x
  have hn := zero (fun y => -d y) (by omega) x
  omega

#print axioms small_of_lt

end Mass

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {k : ℕ}

/-- All updates refer to the old mesh. -/
def batch (F : Fin k → Move L) (v : V) : ℤ :=
  L.defect v - (∑ i, hit (F i).a (F i).b v) + ∑ i, hit (F i).x (F i).y v

def Distinct (F : Fin k → Move L) : Prop :=
  ∀ i j, i ≠ j → ¬same (F i).a (F i).b (F j).a (F j).b

omit [Fintype I] [Fintype W] in
theorem batch_score (F : Fin k → Move L) (w : V → ℤ) :
    (∑ v, w v * batch F v) = (∑ v, w v * L.defect v) -
      (∑ i, (w (F i).a + w (F i).b)) + ∑ i, (w (F i).x + w (F i).y) := by
  simp only [batch,mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin k)))]
  have ha (i : Fin k) := Move.hit_sum _ _ (ne_adj (F i).original) w
  have hb (i : Fin k) := Move.hit_sum _ _ (opposite_incidence (F i).edge).1 w
  simp_rw [ha]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin k)))]
  simp only [hb,Finset.sum_add_distrib]

#print axioms batch_score

theorem batch_balanced (H : L.Tight) (F : Fin k → Move L) :
    ∑ v, batch F v = 0 := by
  have h := batch_score F (fun _ => 1)
  simpa only [one_mul,L.zero_sum H,sub_add_cancel] using h

#print axioms batch_balanced

section Incidence
variable (F : Fin k → Move L)

/-- The actual interior edge chosen by the original incidence certificate. -/
def ed (i : Fin k) : I := (F i).edge.choose

def corner (u : Fin k × Bool) : T × Fin 3 :=
  if u.2 then M.left (ed F u.1) else M.right (ed F u.1)

def slot (u : Fin k × Bool) : T × Fin 3 :=
  ((corner F u).1,(corner F u).2+2)

def newTip (u : Fin k × Bool) : V := M.p (corner F (u.1,!u.2))

omit [Fintype V] [Fintype I] [Fintype W] in
theorem oriented (u : Fin k × Bool) :
    same (M.src (corner F u)) (M.dst (corner F u)) (F u.1).a (F u.1).b ∧
    same (M.p (corner F u)) (newTip F u) (F u.1).x (F u.1).y := by
  obtain ⟨i,b⟩ := u
  have he := (F i).edge.choose_spec
  change same (M.src (M.left (ed F i))) (M.dst (M.left (ed F i))) (F i).a (F i).b ∧
    same (M.p (M.left (ed F i))) (M.p (M.right (ed F i))) (F i).x (F i).y at he
  cases b
  · change same (M.src (M.right (ed F i))) (M.dst (M.right (ed F i))) _ _ ∧
      same (M.p (M.right (ed F i))) (M.p (M.left (ed F i))) _ _
    rw [M.src_right,M.dst_right]
    simp only [same] at *
    grind
  · exact he

#print axioms oriented

omit [Fintype V] [Fintype I] [Fintype W] in
theorem face_injective (hd : Distinct F) :
    Function.Injective (fun u => (corner F u).1) := by
  intro u v huv
  have hu := oriented F u
  have hv := oriented F v
  have neg : L.defect (M.p (corner F v)) < 0 := by
    have hx := (F v.1).nx
    have hy := (F v.1).ny
    unfold same at hv
    grind
  have eq : corner F u = corner F v := by
    have a := (F u.1).pa
    have b := (F u.1).pb
    have h : (corner F v).2 = (corner F u).2 ∨
        (corner F v).2 = (corner F u).2+1 ∨ (corner F v).2 = (corner F u).2+2 :=
      (show ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 by decide) _ _
    rcases h with h|h|h
    · exact Prod.ext huv h.symm
    · have e : M.p (corner F v) = M.src (corner F u) := congrArg M.p (Prod.ext huv.symm h)
      unfold same at hu
      grind
    · have e : M.p (corner F v) = M.dst (corner F u) := congrArg M.p (Prod.ext huv.symm h)
      unfold same at hu
      grind
  have ij : u.1 = v.1 := by
    by_contra hn
    apply hd _ _ hn
    rw [eq] at hu
    unfold same at hu hv ⊢
    grind
  apply Prod.ext ij
  have bit (x : Fin k × Bool) : M.e (corner F x) = .inl (ed F x.1,x.2) := by
    rcases x with ⟨i,_|_⟩ <;> simp [corner,Mesh.left,Mesh.right]
  have hh := Sum.inl.inj ((bit u).symm.trans ((congrArg M.e eq).trans (bit v)))
  have e := congrArg Prod.snd hh
  exact e

#print axioms face_injective

/-- Each departing incidence is replaced by the tip on the other side.
In cyclic order, (x,a,b), (y,b,a) become (x,a,y), (y,b,x). -/
def exchanged : T × Fin 3 → V := Function.extend (slot F) (newTip F) M.p

omit [Fintype V] [Fintype I] [Fintype W] in
theorem changed (hd : Distinct F) (u : Fin k × Bool) :
    exchanged F (slot F u) = newTip F u := by
  have hi : Function.Injective (slot F) := fun _ _ h =>
    face_injective F hd (by have e := congrArg Prod.fst h; exact e)
  exact hi.extend_apply _ _ _

#print axioms changed

omit [Fintype V] [Fintype I] [Fintype W] in
theorem preserved {c : T × Fin 3} (hc : ∀ u, slot F u ≠ c) :
    exchanged F c = M.p c := by
  unfold exchanged Function.extend
  rw [dite_eq_right (not_exists.mpr hc)]

#print axioms preserved

omit [Fintype V] [Fintype I] [Fintype W] in
theorem exchange_score (hd : Distinct F) (w : V → ℤ) :
    (∑ c, w (exchanged F c)) - (∑ c, w (M.p c)) =
      (∑ i, (w (F i).x + w (F i).y)) - ∑ i, (w (F i).a + w (F i).b) := by
  classical
  let g := fun c => w (exchanged F c) - w (M.p c)
  have hi : Function.Injective (slot F) := fun _ _ h =>
    face_injective F hd (by have e := congrArg Prod.fst h; exact e)
  have hr : ∑ c ∈ Finset.univ.image (slot F), g c = ∑ c, g c := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    have h : ∀ u, slot F u ≠ c := fun u e =>
      hc (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,e⟩)
    simp only [g,preserved F h,sub_self]
  rw [← Finset.sum_sub_distrib]
  change (∑ c, g c) = _
  rw [← hr,Finset.sum_image hi.injOn,Fintype.sum_prod_type,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [g,changed F hd]
  change w (M.p (M.right (ed F i))) - w (M.dst (M.left (ed F i))) +
    (w (M.p (M.left (ed F i))) - w (M.dst (M.right (ed F i)))) = _
  rw [M.dst_right]
  have he := (F i).edge.choose_spec
  change same (M.src (M.left (ed F i))) (M.dst (M.left (ed F i))) (F i).a (F i).b ∧
    same (M.p (M.left (ed F i))) (M.p (M.right (ed F i))) (F i).x (F i).y at he
  rcases he with ⟨(⟨a,b⟩|⟨a,b⟩),(⟨x,y⟩|⟨x,y⟩)⟩ <;> rw [a,b,x,y] <;> ring

#print axioms exchange_score

omit [Fintype V] [Fintype I] [Fintype W] in
/-- The algebraic batch update is precisely the new corner count
minus the original boundary targets. -/
theorem defect_eq (hd : Distinct F) (v : V) : batch F v =
    ((Finset.univ.filter (fun c => exchanged F c = v)).card : ℤ) - L.t v := by
  let w : V → ℤ := fun x => if x = v then 1 else 0
  have hs := exchange_score F hd w
  have eq (f : T × Fin 3 → V) : ∑ c, w (f c) =
      ((Finset.univ.filter (fun c => f c = v)).card : ℤ) := by
    unfold w
    rw [← Finset.sum_filter]
    simp
  have eqh (a b : V) (h : a ≠ b) : w a + w b = hit a b v := by
    unfold w hit
    split_ifs <;> grind
  have ea (i : Fin k) := eqh _ _ (ne_adj (F i).original)
  have ex (i : Fin k) := eqh _ _ (opposite_incidence (F i).edge).1
  rw [eq,eq] at hs
  simp_rw [ea,ex] at hs
  unfold batch Walls.defect
  omega

#print axioms defect_eq

end Incidence

/-- Data still required from development of the disk. The reference
boundary may shift by a coboundary, as occurs on translating the frame.
An empty cut is allowed in the flat case. -/
def Develop (L : Walls M) (ref : W → ℤ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ F : Fin k → Move L, Distinct F →
    Small (fun v => ((Finset.univ.filter (fun c => exchanged F c = v)).card : ℤ) - L.t v) →
    ∃ (n : ℕ) (D : CutDisk T W n), D.Leg ∧ ∃ shift : W → ℤ, ∀ i,
      D.g (D.e.symm (.inr (.inl i))) = ref i + (shift (M.s i) - shift i)

variable {ref : W → ℤ}

theorem lower (H : L.Tight) (dev : Develop L ref)
    (area : ∑ i, ref i = 2 * (Fintype.card V : ℤ) - Fintype.card W)
    (h2 : 2 ≤ k) (h3 : k ≤ 3) (F : Fin k → Move L) (hd : Distinct F) :
    2 ≤ posExcess (batch F) := by
  by_contra! hl
  have sm := small_of_lt _ (batch_balanced H F) hl
  have hdef := funext (defect_eq F hd)
  rw [hdef] at sm
  obtain ⟨n,D,leg,f,hf⟩ := dev k h2 h3 F hd sm
  apply D.obstruction leg
  unfold CutDisk.outer
  simp_rw [hf]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Equiv.sum_comp M.s f,
    sub_self,add_zero,area]
  have := (L.counts H.turns H.surplus).1
  omega

#print axioms lower

theorem pair (H : L.Tight) (dev : Develop L ref)
    (area : ∑ i, ref i = 2 * (Fintype.card V : ℤ) - Fintype.card W) :
    PairLower L := by
  intro a b c d j k l m h pa pb pc pd e f nj nk nl nm
  let A : Move L := ⟨a,b,j,k,e,pa,pb,nj,nk⟩
  let B : Move L := ⟨c,d,l,m,f,pc,pd,nl,nm⟩
  let F : Fin 2 → Move L := ![A,B]
  have hd : Distinct F := by
    intro i s hn
    fin_cases i <;> fin_cases s
    · exact (hn rfl).elim
    · exact h
    · change ¬ same c d a b
      unfold same at h ⊢
      grind
    · exact (hn rfl).elim
  have hl := lower H dev area (by decide : 2 ≤ 2) (by decide) F hd
  have he : batch F = fun v => L.defect v - hit a b v - hit c d v +
      hit j k v + hit l m v := by
    funext v
    rw [batch,Fin.sum_univ_two,Fin.sum_univ_two]
    change L.defect v - (hit a b v + hit c d v) + (hit j k v + hit l m v) = _
    ring
  rwa [he] at hl

#print axioms pair

section Matching

omit [Fintype I] [Fintype W] in
/-- For a covering by three edges, six positive units force every
positive incidence to have multiplicity exactly one. -/
theorem matching (F : Fin 3 → Move L) (hp : posExcess L.defect = 6)
    (unit : ∀ i, L.defect (F i).a = 1 ∧ L.defect (F i).b = 1)
    (cover : ∀ x, 0 < L.defect x → ∃ i, x = (F i).a ∨ x = (F i).b) (v : V) :
    (∑ i, hit (F i).a (F i).b v) = max (L.defect v) 0 := by
  let g := fun x => (∑ i, hit (F i).a (F i).b x) - max (L.defect x) 0
  have hsum : ∑ x, g x = 0 := by
    unfold g
    rw [Finset.sum_sub_distrib,Finset.sum_comm]
    have e (i : Fin 3) := Move.hit_sum _ _ (ne_adj (F i).original) (fun _ => 1)
    simp only [one_mul] at e
    unfold posExcess at hp
    simp [e,hp]
  have hn (x : V) : 0 ≤ g x := by
    have nn (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ hit (F i).a (F i).b x := by
      unfold hit; split <;> omega
    unfold g
    by_cases p : 0 < L.defect x
    · obtain ⟨i,h⟩ := cover x p
      have h1 : L.defect x = 1 := h.elim
        (fun e => e.symm ▸ (unit i).1) (fun e => e.symm ▸ (unit i).2)
      have hi := Finset.single_le_sum nn (Finset.mem_univ i)
      rw [show hit (F i).a (F i).b x = 1 from ite_eq_left h] at hi
      omega
    · have := Finset.sum_nonneg nn
      omega
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hn x)).mp hsum v
    (Finset.mem_univ v))

#print axioms matching

omit [Fintype V] [Fintype I] [Fintype W] in
theorem disjoint (F : Fin 3 → Move L)
    (unit : ∀ i, L.defect (F i).a = 1 ∧ L.defect (F i).b = 1)
    (hm : ∀ v, (∑ i, hit (F i).a (F i).b v) = max (L.defect v) 0) : Distinct F := by
  intro i j hn e
  let f (s : Fin 3) := hit (F s).a (F s).b (F i).a
  have hlo : (∑ s ∈ ({i,j} : Finset (Fin 3)), f s) ≤ ∑ s, f s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro s _ _
    unfold f hit
    split <;> omega
  have hi : f i = 1 := ite_eq_left (.inl rfl)
  have hj : f j = 1 := ite_eq_left (e.imp And.left And.left)
  have hh : ∑ s, f s = max (L.defect (F i).a) 0 := hm _
  rw [Finset.sum_pair hn,hi,hj,hh,(unit i).1] at hlo
  omega

#print axioms disjoint
end Matching

theorem triple (H : L.Tight) (dev : Develop L ref)
    (area : ∑ i, ref i = 2 * (Fintype.card V : ℤ) - Fintype.card W) :
    TripleLower L := by
  intro hp a b t e u n c
  let F : Fin 3 → Move L := fun i => ⟨a i,b i,(t i).1,(t i).2,e i,
    by rw [(u i).1]; decide,by rw [(u i).2]; decide,(n i).1,(n i).2⟩
  have hm := matching F hp u c
  have h := lower H dev area (by decide : 2 ≤ 3) (by decide) F (disjoint F u hm)
  have hb : batch F = fun v => min (L.defect v) 0 + uses t v := by
    funext v
    rw [batch,hm]
    change L.defect v - max (L.defect v) 0 + uses t v = _
    omega
  rwa [hb] at h

#print axioms triple

/-- The per-link contributions to the triangular boundary in axial
lattice coordinates. The origin is one corner. -/
def triangle (s : ℕ) (w : Fin 3 × Fin s) : ℤ :=
  if w.1 = 1 then s else 0

/-- In a rhombus the two nonincident sides both contribute. -/
def rhombus (s : ℕ) (w : Fin 4 × Fin s) : ℤ :=
  if w.1 = 1 ∨ w.1 = 2 then s else 0

theorem triangle_area (k m : ℕ) (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) :
    ∑ i, triangle (k-1) i =
      2 * (Fintype.card (Fin m) : ℤ) - Fintype.card (Fin 3 × Fin (k-1)) := by
  have he : 2 * (k*(k+1)/2) = k*(k+1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd k with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  have hm' : 2*m + 2 = k*(k+1) := by
    have : 2 ≤ k*(k+1) := by nlinarith
    omega
  have hmid : 2*(m:ℤ)+2 = k*((k:ℤ)+1) := by exact_mod_cast hm'
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  norm_num [triangle,Fintype.card_prod,Nat.cast_sub (by omega : 1 ≤ k)]
  linarith

#print axioms triangle_area

omit [DecidableEq V] in
theorem rhombus_area (k : ℕ) (hk : 4 ≤ k) (hm : Fintype.card V + 1 = k^2) :
    ∑ i, rhombus (k-1) i =
      2 * (Fintype.card V : ℤ) - Fintype.card (Fin 4 × Fin (k-1)) := by
  have hmid : (Fintype.card V:ℤ)+1 = (k:ℤ)^2 := by exact_mod_cast hm
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_three]
  norm_num [rhombus,Fintype.card_prod,Nat.cast_sub (by omega : 1 ≤ k)]
  linarith

#print axioms rhombus_area

end
end ErdosOlerCore.HighDefect.FlipDeficit
