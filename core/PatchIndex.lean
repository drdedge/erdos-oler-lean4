import DiskExtraction
import DiskMetricBridge

/-! Indexing the physical faces for the weighted-angle and degree arguments.
First identify all directed boundary incidences from conservation at every
site and positivity of total signed area. Then quotient rotations of each
face and pair the opposite interior incidences. -/

namespace ErdosOlerCore.Delaunay.Triangulation.Patch

noncomputable section
open scoped Classical

variable {F : Finset Face} {K sites U : Set Point} {listed : Face → Prop}
    (P : Patch K sites U listed F)

/-- Cyclic rotation as a permutation of the physical incidences. -/
def rot : Equiv.Perm F where
  toFun f := ⟨f.val.rot,P.disk.rotate _ f.property⟩
  invFun f := ⟨f.val.rot.rot,P.disk.rotate _ (P.disk.rotate _ f.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def paired (f : F) : Prop := ∃ g : F, g.val.a = f.val.b ∧ g.val.b = f.val.a

def rev (f : F) : F := if h : paired f then h.choose else f

theorem rev_paired {f : F} (hp : paired f) :
    (rev f).val.a = f.val.b ∧ (rev f).val.b = f.val.a := by
  rw [rev,dite_eq_left hp]
  exact hp.choose_spec

#print axioms rev_paired

theorem rev_single {f : F} (hp : ¬ paired f) : rev f = f := dite_eq_right hp

#print axioms rev_single

theorem paired_rev {f : F} (hp : paired f) : paired (rev f) :=
  ⟨f,(rev_paired hp).2.symm,(rev_paired hp).1.symm⟩

#print axioms paired_rev

include P

theorem ab_ne (f : F) : f.val.a ≠ f.val.b := by
  intro e
  have h := P.disk.oriented _ f.property
  rw [e] at h
  simp [turn] at h

#print axioms ab_ne

theorem incidence_eq {f g : F} (ha : g.val.a = f.val.a) (hb : g.val.b = f.val.b) : g = f :=
  Subtype.ext (P.unique _ f.property _ g.property ha hb)

#print axioms incidence_eq

theorem rev_rev (f : F) : rev (rev f) = f := by
  by_cases hp : paired f
  · exact P.incidence_eq ((rev_paired (paired_rev hp)).1.trans (rev_paired hp).2)
      ((rev_paired (paired_rev hp)).2.trans (rev_paired hp).1)
  · rw [rev_single hp,rev_single hp]

#print axioms rev_rev

def reversePerm : Equiv.Perm F where
  toFun := rev
  invFun := rev
  left_inv := P.rev_rev
  right_inv := P.rev_rev

/-- For an antisymmetric edge function, only unpaired incidences
contribute to the sum. -/
theorem boundary_sum (h : Point → Point → ℝ) (ha : ∀ x y, h y x = -h x y) :
    (∑ f : F, h f.val.a f.val.b) =
      ∑ f : F, if paired f then 0 else h f.val.a f.val.b := by
  let v (f : F) := h f.val.a f.val.b
  have he : ∑ f : F, v (rev f) = ∑ f : F, v f := Equiv.sum_comp P.reversePerm v
  have hk : ∑ f : F, (v f + v (rev f)) =
      ∑ f : F, 2 * (if paired f then 0 else h f.val.a f.val.b) := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    unfold v
    by_cases hp : paired f
    · rw [ite_eq_left hp,(rev_paired hp).1,(rev_paired hp).2,ha f.val.a f.val.b]
      ring
    · rw [ite_eq_right hp,rev_single hp]
      ring
  rw [Finset.sum_add_distrib,he,← Finset.mul_sum] at hk
  unfold v at hk
  linarith only [hk]

#print axioms boundary_sum

/-- Sum over the three rotations. Each selected physical triangle has
strictly positive area, whatever reference point is chosen. -/
theorem turn_sum (hF : Nonempty F) (O : Point) :
    0 < ∑ f : F, turn f.val.a f.val.b O := by
  let v (f : F) := turn f.val.a f.val.b O
  have h1 : ∑ f : F, v (P.rot f) = ∑ f : F, v f := Equiv.sum_comp P.rot v
  have h2 : ∑ f : F, v (P.rot.symm f) = ∑ f : F, v f := Equiv.sum_comp P.rot.symm v
  have hp : 0 < ∑ f : F, (v f + v (P.rot f) + v (P.rot.symm f)) := by
    refine Finset.sum_pos (fun f _ => ?_) Finset.univ_nonempty
    change 0 < turn f.val.a f.val.b O + turn f.val.b f.val.c O + turn f.val.c f.val.a O
    have ht := P.disk.oriented _ f.property
    unfold turn at ht ⊢
    linarith only [ht]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h1,h2] at hp
  change 0 < ∑ f : F, v f
  linarith only [hp]

#print axioms turn_sum

theorem positive_single (hF : Nonempty F) (O : Point) :
    ∃ f : F, ¬ paired f ∧ 0 < turn f.val.a f.val.b O := by
  have hp := P.turn_sum hF O
  rw [P.boundary_sum (fun x y => turn x y O) (fun x y => turn_swap x y O)] at hp
  by_contra! hn
  refine hp.not_ge (Finset.sum_nonpos fun f _ => ?_)
  by_cases h : paired f
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact hn f h

#print axioms positive_single

/-- Conservation of the number of incoming and outgoing unpaired
incidences at a vertex. -/
theorem next_single {f : F} (hs : ¬ paired f) :
    ∃ g : F, ¬ paired g ∧ g.val.a = f.val.b := by
  let w (p : Point) : ℝ := if p = f.val.b then 1 else 0
  let h (x y : Point) := w x - w y
  have he : ∑ g : F, h g.val.a g.val.b = 0 := by
    have h1 : ∑ g : F, w g.val.b = ∑ g : F, w g.val.a :=
      Equiv.sum_comp P.rot (fun g => w g.val.a)
    unfold h
    rw [Finset.sum_sub_distrib,h1,sub_self]
  rw [P.boundary_sum h (by intros; unfold h; ring)] at he
  by_contra! hn
  have ht : ∑ g : F, (if paired g then 0 else h g.val.a g.val.b) < 0 := by
    refine Finset.sum_neg' (fun g _ => ?_) ⟨f,Finset.mem_univ _,?_⟩
    · by_cases hq : paired g
      · rw [ite_eq_left hq]
      · rw [ite_eq_right hq]
        simp only [h,w,ite_eq_right (hn g hq)]
        split <;> norm_num
    · simp [hs,h,w,P.ab_ne f]
  exact ht.ne he

#print axioms next_single


variable {W : Type} {z : W → Point} {s : Equiv.Perm W}

def OnCycle (F : Finset Face) (z : W → Point) (s : Equiv.Perm W) (i : W) : Prop :=
  ∃ f : F, ¬ paired f ∧ f.val.a = z i ∧ f.val.b = z (s i)

def Matched (listed : Face → Prop) (z : W → Point) (s : Equiv.Perm W) : Prop :=
  ∀ f, listed f → ∃ i, (f.a=z i ∧ f.b=z (s i)) ∨ (f.b=z i ∧ f.a=z (s i))

theorem single_match (links : Matched listed z s) {f : F} (hs : ¬ paired f) :
    ∃ i, (f.val.a=z i ∧ f.val.b=z (s i)) ∨ (f.val.b=z i ∧ f.val.a=z (s i)) := by
  apply links
  rcases P.boundary _ f.property with h|⟨g,hg,ha,hb⟩
  · exact h
  · exact (hs ⟨⟨g,hg⟩,ha,hb⟩).elim

#print axioms single_match

theorem cycle_step (links : Matched listed z s) (hz : Function.Injective z)
    (i : W) (hi : OnCycle F z s i) : OnCycle F z s (s i) := by
  obtain ⟨f,hf,ha,hb⟩ := hi
  obtain ⟨g,hg,he⟩ := P.next_single hf
  obtain ⟨j,⟨hu,hv⟩|⟨hv,hu⟩⟩ := P.single_match links hg
  · have hj := hz (hu.symm.trans (he.trans hb))
    rw [hj] at hv
    exact ⟨g,hg,he.trans hb,hv⟩
  · have hj := s.injective (hz (hu.symm.trans (he.trans hb)))
    subst j
    exact (hf ⟨g,he,hv.trans ha.symm⟩).elim

#print axioms cycle_step

theorem all_links (hF : Nonempty F) (links : Matched listed z s) (hz : Function.Injective z)
    (cycle : ∀ i j, ∃ n : ℕ, (s^[n]) i = j)
    (O : Point) (pos : ∀ i, 0 < turn (z i) (z (s i)) O) (j : W) :
    OnCycle F z s j := by
  obtain ⟨f,hf,ht⟩ := P.positive_single hF O
  obtain ⟨i,he⟩ := P.single_match links hf
  have hi : OnCycle F z s i := by
    rcases he with he|⟨hb,ha⟩
    · exact ⟨f,hf,he⟩
    · rw [ha,hb,turn_swap] at ht
      linarith only [ht,pos i]
  obtain ⟨n,rfl⟩ := cycle i j
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact P.cycle_step links hz _ ih

#print axioms all_links

/-- Enumerate all unpaired incidences in the prescribed cyclic order. -/
theorem enumerate (hF : Nonempty F) (links : Matched listed z s) (hz : Function.Injective z)
    (cycle : ∀ i j, ∃ n : ℕ, (s^[n]) i = j)
    (O : Point) (pos : ∀ i, 0 < turn (z i) (z (s i)) O) :
    ∃ b : W → F, Function.Injective b ∧
      (∀ i, ¬ paired (b i) ∧ (b i).val.a = z i ∧ (b i).val.b = z (s i)) ∧
      ∀ f : F, ¬ paired f → ∃ i, b i = f := by
  have h := P.all_links hF links hz cycle O pos
  unfold OnCycle at h
  choose b hb using h
  refine ⟨b,?_,hb,?_⟩
  · intro i j hij
    exact hz ((hb i).2.1.symm.trans ((congrArg (fun f : F => f.val.a) hij).trans (hb j).2.1))
  · intro f hf
    obtain ⟨i,⟨ha,hb'⟩|⟨hb',ha⟩⟩ := P.single_match links hf
    · exact ⟨i,P.incidence_eq ((hb i).2.1.trans ha.symm) ((hb i).2.2.trans hb'.symm)⟩
    · exact (hf ⟨b i,(hb i).2.1.trans hb'.symm,(hb i).2.2.trans ha.symm⟩).elim

#print axioms enumerate

/-- One representative from each reverse pair, ordered lexicographically. -/
abbrev Inner (F : Finset Face) := {f : F // paired f ∧ toLex f.val.a < toLex f.val.b}

def atInner (e : Inner F) (b : Bool) : F := if b then e.val else rev e.val

omit P in
theorem inner_paired (e : Inner F) (b : Bool) : paired (atInner e b) := by
  cases b
  · exact paired_rev e.property.1
  · exact e.property.1

#print axioms inner_paired

omit P in
theorem inner_reverse (e : Inner F) (b : Bool) :
    (atInner e b).val.a = (atInner e (!b)).val.b := by
  cases b
  · exact (rev_paired e.property.1).1
  · exact (rev_paired e.property.1).2.symm

#print axioms inner_reverse

omit P in
theorem inner_order (e : Inner F) (b : Bool) :
    toLex (atInner e b).val.a < toLex (atInner e b).val.b ↔ b = true := by
  cases b
  · change toLex (rev e.val).val.a < toLex (rev e.val).val.b ↔ _
    rw [(rev_paired e.property.1).1,(rev_paired e.property.1).2]
    exact iff_of_false (not_lt.mpr e.property.2.le) (by decide)
  · exact iff_of_true e.property.2 rfl

#print axioms inner_order

theorem inner_inj {e f : Inner F} {a b : Bool} (h : atInner e a = atInner f b) :
    e = f ∧ a = b := by
  have hab : a = b := by
    have h1 := inner_order e a
    rw [h,inner_order f b] at h1
    cases a <;> cases b <;> simp_all
  subst b
  refine ⟨Subtype.ext ?_,rfl⟩
  cases a
  · change rev e.val = rev f.val at h
    exact P.reversePerm.injective h
  · exact h

#print axioms inner_inj

theorem inner_surj (f : F) (h : paired f) : ∃ e : Inner F, ∃ b, atInner e b = f := by
  have hn : toLex f.val.a ≠ toLex f.val.b := fun he => P.ab_ne f (toLex.injective he)
  rcases hn.lt_or_gt with ht|ht
  · exact ⟨⟨f,h,ht⟩,true,rfl⟩
  · have hlt : toLex (rev f).val.a < toLex (rev f).val.b := by
      rw [(rev_paired h).1,(rev_paired h).2]
      exact ht
    exact ⟨⟨rev f,paired_rev h,hlt⟩,false,P.rev_rev f⟩

#print axioms inner_surj


def edgeMap (b : W → F) : ((Inner F × Bool) ⊕ W) → F :=
  Sum.elim (fun p => atInner p.1 p.2) b

theorem edge_bij {b : W → F} (hinj : Function.Injective b)
    (hs : ∀ i, ¬ paired (b i)) (ht : ∀ f : F, ¬ paired f → ∃ i, b i = f) :
    Function.Bijective (edgeMap b) := by
  constructor
  · rintro (⟨e,a⟩|i) (⟨f,c⟩|j) he
    · obtain ⟨rfl,rfl⟩ := P.inner_inj (e := e) (f := f) (a := a) (b := c) he
      rfl
    · change atInner e a = b j at he
      exact (hs j (he ▸ inner_paired e a)).elim
    · change b i = atInner f c at he
      exact (hs i (he.symm ▸ inner_paired f c)).elim
    · exact congrArg Sum.inr (hinj he)
  · intro f
    by_cases h : paired f
    · obtain ⟨e,a,he⟩ := P.inner_surj f h
      exact ⟨.inl (e,a),he⟩
    · obtain ⟨i,hi⟩ := ht f h
      exact ⟨.inr i,hi⟩

#print axioms edge_bij

/-- Start the cyclic labeling at the lexicographically least vertex. -/
abbrev Reps (F : Finset Face) :=
  {f : F // toLex f.val.a < toLex f.val.b ∧ toLex f.val.a < toLex f.val.c}

def representative (x : Reps F) : Face := x.val.val

def slot (f : Face) : Fin 3 :=
  if toLex f.a < toLex f.b ∧ toLex f.a < toLex f.c then 0
  else if toLex f.b < toLex f.c ∧ toLex f.b < toLex f.a then 2 else 1

omit P in
theorem slot_occ (x : Reps F) (i : Fin 3) :
    slot (occurrence representative (x,i)) = i := by
  obtain ⟨h1,h2⟩ := x.property
  fin_cases i
  · change slot x.val.val = 0
    simp [slot,h1,h2]
  · change slot x.val.val.rot = 1
    simp [slot,Face.rot,not_lt.mpr h1.le,not_lt.mpr h2.le]
  · change slot x.val.val.rot.rot = 2
    simp [slot,Face.rot,not_lt.mpr h2.le,h1,h2]

#print axioms slot_occ

theorem occ_mem (x : Reps F × Fin 3) : occurrence representative x ∈ F := by
  obtain ⟨t,i⟩ := x
  fin_cases i
  · exact t.val.property
  · exact P.disk.rotate _ t.val.property
  · exact P.disk.rotate _ (P.disk.rotate _ t.val.property)

#print axioms occ_mem

def occ (x : Reps F × Fin 3) : F := ⟨occurrence representative x,P.occ_mem x⟩

theorem occ_inj : Function.Injective P.occ := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have h : occurrence representative (x,i) = occurrence representative (y,j) :=
    congrArg Subtype.val he
  have hs := congrArg slot h
  rw [slot_occ,slot_occ] at hs
  subst j
  suffices hxy : x = y by rw [hxy]
  refine Subtype.ext (Subtype.ext ?_)
  fin_cases i
  · exact h
  · exact congrArg (fun f => f.rot.rot) h
  · exact congrArg Face.rot h

#print axioms occ_inj

theorem occ_surj : Function.Surjective P.occ := by
  intro f
  have h1 : toLex f.val.a ≠ toLex f.val.b := fun e => P.ab_ne f (toLex.injective e)
  have h2 : toLex f.val.b ≠ toLex f.val.c :=
    fun e => P.ab_ne (P.rot f) (toLex.injective e)
  have h3 : toLex f.val.c ≠ toLex f.val.a :=
    fun e => P.ab_ne (P.rot.symm f) (toLex.injective e)
  rcases h1.lt_or_gt with ha|ha
  · rcases h3.lt_or_gt with hb|hb
    · exact ⟨(⟨P.rot.symm f,hb,hb.trans ha⟩,1),rfl⟩
    · exact ⟨(⟨f,ha,hb⟩,0),rfl⟩
  · rcases h2.lt_or_gt with hb|hb
    · exact ⟨(⟨P.rot f,hb,ha⟩,2),rfl⟩
    · exact ⟨(⟨P.rot.symm f,hb.trans ha,hb⟩,1),rfl⟩

#print axioms occ_surj

def occEquiv : (Reps F × Fin 3) ≃ F := Equiv.ofBijective P.occ ⟨P.occ_inj,P.occ_surj⟩

theorem occ_src (x : Reps F × Fin 3) :
    (P.occEquiv (x.1,x.2+1)).val.c = (P.occEquiv x).val.a := by
  obtain ⟨t,i⟩ := x
  fin_cases i <;> rfl

#print axioms occ_src

theorem occ_dst (x : Reps F × Fin 3) :
    (P.occEquiv (x.1,x.2+2)).val.c = (P.occEquiv x).val.b := by
  obtain ⟨t,i⟩ := x
  fin_cases i <;> rfl

#print axioms occ_dst


theorem opposite_covered {p : Point} (hp : p ∈ sites) : ∃ f : F, f.val.c = p := by
  obtain ⟨f,hf,hm⟩ := P.used p hp
  let x : F := ⟨f,hf⟩
  rcases (show p = f.a ∨ p = f.b ∨ p = f.c from hm) with h|h|h
  · exact ⟨P.rot x,h.symm⟩
  · exact ⟨P.rot.symm x,h.symm⟩
  · exact ⟨x,h.symm⟩

#print axioms opposite_covered

omit P

variable {V : Type} [Nonempty V] {coord : V → Point}
    (Q : Patch K (Set.range coord) U listed F)

include Q

def label (x : Reps F × Fin 3) := Function.invFun coord (Q.occEquiv x).val.c

theorem label_eq (x : Reps F × Fin 3) : coord (Q.label x) = (Q.occEquiv x).val.c := by
  apply Function.invFun_eq
  exact Q.disk.vertex _ (Q.disk.rotate _ (Q.disk.rotate _ (Q.occEquiv x).property))

#print axioms label_eq

theorem label_onto (hz : Function.Injective coord) : Function.Surjective Q.label := by
  intro i
  obtain ⟨f,hf⟩ := Q.opposite_covered (Set.mem_range_self i)
  refine ⟨Q.occEquiv.symm f,hz ?_⟩
  rw [Q.label_eq,Equiv.apply_symm_apply,hf]

#print axioms label_onto

theorem has_face : Nonempty F := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨f,_⟩ := Q.opposite_covered (Set.mem_range_self v)
  exact ⟨f⟩

#print axioms has_face

/-- Assemble the indexed mesh used by the weighted-angle arguments
directly from the extracted patch and the oriented reference cycle. -/
theorem index_geometry (hz : Function.Injective coord) (w : W → V) (s : Equiv.Perm W)
    (hw : Function.Injective w) (cycle : ∀ i j, ∃ n : ℕ, (s^[n]) i = j)
    (O : Point) (pos : ∀ i, 0 < turn (coord (w i)) (coord (w (s i))) O)
    (links : ∀ f, listed f → ∃ i, (f.a=coord (w i) ∧ f.b=coord (w (s i))) ∨
      (f.b=coord (w i) ∧ f.a=coord (w (s i)))) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : ErdosOlerCore.Delaunay.Mesh V T I W), M.coord=coord ∧ M.w=w ∧ M.s=s ∧
      M.K = K ∧ M.S = Set.range coord ∧ M.faces = F ∧
      Function.Bijective (fun c => (⟨M.face c,M.side_mem c⟩ : M.faces)) := by
  obtain ⟨b,hinj,hb,hall⟩ := Q.enumerate (z := coord ∘ w) Q.has_face links (hz.comp hw)
    cycle O pos
  let edge : ((Inner F × Bool) ⊕ W) ≃ F :=
    Equiv.ofBijective (edgeMap b) (Q.edge_bij hinj (fun i => (hb i).1) hall)
  let e := Q.occEquiv.trans edge.symm
  have he (c : ((Inner F × Bool) ⊕ W)) :
      Q.occEquiv (e.symm c) = edgeMap b c := Q.occEquiv.apply_symm_apply (edge c)
  have ha (x : Reps F × Fin 3) : coord (Q.label (x.1,x.2+1)) = (Q.occEquiv x).val.a :=
    (Q.label_eq _).trans (Q.occ_src x)
  have hd (x : Reps F × Fin 3) : coord (Q.label (x.1,x.2+2)) = (Q.occEquiv x).val.b :=
    (Q.label_eq _).trans (Q.occ_dst x)
  refine ⟨Reps F,Inner F,inferInstance,inferInstance,
    ⟨K,Set.range coord,F,Q.disk,representative,fun x => x.val.property,
      coord,Q.label,Q.label_eq,Q.label_onto hz,e,w,hw,s,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl,Q.occEquiv.bijective⟩
  · intro i d
    dsimp only
    apply hz
    rw [ha,hd,he,he]
    exact inner_reverse i d
  · intro i
    dsimp only
    constructor
    · apply hz
      rw [ha,he]
      exact (hb i).2.1
    · apply hz
      rw [hd,he]
      exact (hb i).2.2

#print axioms index_geometry

theorem index (hz : Function.Injective coord) (w : W → V) (s : Equiv.Perm W)
    (hw : Function.Injective w) (cycle : ∀ i j, ∃ n : ℕ, (s^[n]) i = j)
    (O : Point) (pos : ∀ i, 0 < turn (coord (w i)) (coord (w (s i))) O)
    (links : ∀ f, listed f → ∃ i, (f.a=coord (w i) ∧ f.b=coord (w (s i))) ∨
      (f.b=coord (w i) ∧ f.a=coord (w (s i)))) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : ErdosOlerCore.Delaunay.Mesh V T I W), M.coord=coord ∧ M.w=w ∧ M.s=s := by
  obtain ⟨T,I,hT,hI,M,h1,h2,h3,_⟩ := Q.index_geometry hz w s hw cycle O pos links
  exact ⟨T,I,hT,hI,M,h1,h2,h3⟩

#print axioms index

end
end ErdosOlerCore.Delaunay.Triangulation.Patch
