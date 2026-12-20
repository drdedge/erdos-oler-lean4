import DiskMetricBridge
import WallRegion
import PanelPerm

/-!
# Cycles of physical wall links

A row gives the local coordinates of a chain of sites, in the direction
of counterclockwise traversal of the reference polygon. A frame records
one supporting line and a unit tangent for each side. The height bounds
separate the noncorner rows. The result supplies the indexed input for
the physical mesh and its normalized wall geometry.
-/

namespace ErdosOlerCore.Delaunay
noncomputable section

local notation "r" => Real.sqrt 3

lemma r_sq : r^2 = 3 := Real.sq_sqrt (by norm_num)
#print axioms r_sq

lemma r_pos : 0 < r := by positivity
#print axioms r_pos

/-- Signed distance from an oriented line through A with unit tangent D. -/
def normalHeight (A D P : Point) := D.1*(P.2-A.2) - D.2*(P.1-A.1)

lemma shifted_height {A D : Point} {x u : ℝ} (h : D.1^2+D.2^2 = 1) :
    normalHeight A D (shift A D x u) = u := by
  simp only [normalHeight,shift]
  linarith only [congrArg (fun z => u*z) h]

#print axioms shifted_height

lemma shifted_turn {A D : Point} {x y u v k h : ℝ} (hd : D.1^2+D.2^2 = 1) :
    turn (shift A D x u) (shift A D y v) (shift A D k h) =
      2*((y-x)*(h-u)-(v-u)*(k-x)) := by
  simp only [turn,shift]
  linarith only [congrArg (fun z => 2*((y-x)*(h-u)-(v-u)*(k-x))*z) hd]

#print axioms shifted_turn

lemma shifted_wedge (A D : Point) (x y : ℝ) :
    wedge (shift A D x 0) (shift A D y 0) = (y-x)*wedge A D := by
  simp only [wedge,shift]
  ring

#print axioms shifted_wedge

lemma shift_chain (A D : Point) (x y v : ℝ) :
    shift (shift A D x 0) D (y-x) v = shift A D y v := by
  ext <;> simp only [shift] <;> ring

#print axioms shift_chain

/-- n oriented links in a wall of length L. -/
structure Row {V : Type*} (z : V → Point) (L : ℝ) (n : ℕ) (A D : Point) where
  site : Fin (n+1) → V
  x : Fin (n+1) → ℝ
  u : Fin (n+1) → ℝ
  unit : D.1^2 + D.2^2 = 1
  at_site : ∀ j, z (site j) = shift A D (x j) (u j)
  first : x 0 = 0 ∧ u 0 = 0
  last : x (Fin.last n) = L ∧ u (Fin.last n) = 0
  low : ∀ j, 0 ≤ u j ∧ u j < 1/2
  gap : ∀ j : Fin n, r/2 < x j.succ-x j.castSucc

namespace Row
variable {V : Type*} {z : V → Point} {L : ℝ} {n : ℕ} {A D : Point}
  (R : Row z L n A D)

lemma mono : StrictMono R.x := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  linarith only [R.gap i,r_pos]

#print axioms mono

lemma site_inj : Function.Injective R.site := by
  intro i j h
  have he := congrArg z h
  rw [R.at_site,R.at_site] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [shift] at h1 h2
  apply R.mono.injective
  linarith only [congrArg (fun t => D.1*t) h1,congrArg (fun t => D.2*t) h2,
    congrArg (fun t => (R.x i-R.x j)*t) R.unit]

#print axioms site_inj

lemma gap_from_start {i : Fin (n+1)} (hi : i ≠ 0) : r/2 < R.x i := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have h := R.mono.monotone (Fin.zero_le j.castSucc)
  linarith only [R.gap j,R.first.1,h]

#print axioms gap_from_start

lemma gap_to_end (i : Fin n) : r/2 < L-R.x i.castSucc := by
  have h := R.mono.monotone (Fin.le_last i.succ)
  linarith only [R.gap i,R.last.1,h]

#print axioms gap_to_end

include R in
lemma width (hn : 2 ≤ n) : r < L := by
  let i : Fin n := ⟨1,by omega⟩
  have hi : i.castSucc ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    exact Nat.one_ne_zero this
  linarith only [R.gap_from_start hi,R.gap_to_end i]

#print axioms width


/-- Any reference center above the side's 30° wedge lies strictly
to the left of every oriented link. -/
lemma link_turn {k h : ℝ} (hh : 1/2 < h) (hk : k ≤ r*h) (hk' : L-k ≤ r*h)
    (j : Fin n) :
    0 < turn (z (R.site j.castSucc)) (z (R.site j.succ)) (shift A D k h) := by
  have h1 : r*R.u j.castSucc ≤ R.x j.castSucc := by
    by_cases hi : j.castSucc = 0
    · rw [hi,R.first.1,R.first.2,mul_zero]
    linarith only [R.gap_from_start hi,mul_lt_mul_of_pos_left (R.low j.castSucc).2 r_pos]
  have h2 : r*R.u j.castSucc ≤ L-R.x j.castSucc := by
    linarith only [R.gap_to_end j,mul_lt_mul_of_pos_left (R.low j.castSucc).2 r_pos]
  have h3 : |k-R.x j.castSucc| ≤ r*(h-R.u j.castSucc) :=
    abs_le.mpr ⟨by linarith only [h2,hk'],by linarith only [h1,hk]⟩
  have h4 : |R.u j.succ-R.u j.castSucc| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [(R.low j.castSucc).2,(R.low j.succ).1],
      by linarith [(R.low j.castSucc).1,(R.low j.succ).2]⟩
  have h5 := mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h5
  rw [R.at_site,R.at_site,shifted_turn R.unit]
  linarith only [(le_abs_self _).trans h5,
    mul_lt_mul_of_pos_right (R.gap j) (sub_pos.mpr ((R.low j.castSucc).2.trans hh))]

#print axioms link_turn
lemma sum_gap : ∑ j : Fin n, (R.x j.succ-R.x j.castSucc) = L := by
  have h := (Fin.sum_univ_succ R.x).symm.trans (Fin.sum_univ_castSucc R.x)
  rw [R.first.1,R.last.1] at h
  rw [Finset.sum_sub_distrib]
  linarith

#print axioms sum_gap
end Row

structure Frame (k : ℕ) [NeZero k] (L : ℝ) where
  P : Fin k → Point
  D : Fin k → Point
  N : Fin k → ℕ
  O : Point
  unit : ∀ i, (D i).1^2+(D i).2^2=1
  walk : ∀ i, P (i+1)=shift (P i) (D i) L 0
  direction : ∀ i, -asComplex (D i)=phase (60*N (i+1))*asComplex (D (i+1))
  bound : ∀ i, N i ≤ 3
  center : ∀ i, ∃ x h, O=shift (P i) (D i) x h ∧ 1/2<h ∧ x≤r*h ∧ L-x≤r*h
  distinct : Function.Injective P
  apart : ∀ i j, i≠j → ∀ x u:ℝ, r/2<x → r/2<L-x → 0≤u → u<1/2 →
    1/2 ≤ normalHeight (P j) (D j) (shift (P i) (D i) x u)

structure Circuit {V : Type} (z : V → Point) (L : ℝ) (k n : ℕ) [NeZero k] where
  F : Frame k L
  row : ∀ i, Row z L n (F.P i) (F.D i)

namespace Circuit
variable {V : Type} {z : V → Point} {L : ℝ} {k n : ℕ} [NeZero k]
  (C : Circuit z L k n)

def w (p : Fin k × Fin n) := (C.row p.1).site p.2.castSucc
def base (p : Fin k × Fin n) :=
  shift (C.F.P p.1) (C.F.D p.1) ((C.row p.1).x p.2.castSucc) 0
def axis (p : Fin k × Fin n) := C.F.D p.1
def g (p : Fin k × Fin n) := (C.row p.1).x p.2.succ-(C.row p.1).x p.2.castSucc
def u (p : Fin k × Fin n) := (C.row p.1).u p.2.castSucc

lemma cross {i j : Fin k} {a b : Fin n} (hne : i ≠ j)
    (h : C.w (i,a) = C.w (j,b)) : z (C.w (i,a)) = C.F.P i := by
  have he := congrArg z h
  simp only [w,Row.at_site] at he ⊢
  by_cases ha : a.castSucc = 0
  · simp [ha,(C.row i).first.1,(C.row i).first.2,shift]
  have hl := (C.row i).low a.castSucc
  have hb := C.F.apart i j hne _ _ ((C.row i).gap_from_start ha)
    ((C.row i).gap_to_end a) hl.1 hl.2
  rw [he,shifted_height (C.row j).unit] at hb
  exact False.elim ((not_lt.mpr hb) ((C.row j).low b.castSucc).2)

#print axioms cross

lemma inj : Function.Injective C.w := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases hij : i = j
  · subst j
    exact Prod.ext rfl (Fin.castSucc_injective _ ((C.row i).site_inj h))
  exact False.elim (hij (C.F.distinct
    ((C.cross hij h).symm.trans ((congrArg z h).trans (C.cross (Ne.symm hij) h.symm)))))

#print axioms inj

variable [NeZero n]

lemma next (i : Fin k) (j : Fin n) :
    C.base (panelSucc k n (i,j)) = shift (C.F.P i) (C.F.D i) ((C.row i).x j.succ) 0 ∧
    C.u (panelSucc k n (i,j)) = (C.row i).u j.succ := by
  by_cases hj : j.val+1<n
  · rw [panelSucc_step i j hj]
    exact ⟨rfl,rfl⟩
  have ht : j.val+1=n := by omega
  have he : j.succ = Fin.last n := Fin.ext ht
  rw [panelSucc_wrap i j ht,he]
  simp [base,u,(C.row (i+1)).first.1,(C.row (i+1)).first.2,(C.row i).last.1,
    (C.row i).last.2,C.F.walk i,shift]

#print axioms next

lemma end_site (i : Fin k) (j : Fin n) :
    z (C.w (panelSucc k n (i,j))) = z ((C.row i).site j.succ) := by
  by_cases hj : j.val+1<n
  · rw [panelSucc_step i j hj]
    rfl
  have ht : j.val+1=n := by omega
  have he : j.succ = Fin.last n := Fin.ext ht
  rw [panelSucc_wrap i j ht,he]
  simp [w,Row.at_site,(C.row (i+1)).first.1,(C.row (i+1)).first.2,(C.row i).last.1,
    (C.row i).last.2,C.F.walk i,shift]

#print axioms end_site

lemma pos (p : Fin k × Fin n) :
    0 < turn (z (C.w p)) (z (C.w (panelSucc k n p))) C.F.O := by
  obtain ⟨i,j⟩ := p
  obtain ⟨x,h,ho,hh,hx,hx'⟩ := C.F.center i
  rw [C.end_site,ho]
  exact (C.row i).link_turn hh hx hx' j

#print axioms pos

open Classical in
def t (v : V) : ℕ :=
  if h : v ∈ Set.range C.w then
    if h.choose.2 = 0 then C.F.N h.choose.1 else 3
  else 6

lemma t_w (p : Fin k × Fin n) :
    C.t (C.w p) = if p.2 = 0 then C.F.N p.1 else 3 := by
  have hp : C.w p ∈ Set.range C.w := ⟨p,rfl⟩
  rw [t,dite_eq_left hp,C.inj hp.choose_spec]

#print axioms t_w

lemma direction (p : Fin k × Fin n) :
    -asComplex (C.axis p) =
      phase (60*C.t (C.w (panelSucc k n p)))*asComplex (C.axis (panelSucc k n p)) := by
  obtain ⟨i,j⟩ := p
  rw [C.t_w]
  by_cases hj : j.val+1<n
  · have hne : (⟨j.val+1,hj⟩ : Fin n) ≠ 0 := by
      intro h
      exact Nat.succ_ne_zero _ (congrArg Fin.val h)
    simp only [panelSucc_step i j hj,ite_eq_right hne,axis]
    norm_num [phase_180]
  rw [panelSucc_wrap i j (by omega)]
  simpa [axis] using C.F.direction i

#print axioms direction

variable {T I : Type} (M : Mesh V T I (Fin k × Fin n)) (hz : M.coord = z)
  (hw : M.w = C.w) (hs : M.s = panelSucc k n)

def walls : Walls M where
  base := C.base
  axis := C.axis
  g := C.g
  u := C.u
  t := C.t
  unit p := C.F.unit p.1
  run p := by unfold g; linarith only [(C.row p.1).gap p.2,r_pos]
  height p := ⟨((C.row p.1).low p.2.castSucc).1,((C.row p.1).low p.2.castSucc).2.le⟩
  step := by
    rintro ⟨i,j⟩
    rw [hs,(C.next i j).1]
    exact (shift_chain _ _ _ _ _).symm
  first p := by
    rw [hz,hw,w,(C.row p.1).at_site]
    ext <;> simp [base,axis,u,shift]
  last := by
    rintro ⟨i,j⟩
    rw [hz,hw,hs,C.end_site,(C.next i j).2,(C.row i).at_site]
    exact (shift_chain _ _ _ _ _).symm
  inner v hv := by rw [hw] at hv; rw [t,dite_eq_right hv]
  boundary p := by rw [hw,C.t_w]; split; exact C.F.bound _; exact le_rfl
  direction p := by
    rw [hw,hs]
    simpa using C.direction ((panelSucc k n).symm p)

#print axioms walls

lemma area : (C.walls M hz hw hs).area = ∑ i, L*wedge (C.F.P i) (C.F.D i) := by
  change (∑ p, wedge (C.base p) (C.base (M.s p))) = _
  rw [hs,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fun j => (C.next i j).1]
  simp only [base,shifted_wedge,← Finset.sum_mul,Row.sum_gap]

#print axioms area

lemma perimeter : (C.walls M hz hw hs).perimeter = k*L := by
  change (∑ p, C.g p) = _
  rw [Fintype.sum_prod_type]
  simp only [g,Row.sum_gap]
  simp

#print axioms perimeter

lemma turns : (C.walls M hz hw hs).turns = ∑ i, (3-(C.F.N i : ℝ)) := by
  change (∑ p, (3-(C.t (M.w p) : ℝ))) = _
  rw [hw,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp [C.t_w]
  · intro j _ hj
    simp [C.t_w,hj]
  · simp

#print axioms turns
end Circuit

structure BoundaryData {V : Type} [Fintype V] (z : V → Point) (listed : Face → Prop)
    (W : Type) [Fintype W] (A B : ℝ) where
  w : W → V
  s : Equiv.Perm W
  hw : Function.Injective w
  cycle : ∀ i j, ∃ n : ℕ, (s^[n]) i = j
  O : Point
  pos : ∀ i, 0 < turn (z (w i)) (z (w (s i))) O
  links : ∀ f, listed f → ∃ i, (f.a = z (w i) ∧ f.b = z (w (s i))) ∨
      (f.b = z (w i) ∧ f.a = z (w (s i)))
  realize : ∀ {T I : Type} [Fintype T] [Fintype I] (M : Mesh V T I W),
    M.coord=z → M.w=w → M.s=s → ∃ L : Walls M, L.Tight ∧ 4*L.area/r=A ∧ L.perimeter=B

def touches (f : Face) (a b : Point) :=
  (f.a = a ∧ f.b = b) ∨ (f.b = a ∧ f.a = b)

lemma touches.swap {f : Face} {a b : Point} (h : touches f a b) : touches f b a :=
  h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

#print axioms touches.swap

namespace Circuit
variable {V : Type} [Fintype V] {z : V → Point} {L : ℝ} {k n : ℕ} [NeZero k] [NeZero n]
  (C : Circuit z L k n)

def data {listed : Face → Prop} {A B : ℝ}
    (links : ∀ f, listed f → ∃ i, ∃ j : Fin n,
      touches f (z ((C.row i).site j.castSucc)) (z ((C.row i).site j.succ)))
    (ht : (∑ i, (3-(C.F.N i : ℝ))) ≤ 6)
    (ha : 4*(∑ i, L*wedge (C.F.P i) (C.F.D i))/r=A)
    (hb : k*L=B) (hs : A+B+2-2*Fintype.card V<2) :
    BoundaryData z listed (Fin k × Fin n) A B where
  w := C.w
  s := panelSucc k n
  hw := C.inj
  cycle := panelSucc_cycle
  O := C.F.O
  pos := C.pos
  links := by
    intro f hf
    obtain ⟨i,j,h⟩ := links f hf
    exact ⟨(i,j),by rw [C.end_site]; exact h⟩
  realize := by
    intro T I _ _ M hz hw hp
    have h1 := (congrArg (fun a => 4*a/r) (C.area M hz hw hp)).trans ha
    have h2 := (C.perimeter M hz hw hp).trans hb
    refine ⟨C.walls M hz hw hp,⟨?_,?_⟩,h1,h2⟩
    · rw [C.turns]; exact ht
    · unfold Walls.surplus containerSurplus
      rw [h1,h2]
      exact hs

#print axioms data
end Circuit

lemma phase_60 : phase 60 = ⟨1/2,r/2⟩ := by
  unfold phase
  rw [show 60*Real.pi/180 = Real.pi/3 by ring]
  apply Complex.ext <;> simp only [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_div_three,Real.sin_pi_div_three]

#print axioms phase_60

lemma phase_120 : phase 120 = ⟨-1/2,r/2⟩ := by
  rw [show (120:ℝ) = 60+60 by norm_num,phase_add,phase_60]
  apply Complex.ext <;> simp <;> linarith only [r_sq]

#print axioms phase_120

variable {L : ℝ}

def triP (L : ℝ) : Fin 3 → Point := ![(0,0),(L,0),(L/2,r*L/2)]
def triD : Fin 3 → Point := ![(1,0),(-1/2,r/2),(-1/2,-r/2)]
def rhoP (L : ℝ) : Fin 4 → Point := ![(0,0),(L/2,-r*L/2),(L,0),(L/2,r*L/2)]
def rhoD : Fin 4 → Point := ![(1/2,-r/2),(1/2,r/2),(-1/2,r/2),(-1/2,-r/2)]
def rhoN : Fin 4 → ℕ := ![2,1,2,1]

lemma triD_unit (i : Fin 3) : (triD i).1^2+(triD i).2^2=1 := by
  fin_cases i <;> norm_num [triD] <;> linarith only [r_sq]

#print axioms triD_unit

lemma rhoD_unit (i : Fin 4) : (rhoD i).1^2+(rhoD i).2^2=1 := by
  fin_cases i <;> norm_num [rhoD] <;> linarith only [r_sq]

#print axioms rhoD_unit

lemma tri_walk (i : Fin 3) : triP L (i+1) = shift (triP L i) (triD i) L 0 := by
  fin_cases i <;> norm_num [shift,triP,triD] <;> ring_nf <;> simp

#print axioms tri_walk

lemma rho_walk (i : Fin 4) : rhoP L (i+1) = shift (rhoP L i) (rhoD i) L 0 := by
  fin_cases i <;> norm_num [shift,rhoP,rhoD] <;> ring_nf <;> simp

#print axioms rho_walk

lemma tri_dir (i : Fin 3) : -asComplex (triD i)=phase 60*asComplex (triD (i+1)) := by
  fin_cases i <;> apply Complex.ext <;> norm_num [triD,asComplex,phase_60] <;> linarith only [r_sq]

#print axioms tri_dir

lemma rho_dir (i : Fin 4) :
    -asComplex (rhoD i)=phase (60*rhoN (i+1))*asComplex (rhoD (i+1)) := by
  fin_cases i <;> apply Complex.ext <;> norm_num [rhoD,rhoN,asComplex,phase_60,phase_120] <;>
    linarith only [r_sq]

#print axioms rho_dir

lemma tri_center (hL : r < L) (i : Fin 3) :
    ∃ x h, (L/2,r*L/6) = shift (triP L i) (triD i) x h ∧ 1/2<h ∧ x≤r*h ∧ L-x≤r*h := by
  have hl := mul_lt_mul_of_pos_left hL r_pos
  have hs := congrArg (fun t => L*t) r_sq
  refine ⟨L/2,r*L/6,?_,by linarith only [hl,r_sq],by linarith only [hs],by linarith only [hs]⟩
  fin_cases i <;> apply Prod.ext <;> norm_num [triP,triD,shift] <;> linarith only [hs]

#print axioms tri_center

lemma rho_center (hL : r < L) (i : Fin 4) :
    ∃ x h, (L/2,0) = shift (rhoP L i) (rhoD i) x h ∧ 1/2<h ∧ x≤r*h ∧ L-x≤r*h := by
  have hl := mul_lt_mul_of_pos_left hL r_pos
  have hs := congrArg (fun t => L*t) r_sq
  refine ⟨(![L/4,3*L/4,L/4,3*L/4] : Fin 4 → ℝ) i,r*L/4,?_,by linarith only [hl,r_sq],?_⟩
  · fin_cases i <;> apply Prod.ext <;> norm_num [rhoP,rhoD,shift] <;> linarith only [hs]
  · fin_cases i <;> norm_num <;> constructor <;> linarith only [hs,hL,r_pos]

#print axioms rho_center

lemma tri_distinct (hL : r < L) : Function.Injective (triP L) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triP] <;> grind [r_pos]

#print axioms tri_distinct

lemma rho_distinct (hL : r < L) : Function.Injective (rhoP L) := by
  have hl := mul_lt_mul_of_pos_left hL r_pos
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [rhoP] <;> grind [r_pos,r_sq]

#print axioms rho_distinct

set_option maxHeartbeats 900000 in
lemma tri_apart (i j : Fin 3) (hij : i ≠ j) (x u : ℝ)
    (hx : r/2<x) (hy : r/2<L-x) (_hu : 0≤u) (hv : u<1/2) :
    1/2 ≤ normalHeight (triP L j) (triD j) (shift (triP L i) (triD i) x u) := by
  have a := mul_lt_mul_of_pos_left hx r_pos
  have b := mul_lt_mul_of_pos_left hy r_pos
  have c := congrArg (fun t => u*t) r_sq
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
    norm_num [normalHeight,shift,triP,triD]; linarith only [a,b,c,r_sq,hv]

#print axioms tri_apart

set_option maxHeartbeats 1300000 in
lemma rho_apart (i j : Fin 4) (hij : i ≠ j) (x u : ℝ)
    (hx : r/2<x) (hy : r/2<L-x) (hu : 0≤u) (hv : u<1/2) :
    1/2 ≤ normalHeight (rhoP L j) (rhoD j) (shift (rhoP L i) (rhoD i) x u) := by
  have a := mul_lt_mul_of_pos_left hx r_pos
  have b := mul_lt_mul_of_pos_left hy r_pos
  have c := congrArg (fun t => u*t) r_sq
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
    norm_num [normalHeight,shift,rhoP,rhoD]; linarith only [a,b,c,r_sq,hu,hv]

#print axioms rho_apart

def triFrame (hL : r < L) : Frame 3 L where
  P := triP L
  D := triD
  N := fun _ => 1
  O := (L/2,r*L/6)
  unit := triD_unit
  walk := tri_walk
  direction := by intro i; simpa using tri_dir i
  bound := by intro i; decide
  center := tri_center hL
  distinct := tri_distinct hL
  apart := tri_apart

def rhoFrame (hL : r < L) : Frame 4 L where
  P := rhoP L
  D := rhoD
  N := rhoN
  O := (L/2,0)
  unit := rhoD_unit
  walk := rho_walk
  direction := rho_dir
  bound := by intro i; fin_cases i <;> decide
  center := rho_center hL
  distinct := rho_distinct hL
  apart := rho_apart

lemma tri_area :
    4*(∑ i, L*wedge (triP L i) (triD i))/r=L^2 := by
  apply (div_eq_iff r_pos.ne').mpr
  norm_num [Fin.sum_univ_succ,wedge,triP,triD]
  ring

#print axioms tri_area

lemma rho_area :
    4*(∑ i, L*wedge (rhoP L i) (rhoD i))/r=2*L^2 := by
  apply (div_eq_iff r_pos.ne').mpr
  norm_num [Fin.sum_univ_succ,wedge,rhoP,rhoD]
  ring

#print axioms rho_area

open OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
variable {m n k : ℕ} {P : Normalized m L}

namespace Row
variable {V : Type} {z : V → Point} {A D : Point}
  (W : P.Wall n) (e : Fin m → V) (hd : D.1^2+D.2^2=1)

def forward (hc : ∀ i, P.y i < 1/2 → z (e i) = shift A D (P.x i) (P.y i)) :
    Row z L n A D where
  site j := e (W.site j)
  x := W.X
  u := W.Y
  unit := hd
  at_site j := hc _ (W.low j)
  first := W.start
  last := W.finish
  low j := ⟨W.Y_nonneg j,W.Y_lt j⟩
  gap := W.gap_gt

def backward (hc : ∀ i, P.y i < 1/2 → z (e i) = shift A D (L-P.x i) (P.y i)) :
    Row z L n A D where
  site j := e (W.site j.rev)
  x j := L-W.X j.rev
  u j := W.Y j.rev
  unit := hd
  at_site j := hc _ (W.low j.rev)
  first := by simp [W.finish.1,W.finish.2]
  last := by simp [W.start.1,W.start.2]
  low j := ⟨W.Y_nonneg j.rev,W.Y_lt j.rev⟩
  gap j := by
    rw [Fin.rev_castSucc,Fin.rev_succ]
    have h := W.gap_gt j.rev
    rw [W.gap_eq] at h
    linarith only [h]

#print axioms forward
#print axioms backward
end Row

namespace Circuit
variable {V : Type} {z : V → Point} [NeZero k] (C : Circuit z L k n)

def hasLink (f : Face) :=
  ∃ i, ∃ j : Fin n, touches f (z ((C.row i).site j.castSucc)) (z ((C.row i).site j.succ))

lemma ascending (i : Fin k) (W : P.Wall n) (e : Fin m → V)
    (he : ∀ j, (C.row i).site j = e (W.site j))
    {l : ℕ} (B : P.Wall l) (a : Fin l) {f : Face}
    (h : touches f (z (e (B.site a.castSucc))) (z (e (B.site a.succ)))) :
    C.hasLink f := by
  obtain ⟨j,hj,hj'⟩ := W.sites_unique B a
  exact ⟨i,j,by rw [he,he,hj,hj']; exact h⟩

#print axioms ascending

lemma descending (i : Fin k) (W : P.Wall n) (e : Fin m → V)
    (he : ∀ j, (C.row i).site j = e (W.site j.rev))
    {l : ℕ} (B : P.Wall l) (a : Fin l) {f : Face}
    (h : touches f (z (e (B.site a.castSucc))) (z (e (B.site a.succ)))) :
    C.hasLink f := by
  obtain ⟨j,hj,hj'⟩ := W.sites_unique B a
  refine ⟨i,j.rev,?_⟩
  rw [he,he,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev,hj,hj']
  exact h.swap

#print axioms descending

end Circuit

open Normalized

lemma base_shift (p : Point) : p = shift (triP L 0) (triD 0) p.1 p.2 := by
  simp [triP,triD,shift]

#print axioms base_shift

lemma right_shift (p : Point) :
    p = shift (triP L 1) (triD 1) (bisect (L-p.1,p.2)).1 (bisect (L-p.1,p.2)).2 := by
  apply Prod.ext <;> norm_num [triP,triD,shift,bisect] <;>
    linarith only [congrArg (fun t => (L-p.1)*t) r_sq,congrArg (fun t => p.2*t) r_sq]

#print axioms right_shift

lemma left_shift (p : Point) :
    p = shift (triP L 2) (triD 2) (L-(bisect p).1) (bisect p).2 := by
  apply Prod.ext <;> norm_num [triP,triD,shift,bisect] <;>
    linarith only [congrArg (fun t => p.1*t) r_sq,congrArg (fun t => p.2*t) r_sq]

#print axioms left_shift

def triangleCircuit (h : r < L) (U : P.Wall n) (V : P.tilt.Wall n)
    (W : P.reverse.tilt.Wall n) : Circuit P.coord L 3 n where
  F := triFrame h
  row := by
    rintro ⟨_ | _ | _ | i,hi⟩
    · exact Row.forward (z:=P.coord) (A:=triP L 0) U id (triD_unit 0) fun j _ =>
        base_shift (P.coord j)
    · exact Row.forward (z:=P.coord) (A:=triP L 1) W id (triD_unit 1) fun j _ =>
        right_shift (P.coord j)
    · exact Row.backward (z:=P.coord) (A:=triP L 2) V id (triD_unit 2) fun j _ =>
        left_shift (P.coord j)
    · omega

#print axioms triangleCircuit

lemma triangle_links (h : r < L) (U : P.Wall n) (V : P.tilt.Wall n)
    (W : P.reverse.tilt.Wall n) (f : Face) (hf : P.Listed f) :
    (triangleCircuit h U V W).hasLink f := by
  obtain ⟨Q,hQ,l,B,_,_,a,ha⟩ := hf
  let C := triangleCircuit h U V W
  rcases hQ with rfl|rfl|rfl
  · exact C.ascending 0 U id (fun j => rfl) B a ha
  · exact C.descending 2 V id (fun j => rfl) B a ha
  · exact C.ascending 1 W id (fun j => rfl) B a ha

#print axioms triangle_links

lemma reflected_shift0 (p : Point) :
    p = shift (rhoP L 0) (rhoD 0) ((copyFrame L false true p).1)
      (copyFrame L false true p).2 := by
  apply Prod.ext <;> norm_num [rhoP,rhoD,shift,copyFrame,bisect,reflectAxes] <;>
    linarith only [congrArg (fun t => p.1*t) r_sq,congrArg (fun t => p.2*t) r_sq]

#print axioms reflected_shift0

lemma reflected_shift1 (p : Point) :
    p = shift (rhoP L 1) (rhoD 1) (L-(copyFrame L true true p).1)
      (copyFrame L true true p).2 := by
  apply Prod.ext <;> norm_num [rhoP,rhoD,shift,copyFrame,bisect,reflectAxes] <;>
    linarith only [congrArg (fun t => (L-p.1)*t) r_sq,congrArg (fun t => p.2*t) r_sq]

#print axioms reflected_shift1

lemma reflected_shift2 (p : Point) :
    p = shift (rhoP L 2) (rhoD 2) ((copyFrame L true false p).1)
      (copyFrame L true false p).2 := by
  apply Prod.ext <;> norm_num [rhoP,rhoD,shift,copyFrame,bisect,reflectAxes] <;>
    linarith only [congrArg (fun t => (L-p.1)*t) r_sq,congrArg (fun t => p.2*t) r_sq]

#print axioms reflected_shift2

lemma reflected_shift3 (p : Point) :
    p = shift (rhoP L 3) (rhoD 3) (L-(copyFrame L false false p).1)
      (copyFrame L false false p).2 := by
  apply Prod.ext <;> norm_num [rhoP,rhoD,shift,copyFrame,bisect,reflectAxes] <;>
    linarith only [congrArg (fun t => p.1*t) r_sq,congrArg (fun t => p.2*t) r_sq]

#print axioms reflected_shift3

def rhombusCircuit (h : r < L) (U : (P.outsideWall false).Wall n)
    (V : (P.outsideWall true).Wall n) : Circuit P.copyCoord L 4 n where
  F := rhoFrame h
  row := by
    rintro ⟨_ | _ | _ | _ | i,hi⟩
    · refine Row.forward (z:=P.copyCoord) (A:=rhoP L 0) U (P.outerSite true) (rhoD_unit 0) ?_
      intro j hj
      have he := reflected_shift0 (L:=L) (P.copyCoord (P.outerSite true j))
      rw [P.copyFrame_site false true j hj] at he
      exact he
    · refine Row.backward (z:=P.copyCoord) (A:=rhoP L 1) V (P.outerSite true) (rhoD_unit 1) ?_
      intro j hj
      have he := reflected_shift1 (L:=L) (P.copyCoord (P.outerSite true j))
      rw [P.copyFrame_site true true j hj] at he
      exact he
    · refine Row.forward (z:=P.copyCoord) (A:=rhoP L 2) V (P.outerSite false) (rhoD_unit 2) ?_
      intro j hj
      have he := reflected_shift2 (L:=L) (P.copyCoord (P.outerSite false j))
      rw [P.copyFrame_site true false j hj] at he
      exact he
    · refine Row.backward (z:=P.copyCoord) (A:=rhoP L 3) U (P.outerSite false) (rhoD_unit 3) ?_
      intro j hj
      have he := reflected_shift3 (L:=L) (P.copyCoord (P.outerSite false j))
      rw [P.copyFrame_site false false j hj] at he
      exact he
    · omega

#print axioms rhombusCircuit

lemma rhombus_links (h : r < L) (U : (P.outsideWall false).Wall n)
    (V : (P.outsideWall true).Wall n) (f : Face) (hf : P.RhombusListed f) :
    (rhombusCircuit (P:=P) h U V).hasLink f := by
  obtain ⟨right,below,l,B,_,_,a,ha⟩ := hf
  let C := rhombusCircuit (P:=P) h U V
  have ht := ha.imp_right And.symm
  cases right <;> cases below
  · exact C.descending 3 U (P.outerSite false) (fun j => rfl) B a ht
  · exact C.ascending 0 U (P.outerSite true) (fun j => rfl) B a ht
  · exact C.ascending 2 V (P.outerSite false) (fun j => rfl) B a ht
  · exact C.descending 1 V (P.outerSite true) (fun j => rfl) B a ht

#print axioms rhombus_links

lemma wall_count (P : Normalized m L) (hc : P.strip.card = k) :
    Nonempty (P.Wall (k-1)) := by
  obtain ⟨n,hn,W⟩ := P.exists_wall
  rw [show k-1=n by omega]
  exact W

#print axioms wall_count

lemma triangle_strict (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1) (hL : L < (k:ℝ)-1)
    (h : r < L) : L^2+3*L+2-2*Fintype.card (Fin m) < 2 := by
  have he : 2*(k*(k+1)/2) = k*(k+1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd k with hu|hu
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hu) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hu.add_one) _
  have h2 : 2*m+2=k*(k+1) := by
    have : 20 ≤ k*(k+1) := by nlinarith
    omega
  have h3 : 2*(m:ℝ)+2=(k:ℝ)*(k+1) := by exact_mod_cast h2
  rw [Fintype.card_fin]
  nlinarith only [h3,hL,sq_lt_sq' (by linarith [r_pos] : -((k:ℝ)-1) < L) hL]

#print axioms triangle_strict

lemma rhombus_strict (P : Normalized m L) (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hc : P.strip.card + 1 = k) :
    2*L^2+4*L+2-2*Fintype.card P.Copies < 2 := by
  have h2 : (Fintype.card P.Copies : ℝ)+1=(k:ℝ)^2 := by
    exact_mod_cast P.square_count hk hm hc
  have h := P.long_side hk hm hL
  nlinarith only [h2,hL,sq_lt_sq' (by linarith [r_pos] : -((k:ℝ)-1) < L) hL]

#print axioms rhombus_strict

/-- The three physical wall lists form a simple cycle. Indexing any mesh
with it gives a tight system of walls with the triangle's reference area. -/
theorem triangle_cycle (P : Normalized m L) (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hf : P.Full k) :
    Nonempty (BoundaryData P.coord P.Listed (Fin 3 × Fin (k-1)) (L^2) (3*L)) := by
  have h := P.long_side hk hm hL
  let : NeZero (k-1) := ⟨by omega⟩
  obtain ⟨U⟩ := wall_count P hf.1
  obtain ⟨V⟩ := wall_count P.tilt hf.2.1
  obtain ⟨W⟩ := wall_count P.reverse.tilt hf.2.2
  refine ⟨(triangleCircuit h U V W).data (triangle_links h U V W) ?_ tri_area
    (by norm_num) (triangle_strict hk hm hL h)⟩
  change (∑ _ : Fin 3, (3-(↑(1 : ℕ) : ℝ))) ≤ 6
  norm_num

#print axioms triangle_cycle

/-- The four reflected lists yield the doubled packing's boundary cycle.
The shared base is absent from the cycle. -/
theorem rhombus_cycle (P : Normalized m L) (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hc : P.strip.card+1=k) :
    Nonempty (BoundaryData P.copyCoord P.RhombusListed (Fin 4 × Fin (k-1))
      (2*L^2) (4*L)) := by
  have h := P.long_side hk hm hL
  let : NeZero (k-1) := ⟨by omega⟩
  obtain ⟨U⟩ := wall_count _ (P.outside_count hk hm hL hc false)
  obtain ⟨V⟩ := wall_count _ (P.outside_count hk hm hL hc true)
  refine ⟨(rhombusCircuit (P:=P) h U V).data (rhombus_links (P:=P) h U V)
    ?_ rho_area (by norm_num) (rhombus_strict P hk hm hL hc)⟩
  change (∑ i, (3-(rhoN i : ℝ))) ≤ 6
  norm_num [rhoN,Fin.sum_univ_succ]

#print axioms rhombus_cycle

end
end ErdosOlerCore.Delaunay
