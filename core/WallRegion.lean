import WallCounts

/-! Open polygonal regions for the original and doubled packing.
In each wall frame the boundary is a continuous piecewise linear graph,
extended by zero off the side. Contraction toward the center puts every
site in the closure, including sites on a supporting line. -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
noncomputable section
open Filter Topology ErdosOlerCore.Delaunay
namespace Normalized

variable {m n k : ℕ} {L : ℝ} {P Q : Normalized m L}
local notation "r" => Real.sqrt 3

namespace Wall
variable (W : P.Wall n)

def X (i : Fin (n+1)) := P.x (W.site i)
def Y (i : Fin (n+1)) := P.y (W.site i)

theorem increasing : StrictMono W.X := W.mono
theorem Y_nonneg (i) : 0 ≤ W.Y i := (P.inside _).1
theorem Y_lt (i) : W.Y i < 1/2 := W.low i
theorem start : W.X 0 = 0 ∧ W.Y 0 = 0 := W.first_site
theorem finish : W.X (Fin.last n) = L ∧ W.Y (Fin.last n) = 0 := W.last_site

#print axioms increasing
#print axioms Y_nonneg
#print axioms Y_lt
#print axioms start
#print axioms finish

def ramp (i : Fin n) (x : ℝ) := (x-W.X i.castSucc) / W.gap i
def rise (i : Fin n) (x : ℝ) :=
  (W.Y i.succ-W.Y i.castSucc) * min 1 (max 0 (W.ramp i x))

def graph (x : ℝ) : ℝ := ∑ i : Fin n, W.rise i x

theorem graph_continuous : Continuous W.graph := by
  unfold graph rise ramp
  fun_prop

#print axioms graph_continuous

theorem gap_eq (i : Fin n) : W.gap i = W.X i.succ - W.X i.castSucc := rfl
theorem gap_pos (i : Fin n) : 0 < W.gap i := sub_pos.mpr (W.increasing Fin.castSucc_lt_succ)

#print axioms gap_eq
#print axioms gap_pos

theorem ramp_bounds (i : Fin n) {x : ℝ} (ha : W.X i.castSucc ≤ x) (hb : x ≤ W.X i.succ) :
    0 ≤ W.ramp i x ∧ W.ramp i x ≤ 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ha) (W.gap_pos i).le,
    (div_le_one (W.gap_pos i)).mpr (by rw [gap_eq]; linarith)⟩

#print axioms ramp_bounds

theorem rise_left (i : Fin n) {x : ℝ} (h : x ≤ W.X i.castSucc) : W.rise i x = 0 := by
  have hz : W.ramp i x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (W.gap_pos i).le
  rw [rise,max_eq_left hz,min_eq_right zero_le_one,mul_zero]

theorem rise_right (i : Fin n) {x : ℝ} (h : W.X i.succ ≤ x) :
    W.rise i x = W.Y i.succ - W.Y i.castSucc := by
  have hz : 1 ≤ W.ramp i x :=
    (one_le_div (W.gap_pos i)).mpr (by rw [gap_eq]; linarith)
  rw [rise,min_eq_left (hz.trans (le_max_right _ _)),mul_one]

#print axioms rise_left
#print axioms rise_right

theorem graph_link (i : Fin n) {x : ℝ} (ha : W.X i.castSucc ≤ x) (hb : x ≤ W.X i.succ) :
    W.graph x = W.Y i.castSucc + (W.Y i.succ-W.Y i.castSucc)*W.ramp i x := by
  let z := W.Y i.castSucc + (W.Y i.succ-W.Y i.castSucc)*W.ramp i x
  let f (j : Fin (n+1)) := if j ≤ i.castSucc then W.Y j else z
  have h (j : Fin n) : W.rise j x = f j.succ - f j.castSucc := by
    rcases lt_trichotomy j i with h|rfl|h
    · have hu : j.succ ≤ i.castSucc := h
      rw [W.rise_right j ((W.increasing.monotone hu).trans ha)]
      simp only [f,ite_eq_left hu,ite_eq_left (Fin.castSucc_lt_succ.le.trans hu)]
    · obtain ⟨hu,hv⟩ := W.ramp_bounds j ha hb
      rw [rise,max_eq_right hu,min_eq_right hv]
      simp only [f,ite_eq_right (not_le.mpr Fin.castSucc_lt_succ),ite_eq_left le_rfl,z]
      ring
    · have hu : i.succ ≤ j.castSucc := h
      have hv := Fin.castSucc_lt_succ.trans_le hu
      rw [W.rise_left j (hb.trans (W.increasing.monotone hu))]
      simp only [f,ite_eq_right (not_le.mpr hv),ite_eq_right (not_le.mpr
        (hv.trans Fin.castSucc_lt_succ)),sub_self]
  have ht : i.castSucc < Fin.last n := i.isLt
  rw [graph,Finset.sum_congr rfl (fun j _ => h j),telescoping]
  simp only [f,ite_eq_right (not_le.mpr ht),ite_eq_left (Fin.zero_le _),W.start.2,sub_zero,z]

#print axioms graph_link

theorem graph_site (j : Fin (n+1)) : W.graph (W.X j) = W.Y j := by
  let f (i : Fin (n+1)) := if i ≤ j then W.Y i else W.Y j
  have h (i : Fin n) : W.rise i (W.X j) = f i.succ - f i.castSucc := by
    by_cases hu : i.succ ≤ j
    · rw [W.rise_right _ (W.increasing.monotone hu)]
      simp only [f,ite_eq_left hu,ite_eq_left (Fin.castSucc_lt_succ.le.trans hu)]
    have hv : j ≤ i.castSucc := Nat.le_of_lt_succ (show j.val < i.val+1 from lt_of_not_ge hu)
    rw [W.rise_left _ (W.increasing.monotone hv)]
    simp only [f,ite_eq_right hu]
    split
    · rename_i h'
      rw [le_antisymm h' hv,sub_self]
    · rw [sub_self]
  have ht : f (Fin.last n) = W.Y j := by
    unfold f
    split
    · rename_i h'
      rw [le_antisymm h' (Fin.le_last j)]
    · rfl
  rw [graph, Finset.sum_congr rfl (fun i _ => h i),telescoping,ht]
  simp [f,W.start.2]

#print axioms graph_site

theorem interval {x : ℝ} (h : x ∈ Set.Icc 0 L) :
    ∃ i : Fin n, W.X i.castSucc ≤ x ∧ x ≤ W.X i.succ := by
  obtain ⟨i,a,b⟩ := sign_change (fun j => x-W.X j) W.links_pos
    (by rw [W.start.1]; linarith [h.1]) (by rw [W.finish.1]; linarith [h.2])
  exact ⟨i,sub_nonneg.mp a,sub_nonpos.mp b⟩

#print axioms interval

theorem graph_out {x : ℝ} (h : x ∉ Set.Icc 0 L) : W.graph x = 0 := by
  by_cases ha : x ≤ 0
  · exact Finset.sum_eq_zero (fun i _ => W.rise_left i (ha.trans (P.x_bounds _).1))
  have hb : L ≤ x := le_of_not_gt (fun e => h ⟨(lt_of_not_ge ha).le,e.le⟩)
  rw [graph, Finset.sum_congr rfl (fun i _ => W.rise_right i ((P.x_bounds _).2.trans hb)),
    telescoping,W.start.2,W.finish.2,sub_self]

#print axioms graph_out

theorem graph_bounds (x : ℝ) : 0 ≤ W.graph x ∧ W.graph x < 1/2 := by
  by_cases h : x ∈ Set.Icc 0 L
  · obtain ⟨i,ha,hb⟩ := W.interval h
    obtain ⟨a,b⟩ := W.ramp_bounds i ha hb
    rw [W.graph_link i ha hb]
    constructor
    · linarith only [mul_nonneg (W.Y_nonneg i.succ) a,
        mul_nonneg (W.Y_nonneg i.castSucc) (sub_nonneg.mpr b)]
    · have hu := W.Y_lt i.castSucc
      have hv := W.Y_lt i.succ
      rcases a.eq_or_lt with he|he
      · rw [← he,mul_zero,add_zero]; exact hu
      · linarith only [mul_lt_mul_of_pos_right hv he,
          mul_le_mul_of_nonneg_right hu.le (sub_nonneg.mpr b)]
  · rw [W.graph_out h]
    norm_num

#print axioms graph_bounds

end Wall


def toward (z o : Point) (s : ℝ) : Point := (1-s) • z + s • o

theorem toward_lim (z o : Point) : Tendsto (toward z o) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous (toward z o) := by unfold toward; fun_prop
  simpa [toward] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

#print axioms toward_lim

structure Center (L : ℝ) (o : Point) : Prop where
  high : 1/2 < o.2
  left : o.1 ≤ r*o.2
  right : L-o.1 ≤ r*o.2

namespace Wall
variable (W : P.Wall n)

theorem wedge (i : Fin (n+1)) : r*W.Y i ≤ W.X i ∧ r*W.Y i ≤ L-W.X i := by
  have near (j : Fin (n+1)) (h : i ≠ j) : r*W.Y i ≤ |W.X i-W.X j| := by
    have hn : W.site i ≠ W.site j := fun he => h (W.mono.injective (congrArg P.x he))
    have hg : r/2 < |W.X i-W.X j| := P.strip_gap _ _ (W.low _) (W.low _) hn
    linarith only [hg,mul_lt_mul_of_pos_left (W.Y_lt i) Rhombus.positive]
  have hb : 0 ≤ W.X i ∧ W.X i ≤ L := P.x_bounds _
  constructor
  · by_cases e : i = 0
    · rw [e,W.start.1,W.start.2,mul_zero]
    simpa only [W.start.1,sub_zero,abs_of_nonneg hb.1] using near 0 e
  · by_cases e : i = Fin.last n
    · rw [e,W.finish.1,W.finish.2,mul_zero,sub_self]
    simpa only [W.finish.1,abs_sub_comm (W.X i) L,abs_of_nonneg (sub_nonneg.mpr hb.2)]
      using near (Fin.last n) e

#print axioms wedge

def line (i : Fin n) (x : ℝ) :=
  W.Y i.castSucc + (W.Y i.succ-W.Y i.castSucc)*W.ramp i x

theorem line_center {o : Point} (ho : Center L o) (i : Fin n) :
    W.line i o.1 < o.2 := by
  have hdrop := sub_pos.mpr ((W.Y_lt i.castSucc).trans ho.high)
  have hdx : |o.1-W.X i.castSucc| ≤ r*(o.2-W.Y i.castSucc) := by
    obtain ⟨a,b⟩ := W.wedge i.castSucc
    apply abs_le.mpr
    constructor <;> linarith only [a,b,ho.left,ho.right]
  have hdy : |W.Y i.succ-W.Y i.castSucc| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [W.Y_nonneg i.succ,W.Y_lt i.castSucc],
     by linarith [W.Y_nonneg i.castSucc,W.Y_lt i.succ]⟩
  have hprod := mul_le_mul hdy hdx (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hprod
  unfold line ramp
  rw [← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ (W.gap_pos i)]
  exact lt_of_le_of_lt ((le_abs_self _).trans hprod)
    (by linarith only [mul_lt_mul_of_pos_right (W.gap_gt i) hdrop])

#print axioms line_center

def above : Set Point := {z | W.graph z.1 < z.2}

theorem above_open : IsOpen W.above :=
  isOpen_lt (W.graph_continuous.comp continuous_fst) continuous_snd

#print axioms above_open

theorem at_site (j : Fin m) : W.graph (P.x j) ≤ P.y j := by
  by_cases h : P.y j < 1/2
  · obtain ⟨i,rfl⟩ := W.all j h
    exact (W.graph_site i).le
  · exact (W.graph_bounds _).2.le.trans (le_of_not_gt h)

#print axioms at_site

theorem move_above {z o : Point} (hz : W.graph z.1 ≤ z.2) (ho : Center L o) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, toward z o s ∈ W.above := by
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1 :=
    (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have he (i : Fin n) : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (toward z o s).1 ∈ Set.Icc (W.X i.castSucc) (W.X i.succ) →
      W.line i (toward z o s).1 < (toward z o s).2 := by
    by_cases hm : z.1 ∈ Set.Icc (W.X i.castSucc) (W.X i.succ)
    · have hf : W.line i z.1 ≤ z.2 := (W.graph_link i hm.1 hm.2).symm.le.trans hz
      filter_upwards [hs] with s hs'
      intro _
      have heq : W.line i (toward z o s).1 = (1-s)*W.line i z.1 + s*W.line i o.1 := by
        simp only [line,ramp,toward,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
        ring
      rw [heq]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hs'.2.le))
        (mul_lt_mul_of_pos_left (W.line_center ho i) hs'.1)
    · have hl : Tendsto (fun s => (toward z o s).1) (𝓝[>] 0) (𝓝 z.1) :=
        continuous_fst.continuousAt.tendsto.comp (toward_lim z o)
      filter_upwards [hl.eventually (isClosed_Icc.isOpen_compl.mem_nhds hm)] with s h
      exact fun h' => False.elim (h h')
  filter_upwards [hs,eventually_all.mpr he] with s hs' h
  change W.graph (toward z o s).1 < (toward z o s).2
  by_cases hm : (toward z o s).1 ∈ Set.Icc 0 L
  · obtain ⟨i,a,b⟩ := W.interval hm
    rw [W.graph_link i a b]
    exact h i ⟨a,b⟩
  · rw [W.graph_out hm]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs'.2.le)
      ((W.graph_bounds _).1.trans hz)) (mul_pos hs'.1 (by linarith [ho.high]))

#print axioms move_above

theorem graph_segment {z : Point} (hx : z.1 ∈ Set.Icc 0 L) (hy : W.graph z.1 = z.2) :
    ∃ (i : Fin n) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
      z = a • P.coord (W.site i.castSucc) + b • P.coord (W.site i.succ) := by
  obtain ⟨i,ha,hb⟩ := W.interval hx
  obtain ⟨hu,hv⟩ := W.ramp_bounds i ha hb
  refine ⟨i,1-W.ramp i z.1,W.ramp i z.1,sub_nonneg.mpr hv,hu,by ring,?_⟩
  ext
  · change z.1 = (1-W.ramp i z.1)*W.X i.castSucc + W.ramp i z.1*W.X i.succ
    have he : W.ramp i z.1 * W.gap i = z.1-W.X i.castSucc :=
      div_mul_cancel₀ _ (W.gap_pos i).ne'
    rw [W.gap_eq] at he
    linarith only [he]
  · change z.2 = (1-W.ramp i z.1)*W.Y i.castSucc + W.ramp i z.1*W.Y i.succ
    rw [W.graph_link i ha hb] at hy
    linarith only [hy]

#print axioms graph_segment

end Wall

/-- A wall with coordinates in the common ambient plane. -/
structure Panel (m : ℕ) (L : ℝ) where
  Q : Normalized m L
  n : ℕ
  wall : Q.Wall n
  frame : Point → Point
  site : Fin m → Point
  cont : Continuous frame
  inj : Function.Injective frame
  affine : ∀ x y : Point, ∀ a b : ℝ, a+b = 1 →
    frame (a • x + b • y) = a • frame x + b • frame y
  at_wall : ∀ i, Q.y i < 1/2 → frame (site i) = Q.coord i

variable {I : Type} (s : I → Panel m L)

def polygon : Set Point := {z | ∀ i, (s i).frame z ∈ (s i).wall.above}

def envelope : Set Point := {z | ∀ i,
  (s i).wall.graph ((s i).frame z).1 ≤ ((s i).frame z).2}

theorem polygon_open [Finite I] : IsOpen (polygon s) := by
  rw [polygon,Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => (s i).wall.above_open.preimage (s i).cont)

#print axioms polygon_open

theorem closure_subset : closure (polygon s) ⊆ envelope s := by
  intro z hz i
  have cont := (s i).cont
  have hcl : IsClosed {u | (s i).wall.graph ((s i).frame u).1 ≤ ((s i).frame u).2} :=
    isClosed_le ((s i).wall.graph_continuous.comp cont.fst) cont.snd
  exact closure_minimal (s := polygon s) (fun x h => (show (s i).wall.graph ((s i).frame x).1 < ((s i).frame x).2 from h i).le) hcl hz

#print axioms closure_subset

theorem envelope_subset [Finite I] {o : Point} (h : ∀ i, Center L ((s i).frame o)) :
    envelope s ⊆ closure (polygon s) := by
  intro z hz
  have hi (i) : ∀ᶠ t : ℝ in 𝓝[>] 0, (s i).frame (toward z o t) ∈ (s i).wall.above := by
    filter_upwards [(s i).wall.move_above (hz i) (h i)] with t ht
    rw [toward,(s i).affine _ _ _ _ (by ring)]
    exact ht
  exact mem_closure_of_tendsto (toward_lim z o) (eventually_all.mpr hi)

#print axioms envelope_subset

theorem envelope_base {z : Point} (h : z ∈ envelope s) (i : I) :
    0 ≤ ((s i).frame z).2 := ((s i).wall.graph_bounds _).1.trans (h i)

#print axioms envelope_base

def Panel.A (p : Panel m L) (j : Fin p.n) := p.site (p.wall.site j.castSucc)
def Panel.B (p : Panel m L) (j : Fin p.n) := p.site (p.wall.site j.succ)

theorem Panel.distinct (p : Panel m L) (j : Fin p.n) : p.A j ≠ p.B j := by
  intro he
  have h := congrArg p.frame he
  rw [A,B,p.at_wall _ (p.wall.low _),p.at_wall _ (p.wall.low _)] at h
  exact (p.wall.increasing (Fin.castSucc_lt_succ (i := j))).ne (congrArg Prod.fst h)

#print axioms Panel.distinct

theorem Panel.segment (p : Panel m L) {z : Point} (hx : (p.frame z).1 ∈ Set.Icc 0 L)
    (hy : p.wall.graph (p.frame z).1 = (p.frame z).2) :
    ∃ j, z ∈ convexHull ℝ ({p.A j,p.B j} : Set Point) := by
  obtain ⟨j,a,b,ha,hb,hab,e⟩ := p.wall.graph_segment hx hy
  refine ⟨j,?_⟩
  rw [convexHull_pair]
  refine ⟨a,b,ha,hb,hab,?_⟩
  apply p.inj
  rw [p.affine _ _ _ _ hab,A,B,p.at_wall _ (p.wall.low _),p.at_wall _ (p.wall.low _)]
  exact e.symm

#print axioms Panel.segment

/-- Any frontier point at which equality holds in a given chart belongs
to a link of that wall, provided the supporting line meets the container
only along the true side. -/
theorem boundary_segments [Finite I]
    (axis : ∀ z ∈ envelope s, ∀ i, ((s i).frame z).2 = 0 →
      ((s i).frame z).1 ∈ Set.Icc 0 L) {z : Point} (hz : z ∈ frontier (polygon s)) :
    ∃ i j, z ∈ convexHull ℝ ({(s i).A j,(s i).B j} : Set Point) := by
  have hcl := closure_subset s hz.1
  have hn : z ∉ polygon s := by simpa only [(polygon_open s).interior_eq] using hz.2
  change ¬ ∀ i, (s i).wall.graph ((s i).frame z).1 < ((s i).frame z).2 at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have he := le_antisymm (hcl i) hi
  refine ⟨i,(s i).segment ?_ he⟩
  by_contra h
  exact h (axis z hcl i (he.symm.trans ((s i).wall.graph_out h)))

#print axioms boundary_segments

def BoundaryLink (S : Set Point) (listed : Face → Prop) (A B : Point) : Prop :=
  (∀ F : Finset Face, EmptyCover S F → ∃ f ∈ F, A ∈ f.vertices ∧ B ∈ f.vertices) ∧
  ∀ f : Face, ((f.a=A ∧ f.b=B) ∨ (f.b=A ∧ f.a=B)) → listed f

theorem region_data [Finite I] (S : Set Point) (listed : Face → Prop)
    {o : Point} (center : ∀ i, Center L ((s i).frame o))
    (inside : envelope s ⊆ convexHull ℝ S) (sites : S ⊆ envelope s)
    (axis : ∀ z ∈ envelope s, ∀ i, ((s i).frame z).2 = 0 →
      ((s i).frame z).1 ∈ Set.Icc 0 L)
    (links : ∀ i j, BoundaryLink S listed ((s i).A j) ((s i).B j)) :
    IsOpen (polygon s) ∧ polygon s ⊆ convexHull ℝ S ∧ S ⊆ closure (polygon s) ∧
      ∀ z ∈ frontier (polygon s), ∃ A B : Point, A ≠ B ∧
        z ∈ convexHull ℝ ({A,B} : Set Point) ∧ BoundaryLink S listed A B := by
  refine ⟨polygon_open s,(subset_closure.trans (closure_subset s)).trans inside,
    sites.trans (envelope_subset s center),?_⟩
  intro z hz
  obtain ⟨i,j,h⟩ := boundary_segments s axis hz
  exact ⟨_,_,(s i).distinct j,h,links i j⟩

#print axioms region_data


def wallN (P : Normalized m L) := P.exists_wall.choose
def chosenWall (P : Normalized m L) : P.Wall P.wallN :=
  Classical.choice P.exists_wall.choose_spec.2

theorem copyFrame_cont (L : ℝ) (u v : Bool) : Continuous (copyFrame L u v) := by
  cases u <;> cases v <;> unfold copyFrame bisect reflectAxes <;> simp <;> constructor <;> fun_prop

#print axioms copyFrame_cont

theorem copyFrame_inj (L : ℝ) (u v : Bool) : Function.Injective (copyFrame L u v) := by
  intro p q h
  have d := copyFrame_ds L u v p q
  rw [h] at d
  simp [ds] at d
  ext <;> nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]

#print axioms copyFrame_inj

theorem copyFrame_affine (L : ℝ) (u v : Bool) (x y : Point) (a b : ℝ) (hab : a+b=1) :
    copyFrame L u v (a • x + b • y) = a • copyFrame L u v x + b • copyFrame L u v y := by
  have ha : a = 1-b := by linarith
  subst a
  cases u <;> cases v <;> ext <;> simp [copyFrame,bisect,reflectAxes] <;> ring

#print axioms copyFrame_affine

def outerPanel (P : Normalized m L) (u : Bool) : Panel m L :=
  ⟨P.outsideWall u, _, (P.outsideWall u).chosenWall, copyFrame L u false,
    P.coord, copyFrame_cont .., copyFrame_inj .., copyFrame_affine L u false,
    by intro i _; cases u <;> rfl⟩

def trianglePanels (P : Normalized m L) : Fin 3 → Panel m L :=
  ![⟨P,_,P.chosenWall,id,P.coord,continuous_id,Function.injective_id,
    by intros; rfl, by intros; rfl⟩, P.outerPanel false, P.outerPanel true]

def reflectedPanels (P : Normalized m L) (u : Bool × Bool) : Panel m L :=
  ⟨P.outsideWall u.1, _, (P.outsideWall u.1).chosenWall, copyFrame L u.1 u.2,
    fun i => P.copyCoord (P.outerSite u.2 i), copyFrame_cont .., copyFrame_inj ..,
    copyFrame_affine L u.1 u.2, P.copyFrame_site u.1 u.2⟩


theorem Wall.sites_unique (A : P.Wall n) (B : P.Wall k) (i : Fin k) :
    ∃ j : Fin n, A.site j.castSucc=B.site i.castSucc ∧ A.site j.succ=B.site i.succ := by
  obtain ⟨a,ha⟩ := A.all _ (B.low i.castSucc)
  obtain ⟨b,hb⟩ := A.all _ (B.low i.succ)
  have h : a < b := by
    apply A.mono.lt_iff_lt.mp
    simp only [Function.comp_apply,ha,hb]
    exact B.mono Fin.castSucc_lt_succ
  let j : Fin n := ⟨a.val,by omega⟩
  have hj : j.castSucc = a := rfl
  have hk : j.succ = b := by
    by_contra he
    have hlt : j.succ < b := by simp only [Fin.ext_iff,Fin.val_succ,Fin.lt_def,Fin.val_castSucc] at he hj h ⊢; omega
    obtain ⟨c,hc⟩ := B.all _ (A.low j.succ)
    have hc1 : i.castSucc < c := by
      apply B.mono.lt_iff_lt.mp
      simp only [Function.comp_apply,hc,← ha,← hj]
      exact A.mono Fin.castSucc_lt_succ
    have hc2 : c < i.succ := by
      apply B.mono.lt_iff_lt.mp
      simp only [Function.comp_apply,hc,← hb]
      exact A.mono hlt
    simp only [Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at hc1 hc2; omega
  exact ⟨j,ha,hk ▸ hb⟩

#print axioms Wall.sites_unique



variable (P)

include P in
theorem long_side (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    r < L := by
  have h := Rhombus.strip_lower P hk hm hL
  rw [P.chosenWall.site_card] at h
  have hn : 2 ≤ P.wallN := by omega
  let : NeZero P.wallN := ⟨by omega⟩
  have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (f := fun _ => r/2) (g := P.chosenWall.gap) (fun i _ => P.chosenWall.gap_gt i)
  rw [P.chosenWall.gap_sum,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hn' : (2:ℝ) ≤ P.wallN := by exact_mod_cast hn
  nlinarith only [hh,mul_le_mul_of_nonneg_right hn' Rhombus.positive.le]

#print axioms long_side

theorem triangle_center (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    ∀ i, Center L ((P.trianglePanels i).frame (L/2,r*L/6)) := by
  have he : r*r*L = 3*L := by rw [← sq,Rhombus.radical]
  have hh : Center L (L/2,r*L/6) := by
    constructor
    · dsimp
      nlinarith only [mul_lt_mul_of_pos_left (P.long_side hk hm hL) Rhombus.positive,
        Rhombus.radical]
    · dsimp; linarith only [he]
    · dsimp; linarith only [he]
  intro i
  have h : (P.trianglePanels i).frame (L/2,r*L/6) = (L/2,r*L/6) := by
    fin_cases i
    · rfl
    · change copyFrame L false false _ = _
      ext <;> simp [copyFrame,bisect,reflectAxes] <;> linarith only [he]
    · change copyFrame L true false _ = _
      ext <;> simp [copyFrame,bisect,reflectAxes] <;> linarith only [he]
  rwa [h]

#print axioms triangle_center

theorem reflected_center (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hL : L < (k : ℝ)-1) :
    ∀ i, Center L ((P.reflectedPanels i).frame (L/2,0)) := by
  rintro ⟨u,v⟩
  have h : copyFrame L u v (L/2,0) = (L/4,r*L/4) := by
    cases u <;> cases v <;> ext <;> simp [copyFrame,bisect,reflectAxes] <;> ring
  change Center L (copyFrame L u v _)
  rw [h]
  have he : r*r*L = 3*L := by rw [← sq,Rhombus.radical]
  constructor
  · dsimp
    nlinarith only [mul_lt_mul_of_pos_left (P.long_side hk hm hL) Rhombus.positive,
      Rhombus.radical]
  · dsimp; linarith only [he,P.width_ge]
  · dsimp; linarith only [he]

#print axioms reflected_center


theorem triangle_inside {z : Point} (h : z ∈ envelope P.trianglePanels) : z ∈ region L := by
  have h1 : 0 ≤ (r*z.1-z.2)/2 := envelope_base _ h 1
  have h2 : 0 ≤ (r*(L-z.1)-z.2)/2 := envelope_base _ h 2
  exact ⟨envelope_base _ h 0,by linarith,by linarith⟩

#print axioms triangle_inside

theorem reflected_inside {z : Point} (h : z ∈ envelope P.reflectedPanels) :
    InRhombus L z.1 z.2 := by
  have h1 : 0 ≤ (r*z.1-z.2)/2 := envelope_base _ h (false,false)
  have h2 : 0 ≤ (r*(L-z.1)-z.2)/2 := envelope_base _ h (true,false)
  have h3 : 0 ≤ (r*z.1- -z.2)/2 := envelope_base _ h (false,true)
  have h4 : 0 ≤ (r*(L-z.1)- -z.2)/2 := envelope_base _ h (true,true)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

#print axioms reflected_inside

theorem triangle_sites : Set.range P.coord ⊆ envelope P.trianglePanels := by
  rintro _ ⟨j,rfl⟩ i
  fin_cases i
  · exact P.chosenWall.at_site j
  · exact P.tilt.chosenWall.at_site j
  · exact P.reverse.tilt.chosenWall.at_site j

#print axioms triangle_sites

theorem reflected_sites : Set.range P.copyCoord ⊆ envelope P.reflectedPanels := by
  rintro _ ⟨j,rfl⟩ ⟨u,v⟩
  change (P.outsideWall u).chosenWall.graph (copyFrame L u v (P.copyCoord j)).1 ≤
    (copyFrame L u v (P.copyCoord j)).2
  rcases lt_or_ge (copyFrame L u v (P.copyCoord j)).2 (1/2) with h|h
  · obtain ⟨i,hi,rfl⟩ := P.copyFrame_low u v j h
    rw [P.copyFrame_site u v i hi]
    exact (P.outsideWall u).chosenWall.at_site i
  · exact ((P.outsideWall u).chosenWall.graph_bounds _).2.le.trans h

#print axioms reflected_sites


theorem base_hull : (0,0) ∈ convexHull ℝ (Set.range P.coord) ∧
    (L,0) ∈ convexHull ℝ (Set.range P.coord) := by
  obtain ⟨a,hx,hy⟩ := P.left
  obtain ⟨b,hu,hv⟩ := P.right
  exact ⟨subset_convexHull ℝ _ ⟨a,by simp [coord,hx,hy]⟩,
    subset_convexHull ℝ _ ⟨b,by simp [coord,hu,hv]⟩⟩

#print axioms base_hull

theorem triangle_hull : region L ⊆ convexHull ℝ (Set.range P.coord) := by
  obtain ⟨c,hx,hy⟩ := P.top
  have ht : (L/2,r*L/2) ∈ convexHull ℝ (Set.range P.coord) :=
    subset_convexHull ℝ _ ⟨c,by simp [coord,hx,hy]⟩
  rintro z ⟨h1,h2,h3⟩
  apply inside_triangle (convex_convexHull ℝ _) P.base_hull.1 P.base_hull.2 ht
  · simp only [turn]
    linarith only [mul_pos Rhombus.positive (pow_pos P.pos 2)]
  · simp only [turn]
    linarith only [mul_le_mul_of_nonneg_left h3 P.pos.le]
  · simp only [turn]
    linarith only [mul_le_mul_of_nonneg_left h2 P.pos.le]
  · simp only [turn]
    linarith only [mul_nonneg P.pos.le h1]

#print axioms triangle_hull

theorem reflected_hull : envelope P.reflectedPanels ⊆ convexHull ℝ (Set.range P.copyCoord) := by
  have hsub : convexHull ℝ (Set.range P.coord) ⊆ convexHull ℝ (Set.range P.copyCoord) := by
    apply convexHull_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨Sum.inl j,rfl⟩
  obtain ⟨c,hx,hy⟩ := P.top
  have hc : c ∈ (P.stripᶜ : Finset (Fin m)) := Finset.mem_compl.mpr
    (fun h => (P.top_high c hy).not_ge ((P.mem_strip c).mp h).le)
  have ht : (L/2,-(r*L/2)) ∈ convexHull ℝ (Set.range P.copyCoord) := by
    refine subset_convexHull ℝ _ ⟨Sum.inr ⟨c,hc⟩,?_⟩
    change (P.x c,-P.y c) = _
    rw [hx,hy]
  intro z hz
  obtain ⟨h1,h2⟩ := P.reflected_inside hz
  rcases le_total 0 z.2 with h|h
  · exact hsub (P.triangle_hull ⟨h,(le_abs_self _).trans h1,(le_abs_self _).trans h2⟩)
  rw [abs_of_nonpos h] at h1 h2
  apply inside_triangle (convex_convexHull ℝ _) (hsub P.base_hull.1) ht (hsub P.base_hull.2)
  · simp only [turn]
    linarith only [mul_pos Rhombus.positive (pow_pos P.pos 2)]
  · simp only [turn]
    linarith only [mul_le_mul_of_nonneg_left h2 P.pos.le]
  · simp only [turn]
    linarith only [mul_le_mul_of_nonneg_left h P.pos.le]
  · simp only [turn]
    linarith only [mul_le_mul_of_nonneg_left h1 P.pos.le]

#print axioms reflected_hull


theorem axis_bounds {z : Point} (h : InRhombus L z.1 z.2) : z.1 ∈ Set.Icc 0 L := by
  have h1 := (abs_nonneg _).trans h.1
  have h2 := (abs_nonneg _).trans h.2
  constructor
  · exact nonneg_of_mul_nonneg_right h1 Rhombus.positive
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 Rhombus.positive)

#print axioms axis_bounds

theorem copy_axis {z : Point} (h : InRhombus L z.1 z.2) (u v : Bool)
    (h0 : (copyFrame L u v z).2 = 0) : (copyFrame L u v z).1 ∈ Set.Icc 0 L := by
  let t := reflectAxes L u v z
  have ht : InRhombus L t.1 t.2 := by
    cases u <;> cases v <;> simp [InRhombus,t,reflectAxes] <;>
      first | exact h | exact And.intro h.2 h.1
  change (r*t.1-t.2)/2 = 0 at h0
  have he : t.2 = r*t.1 := by linarith
  have hle : 2*t.1 ≤ L := by
    apply le_of_mul_le_mul_left _ Rhombus.positive
    linarith only [he,(le_abs_self _).trans ht.2]
  change (t.1+r*t.2)/2 ∈ Set.Icc 0 L
  have eq : (t.1+r*t.2)/2 = 2*t.1 := by
    rw [he]
    linear_combination t.1/2 * Rhombus.radical
  rw [eq]
  exact ⟨by linarith only [(axis_bounds (z:=t) ht).1],hle⟩

#print axioms copy_axis

theorem triangle_axis (z : Point) (h : z ∈ envelope P.trianglePanels) :
    ∀ i, ((P.trianglePanels i).frame z).2 = 0 →
      ((P.trianglePanels i).frame z).1 ∈ Set.Icc 0 L := by
  obtain ⟨h0,h1,h2⟩ := P.triangle_inside h
  have hr : InRhombus L z.1 z.2 := by
    unfold InRhombus
    rw [abs_of_nonneg h0]
    exact ⟨h1,h2⟩
  intro i
  fin_cases i
  · exact fun _ => axis_bounds (z:=z) hr
  · exact copy_axis (z:=z) hr false false
  · exact copy_axis (z:=z) hr true false

#print axioms triangle_axis

theorem reflected_axis (z : Point) (h : z ∈ envelope P.reflectedPanels) :
    ∀ i, ((P.reflectedPanels i).frame z).2 = 0 →
      ((P.reflectedPanels i).frame z).1 ∈ Set.Icc 0 L :=
  fun i => copy_axis (z:=z) (P.reflected_inside h) i.1 i.2

#print axioms reflected_axis


theorem triangle_links (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hf : P.Full k) :
    ∀ i j, BoundaryLink (Set.range P.coord) (Listed P)
      ((P.trianglePanels i).A j) ((P.trianglePanels i).B j) := by
  have h (Q : Normalized m L) (f : WallFrame P Q) (i : Fin Q.wallN) :
      BoundaryLink (Set.range P.coord) (Listed P)
        (P.coord (Q.chosenWall.site i.castSucc)) (P.coord (Q.chosenWall.site i.succ)) :=
    ⟨fun _ T => (forced_triangle hk hm hL hf f Q.chosenWall T i).2,
      fun _ e => ⟨Q,f,_,Q.chosenWall,Q.chosenWall.loss_lt hk hm hL,
        Q.chosenWall.width (hf.frame f) hL,i,e⟩⟩
  intro i
  fin_cases i
  · exact h P (.inl rfl)
  · exact h P.tilt (.inr (.inl rfl))
  · exact h P.reverse.tilt (.inr (.inr rfl))

#print axioms triangle_links

theorem reflected_links (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hc : P.strip.card + 1 = k) :
    ∀ i j, BoundaryLink (Set.range P.copyCoord) (RhombusListed P)
      ((P.reflectedPanels i).A j) ((P.reflectedPanels i).B j) := by
  rintro ⟨u,v⟩ j
  let W := (P.outsideWall u).chosenWall
  exact ⟨fun _ T => (P.forced_rhombus hk hm hL hc u v W T j).2,
    fun _ e => ⟨u,v,_,W,W.loss_lt hk hm hL,
      W.width (P.outside_count hk hm hL hc u) hL,j,e.imp_right And.symm⟩⟩

#print axioms reflected_links

theorem triangle_region (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hf : P.Full k) :
    ∃ U : Set Point, IsOpen U ∧ U ⊆ convexHull ℝ (Set.range P.coord) ∧
      Set.range P.coord ⊆ closure U ∧ ∀ z ∈ frontier U,
      ∃ A B : Point, A ≠ B ∧ z ∈ convexHull ℝ ({A,B} : Set Point) ∧
        BoundaryLink (Set.range P.coord) (Listed P) A B :=
  ⟨_,region_data P.trianglePanels _ _ (P.triangle_center hk hm hL)
    (fun _ h => P.triangle_hull (P.triangle_inside h)) P.triangle_sites P.triangle_axis
    (P.triangle_links hk hm hL hf)⟩

#print axioms triangle_region

theorem reflected_region (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hL : L < (k : ℝ)-1) (hc : P.strip.card + 1 = k) :
    ∃ U : Set Point, IsOpen U ∧ U ⊆ convexHull ℝ (Set.range P.copyCoord) ∧
      Set.range P.copyCoord ⊆ closure U ∧ ∀ z ∈ frontier U,
      ∃ A B : Point, A ≠ B ∧ z ∈ convexHull ℝ ({A,B} : Set Point) ∧
        BoundaryLink (Set.range P.copyCoord) (RhombusListed P) A B :=
  ⟨_,region_data P.reflectedPanels _ _ (P.reflected_center hk hm hL)
    P.reflected_hull P.reflected_sites P.reflected_axis (P.reflected_links hk hm hL hc)⟩

#print axioms reflected_region

end Normalized
end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
