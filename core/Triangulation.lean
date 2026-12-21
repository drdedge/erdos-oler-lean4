import EmptyCover

/-! A consistent triangulation of all cocircular Delaunay cells.

Use the same small shear for every site. A lifted four-point determinant
is quadratic in the shear parameter. Its first nonzero coefficient breaks
each cocircular tie while all strict exclusions persist. Pull the resulting
incidences back to the original sites and recompute their circumcenters
there. The shear is only used to select among the original empty triangles. -/

namespace ErdosOlerCore.Delaunay.Triangulation

open Lift Filter Topology

noncomputable section

def shear (t : ℝ) (p : Point) : Point := (p.1 + t * p.2, p.2)

theorem unshear (t : ℝ) (p : Point) : shear (-t) (shear t p) = p := by
  ext <;> simp [shear]

#print axioms unshear

theorem shear_injective (t : ℝ) : Function.Injective (shear t) :=
  Function.LeftInverse.injective (unshear t)

#print axioms shear_injective

theorem shear_turn (t : ℝ) (A B C : Point) :
    turn (shear t A) (shear t B) (shear t C) = turn A B C := by
  simp only [shear,turn]
  ring

#print axioms shear_turn

theorem shear_affine (t a b : ℝ) (p q : Point) :
    shear t (a • p + b • q) = a • shear t p + b • shear t q := by
  ext <;> simp [shear]; ring

#print axioms shear_affine

theorem shear_hull {U V : Set Point} {p : Point} (t : ℝ) (h : ∀ x ∈ U, shear t x ∈ V)
    (hp : p ∈ convexHull ℝ U) : shear t p ∈ convexHull ℝ V := by
  have hc : Convex ℝ {q | shear t q ∈ convexHull ℝ V} := by
    intro a ha b hb u v hu hv he
    change shear t (u • a + v • b) ∈ convexHull ℝ V
    rw [shear_affine]
    exact convex_convexHull ℝ V ha hb hu hv he
  have hsub : U ⊆ {q | shear t q ∈ convexHull ℝ V} := fun x hx => subset_convexHull ℝ V (h x hx)
  exact convexHull_min hsub hc hp

#print axioms shear_hull

theorem turn_cycle (A B C : Point) : turn B C A = turn A B C := by
  unfold turn
  ring

#print axioms turn_cycle

theorem turn_first (A B : Point) : turn A B A = 0 := by unfold turn; ring

#print axioms turn_first

theorem turn_second (A B : Point) : turn A B B = 0 := by unfold turn; ring

#print axioms turn_second

/-- Signed residual of the affine interpolant at the fourth point,
scaled by the orientation of the first three. -/
def res (w : Point → ℝ) (A B C D : Point) : ℝ :=
  turn A B C * w D - turn B C D * w A - turn C A D * w B - turn A B D * w C

def interpolate (w : Point → ℝ) (A B C : Point) : Lift :=
  let d := turn A B C
  let l : Lift := ⟨0,0,0⟩
  ((l.shift (turnLift B C) (w A / d)).shift (turnLift C A) (w B / d)).shift
    (turnLift A B) (w C / d)

theorem interpolation (w : Point → ℝ) {A B C : Point} (ht : turn A B C ≠ 0) (D : Point) :
    res w A B C D = turn A B C * (w D - (interpolate w A B C).val D) := by
  simp only [res,interpolate,shift_val,turnLift_val]
  have hz : (⟨0,0,0⟩ : Lift).val D = 0 := by simp [Lift.val]
  rw [hz]
  field_simp
  ring

#print axioms interpolation

theorem interpolate_sites (w : Point → ℝ) {A B C : Point} (ht : turn A B C ≠ 0) :
    (interpolate w A B C).val A = w A ∧ (interpolate w A B C).val B = w B ∧
      (interpolate w A B C).val C = w C := by
  have ha := interpolation w ht A
  have hb := interpolation w ht B
  have hc := interpolation w ht C
  unfold res at ha hb hc
  rw [turn_cycle A B C, turn_second C A, turn_first A B] at ha
  rw [turn_first B C, turn_cycle B C A, turn_cycle A B C, turn_second A B] at hb
  rw [turn_second B C, turn_first C A] at hc
  exact ⟨mul_left_cancel₀ ht (by linarith only [ha]), mul_left_cancel₀ ht (by linarith only [hb]),
    mul_left_cancel₀ ht (by linarith only [hc])⟩

#print axioms interpolate_sites

theorem res_affine (l : Lift) (A B C D : Point) :
    res l.val A B C D = 0 := by unfold res turn Lift.val; ring

#print axioms res_affine

theorem res_at_contacts {l : Lift} {w : Point → ℝ} {A B C : Point}
    (ha : l.val A = w A) (hb : l.val B = w B) (hc : l.val C = w C) (D : Point) :
    res w A B C D = turn A B C * (w D - l.val D) := by
  have hr := res_affine l A B C D
  unfold res at *
  rw [ha,hb,hc] at hr
  linarith only [hr]

#print axioms res_at_contacts

def mixed (p : Point) := 2 * p.1 * p.2

def vertical (p : Point) := p.2 ^ 2

theorem shear_res (t : ℝ) (A B C D : Point) :
    res height (shear t A) (shear t B) (shear t C) (shear t D) =
      res height A B C D + t * res mixed A B C D + t^2 * res vertical A B C D := by
  simp only [res,shear_turn]
  simp only [height,shear,mixed,vertical]
  ring

#print axioms shear_res


variable {A B C D : Point}

/-- If all three quadratic residuals vanish, every product of two
affine functions has zero residual. -/
theorem product_res (h0 : res height A B C D = 0) (h1 : res mixed A B C D = 0)
    (h2 : res vertical A B C D = 0) (l k : Lift) :
    res (fun x => l.val x * k.val x) A B C D = 0 := by
  let m : Lift := ⟨l.a*k.c + k.a*l.c, l.b*k.c + k.b*l.c, l.c*k.c⟩
  have h := res_affine m A B C D
  simp only [res,height,mixed,vertical,Lift.val,m] at h h0 h1 h2 ⊢
  linear_combination (l.a*k.a) * h0 + ((l.a*k.b+l.b*k.a)/2) * h1 +
    (l.b*k.b-l.a*k.a) * h2 + h

#print axioms product_res

/-- A fourth point distinct from the vertices cannot stay cocircular
throughout the shear. Use the product of the equations of two sides. -/
theorem nontrivial_res (ht : 0 < turn A B C) (hd : D ∉ ({A,B,C} : Set Point))
    (h0 : res height A B C D = 0) (h1 : res mixed A B C D = 0) :
    res vertical A B C D ≠ 0 := by
  intro h2
  have hp := product_res h0 h1 h2 (turnLift A B) (turnLift A C)
  simp only [res,turnLift_val,turn_first,turn_second,mul_zero,zero_mul,sub_zero] at hp
  let l := interpolate height A B C
  let S : Finset Point := {A,B,C,D}
  obtain ⟨ha,hb,hc⟩ := interpolate_sites height ht.ne'
  have he : l.val D = height D := by
    rw [interpolation height ht.ne'] at h0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht.ne')).symm
  have hA : A ∈ tight S l := mem_tight.mpr ⟨by simp [S],ha⟩
  have hB : B ∈ tight S l := mem_tight.mpr ⟨by simp [S],hb⟩
  have hC : C ∈ tight S l := mem_tight.mpr ⟨by simp [S],hc⟩
  have hD : D ∈ tight S l := mem_tight.mpr ⟨by simp [S],he⟩
  have hab : A ≠ B := by rintro rfl; simp [turn] at ht
  have hac : A ≠ C := by rintro rfl; rw [turn_first] at ht; exact lt_irrefl _ ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hd
  have h₁ := noncollinear hA hB hD hab (Ne.symm hd.1) (Ne.symm hd.2.1)
  have h₂ := noncollinear hA hC hD hac (Ne.symm hd.1) (Ne.symm hd.2.2)
  exact (mul_ne_zero ht.ne' (mul_ne_zero h₁ h₂)) hp

#print axioms nontrivial_res

/-- Strict inequalities persist, and a nonzero quadratic is nonzero
for all sufficiently small positive parameters. -/
theorem quadratic_sign (a b c : ℝ) (h : a = 0 → b = 0 → c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ a + t*b + t^2*c → 0 ≤ a ∧ 0 < a + t*b + t^2*c := by
  have hc : ContinuousAt (fun t : ℝ => a + t*b + t^2*c) 0 := by fun_prop
  rcases lt_trichotomy a 0 with hn|hz|hp
  · have he := hc.eventually_lt (continuousAt_const (y := (0 : ℝ))) (by simpa using hn)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht hu
    exact (ht.not_ge hu).elim
  · have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), b + t*c ≠ 0 := by
      by_cases hb : b = 0
      · filter_upwards [eventually_mem_nhdsWithin] with t ht
        rw [hb,zero_add]
        exact mul_ne_zero (show 0 < t from ht).ne' (h hz hb)
      · have hl : ContinuousAt (fun t : ℝ => b + t*c) 0 := by fun_prop
        exact (hl.eventually_ne (by simpa using hb : b + 0*c ≠ 0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin,he] with t ht hn hu
    refine ⟨hz.ge,hu.lt_of_ne ?_⟩
    rw [hz,show 0 + t*b + t^2*c = t*(b+t*c) by ring]
    exact (mul_ne_zero (show 0 < t from ht).ne' hn).symm
  · have he := (continuousAt_const (y := (0 : ℝ))).eventually_lt hc (by simpa using hp)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht _
    exact ⟨hp.le,ht⟩

#print axioms quadratic_sign

def Stable (S : Finset Point) (t : ℝ) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S, 0 < turn A B C → D ∉ ({A,B,C} : Set Point) →
    0 ≤ res height (shear t A) (shear t B) (shear t C) (shear t D) →
    0 ≤ res height A B C D ∧
    0 < res height (shear t A) (shear t B) (shear t C) (shear t D)

theorem stable_exists (S : Finset Point) : ∃ t, Stable S t := by
  suffices h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Stable S t from h.exists
  unfold Stable
  simp only [Finset.eventually_all]
  intro A ha B hb C hc D hd
  by_cases ht : 0 < turn A B C
  · by_cases he : D ∈ ({A,B,C} : Set Point)
    · exact Eventually.of_forall (fun _ _ hn => (hn he).elim)
    · filter_upwards [quadratic_sign _ _ _ (nontrivial_res ht he)] with t h _ _
      rw [shear_res]
      exact h
  · exact Eventually.of_forall (fun _ h => (ht h).elim)

#print axioms stable_exists


variable {S : Finset Point} {t : ℝ} {f g : Face}

def moved (S : Finset Point) (t : ℝ) := S.image (shear t)

theorem in_moved (t : ℝ) (ha : A ∈ S) : shear t A ∈ moved S t :=
  Finset.mem_image.mpr ⟨A,ha,rfl⟩

#print axioms in_moved

theorem moved_spans (t : ℝ) (h : spans S) : spans (moved S t) := by
  obtain ⟨a,ha,b,hb,c,hc,he⟩ := h
  exact ⟨_,in_moved t ha,_,in_moved t hb,_,in_moved t hc,by rw [shear_turn]; exact he⟩

#print axioms moved_spans

/-- The directed faces retained by the common perturbation. -/
def selected (S : Finset Point) (t : ℝ) : Finset Face := by
  classical
  exact (faces S).filter (fun f => ∃ g ∈ faces (moved S t),
    g.a = shear t f.a ∧ g.b = shear t f.b ∧ g.c = shear t f.c)

theorem mem_selected :
    f ∈ selected S t ↔ f ∈ faces S ∧ ∃ g ∈ faces (moved S t),
      g.a = shear t f.a ∧ g.b = shear t f.b ∧ g.c = shear t f.c := by
  classical
  exact Finset.mem_filter

#print axioms mem_selected

theorem subset_faces (S : Finset Point) (t : ℝ) : selected S t ⊆ faces S :=
  fun _ h => (mem_selected.mp h).1

#print axioms subset_faces

theorem rotate (hf : f ∈ selected S t) : f.rot ∈ selected S t := by
  obtain ⟨hf,g,hg,ha,hb,hc⟩ := mem_selected.mp hf
  exact mem_selected.mpr ⟨Lift.rotate hf,g.rot,Lift.rotate hg,hb,hc,ha⟩

#print axioms rotate

/-- The shifted support has nonnegative residual everywhere. -/
theorem moved_res (hg : g ∈ faces (moved S t))
    (ha : g.a = shear t A) (hb : g.b = shear t B) (hc : g.c = shear t C)
    (hd : D ∈ S) :
    0 ≤ res height (shear t A) (shear t B) (shear t C) (shear t D) := by
  obtain ⟨ht,l,hl,_,h1,h2,h3⟩ := mem_faces.mp hg
  rw [← ha,← hb,← hc,res_at_contacts (mem_tight.mp h1).2 (mem_tight.mp h2).2
    (mem_tight.mp h3).2]
  exact mul_nonneg ht.le (sub_nonneg.mpr (hl.1 _ (in_moved t hd)))

#print axioms moved_res

/-- The original height interpolant through a perturbed triangle is
feasible, so the selected face still has an empty original circumdisk. -/
theorem pullback (hs : Stable S t) (hg : g ∈ faces (moved S t)) :
    ∃ f ∈ selected S t, g.a = shear t f.a ∧ g.b = shear t f.b ∧ g.c = shear t f.c := by
  obtain ⟨ht,_,_,_,h1,h2,h3⟩ := mem_faces.mp hg
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp (mem_tight.mp h1).1
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp (mem_tight.mp h2).1
  obtain ⟨c,hc,ec⟩ := Finset.mem_image.mp (mem_tight.mp h3).1
  rw [← ea,← eb,← ec,shear_turn] at ht
  let l := interpolate height a b c
  obtain ⟨hA,hB,hC⟩ := interpolate_sites height ht.ne'
  have hl : feasible S l := by
    intro d hd
    by_cases h : d ∈ ({a,b,c} : Set Point)
    · rcases (show d = a ∨ d = b ∨ d = c from h) with rfl|rfl|rfl
      · exact hA.le
      · exact hB.le
      · exact hC.le
    have hr := (hs a ha b hb c hc d hd ht h
      (moved_res hg ea.symm eb.symm ec.symm hd)).1
    rw [interpolation height ht.ne'] at hr
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hr ht)
  have hf := face_of_contacts hl (mem_tight.mpr ⟨ha,hA⟩) (mem_tight.mpr ⟨hb,hB⟩)
    (mem_tight.mpr ⟨hc,hC⟩) ht
  exact ⟨_,mem_selected.mpr ⟨hf,g,hg,ea.symm,eb.symm,ec.symm⟩,ea.symm,eb.symm,ec.symm⟩

#print axioms pullback

theorem cover (hs : Stable S t) (hspan : spans S) :
    EmptyCover (S : Set Point) (selected S t) := by
  have T := empty_cover hspan
  refine ⟨?_,fun _ hf => T.sites _ (subset_faces _ _ hf),
    fun _ hf => T.circle _ (subset_faces _ _ hf),fun _ hf => T.empty _ (subset_faces _ _ hf)⟩
  intro p hp
  have hp' := shear_hull (V := (moved S t : Set Point)) t (fun _ hx => in_moved t hx) hp
  obtain ⟨g,hg,hp'⟩ := (empty_cover (moved_spans t hspan)).cover _ hp'
  obtain ⟨f,hf,ha,hb,hc⟩ := pullback hs hg
  refine ⟨f,hf,?_⟩
  have hm : ∀ x ∈ g.vertices, shear (-t) x ∈ f.vertices := by
    intro x hx
    rcases (show x = g.a ∨ x = g.b ∨ x = g.c from hx) with rfl|rfl|rfl <;>
      simp [Face.vertices,ha,hb,hc,unshear]
  simpa only [unshear] using shear_hull (-t) hm hp'

#print axioms cover

/-- Every non-hull edge has a reverse incidence also in the selection. -/
theorem neighbor (hs : Stable S t) (hf : f ∈ selected S t)
    (hex : ∃ q ∈ S, turn f.a f.b q < 0) :
    ∃ g ∈ selected S t, g.a = f.b ∧ g.b = f.a := by
  obtain ⟨_,u,hu,ha,hb,_⟩ := mem_selected.mp hf
  obtain ⟨q,hq,hneg⟩ := hex
  have hd : turn u.a u.b (shear t q) < 0 := by rw [ha,hb,shear_turn]; exact hneg
  obtain ⟨v,hv,h1,h2⟩ := Lift.neighbor hu ⟨_,in_moved t hq,hd⟩
  obtain ⟨g,hg,ea,eb,_⟩ := pullback hs hv
  exact ⟨g,hg,shear_injective t (ea.symm.trans (h1.trans hb)),
    shear_injective t (eb.symm.trans (h2.trans ha))⟩

#print axioms neighbor


def cost (t : ℝ) (p : Point) := height (shear t p)

def supports (S : Finset Point) (t : ℝ) (f : Face) (l : Lift) : Prop :=
  ∀ p ∈ S, l.val p ≤ cost t p ∧ (l.val p = cost t p ↔ p ∈ f.vertices)

theorem vertices_in (hf : f ∈ selected S t) : f.vertices ⊆ (S : Set Point) := by
  obtain ⟨_,_,_,_,ha,hb,hc⟩ := mem_faces.mp (subset_faces _ _ hf)
  intro p hp
  rcases (show p = f.a ∨ p = f.b ∨ p = f.c from hp) with rfl|rfl|rfl
  · exact (mem_tight.mp ha).1
  · exact (mem_tight.mp hb).1
  · exact (mem_tight.mp hc).1

#print axioms vertices_in

/-- In the common auxiliary lifting, each selected face is exposed
strictly: only its own vertices lie on its supporting plane. -/
theorem strict_support (hs : Stable S t) (hf : f ∈ selected S t) :
    ∃ l, supports S t f l := by
  obtain ⟨h,g,hg,ha,hb,hc⟩ := mem_selected.mp hf
  have ht := oriented h
  let l := interpolate (cost t) f.a f.b f.c
  obtain ⟨hA,hB,hC⟩ := interpolate_sites (cost t) ht.ne'
  refine ⟨l, fun p hp => ?_⟩
  by_cases hv : p ∈ f.vertices
  · have he : l.val p = cost t p := by
      rcases (show p = f.a ∨ p = f.b ∨ p = f.c from hv) with rfl|rfl|rfl
      · exact hA
      · exact hB
      · exact hC
    exact ⟨he.le,iff_of_true he hv⟩
  have hv' := vertices_in hf
  have hres := (hs f.a (hv' (by simp [Face.vertices])) f.b (hv' (by simp [Face.vertices]))
    f.c (hv' (by simp [Face.vertices])) p hp ht hv (moved_res hg ha hb hc hp)).2
  have he : 0 < res (cost t) f.a f.b f.c p := by
    simpa only [cost,res,shear_turn] using hres
  rw [interpolation _ ht.ne'] at he
  have hlt : l.val p < cost t p := sub_pos.mp (pos_of_mul_pos_right he ht.le)
  exact ⟨hlt.le,iff_of_false hlt.ne hv⟩

#print axioms strict_support

theorem lift_affine (l : Lift) {a b : ℝ} (hab : a + b = 1) (x y : Point) :
    l.val (a • x + b • y) = a * l.val x + b * l.val y := by
  simp only [Lift.val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith only [congrArg (fun t => t * l.c) hab]

#print axioms lift_affine

/-- A supporting half-plane with only the indicated convex subset of
its boundary retained. -/
theorem exposed_convex (l k : Lift) {U : Set Point} (hu : Convex ℝ U) :
    Convex ℝ {p | k.val p ≤ l.val p ∧ (k.val p = l.val p → p ∈ U)} := by
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ a b ha hb hab
  change k.val _ ≤ l.val _ ∧ (k.val _ = l.val _ → _)
  rw [lift_affine k hab,lift_affine l hab]
  have hm := mul_le_mul_of_nonneg_left hx ha
  have hn := mul_le_mul_of_nonneg_left hy hb
  refine ⟨add_le_add hm hn,?_⟩
  intro h
  rcases ha.eq_or_lt with h0|ha'
  · rw [← h0,zero_add] at hab
    simp only [← h0,zero_mul,zero_add,hab,one_mul] at h
    simpa [← h0,hab] using ey h
  rcases hb.eq_or_lt with h0|hb'
  · rw [← h0,add_zero] at hab
    simp only [← h0,zero_mul,add_zero,hab,one_mul] at h
    simpa [← h0,hab] using ex h
  exact hu (ex (mul_left_cancel₀ ha'.ne' (by linarith only [hm,hn,h])))
    (ey (mul_left_cancel₀ hb'.ne' (by linarith only [hm,hn,h]))) ha hb hab

#print axioms exposed_convex

theorem at_face {l k : Lift} (hf : f ∈ selected S t) (hl : supports S t f l)
    (hk : supports S t g k) {p : Point} (hp : p ∈ convexHull ℝ f.vertices) :
    k.val p ≤ l.val p ∧ (k.val p = l.val p → p ∈ convexHull ℝ (f.vertices ∩ g.vertices)) := by
  have he := exposed_convex l k (convex_convexHull ℝ (f.vertices ∩ g.vertices))
  refine convexHull_min ?_ he hp
  intro x hx
  have hs := vertices_in hf hx
  have hv := (hl x hs).2.mpr hx
  exact ⟨(hk x hs).1.trans_eq hv.symm,fun h =>
    subset_convexHull ℝ _ ⟨hx,(hk x hs).2.mp (h.trans hv)⟩⟩

#print axioms at_face

/-- Exact intersection property for closed triangles, including points
on edges and at vertices. -/
theorem meet (hs : Stable S t) (hf : f ∈ selected S t) (hg : g ∈ selected S t) :
    convexHull ℝ f.vertices ∩ convexHull ℝ g.vertices =
      convexHull ℝ (f.vertices ∩ g.vertices) := by
  obtain ⟨l,hl⟩ := strict_support hs hf
  obtain ⟨k,hk⟩ := strict_support hs hg
  apply Set.Subset.antisymm
  · rintro p ⟨hp,hq⟩
    obtain ⟨h₁,h₂⟩ := at_face hf hl hk hp
    exact h₂ (le_antisymm h₁ (at_face hg hk hl hq).1)
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right)

#print axioms meet


theorem left_unique (hs : Stable S t) (hf : f ∈ selected S t) (hg : g ∈ selected S t)
    (ha : g.a = f.a) (hb : g.b = f.b) : g = f := by
  obtain ⟨l,hl⟩ := strict_support hs hf
  obtain ⟨k,hk⟩ := strict_support hs hg
  have ht := oriented (subset_faces _ _ hf)
  have hu := oriented (subset_faces _ _ hg)
  rw [ha,hb] at hu
  have hm (p : Point) (hp : p ∈ f.vertices) (hq : p ∈ g.vertices) : l.val p = k.val p :=
    ((hl p (vertices_in hf hp)).2.mpr hp).trans ((hk p (vertices_in hg hq)).2.mpr hq).symm
  have hA := hm f.a (by simp [Face.vertices]) (by simp [Face.vertices,ha])
  have hB := hm f.b (by simp [Face.vertices]) (by simp [Face.vertices,hb])
  have hC : k.val f.c ≤ l.val f.c := by
    have h : f.c ∈ f.vertices := by simp [Face.vertices]
    have hv := vertices_in hf h
    exact (hk _ hv).1.trans_eq ((hl _ hv).2.mpr h).symm
  have hc : g.c = f.c := by
    have hD : l.val g.c < k.val g.c ∨ g.c = f.c := by
      have h : g.c ∈ g.vertices := by simp [Face.vertices]
      have hv := vertices_in hg h
      rw [(hk _ hv).2.mpr h]
      rcases (hl _ hv).1.eq_or_lt with he|hlt
      · right
        have hm' : g.c = f.a ∨ g.c = f.b ∨ g.c = f.c := (hl _ hv).2.mp he
        rcases hm' with heq|heq|heq
        · rw [heq,turn_first] at hu
          exact (lt_irrefl _ hu).elim
        · rw [heq,turn_second] at hu
          exact (lt_irrefl _ hu).elim
        · exact heq
      · exact .inl hlt
    rcases hD with hlt|he
    · have h1 := res_affine l f.a f.b f.c g.c
      have h2 := res_affine k f.a f.b f.c g.c
      unfold res at h1 h2
      rw [hA,hB] at h1
      linarith only [h1,h2,mul_lt_mul_of_pos_left hlt ht,mul_le_mul_of_nonneg_left hC hu.le]
    · exact he
  obtain ⟨_,m,_,eo,ea,eb,ec⟩ := mem_faces.mp (subset_faces _ _ hf)
  obtain ⟨_,n,_,fo,fa,fb,fc⟩ := mem_faces.mp (subset_faces _ _ hg)
  rw [ha] at fa
  rw [hb] at fb
  rw [hc] at fc
  have he : m = n := Lift.unique ht.ne'
    ((mem_tight.mp ea).2.trans (mem_tight.mp fa).2.symm)
    ((mem_tight.mp eb).2.trans (mem_tight.mp fb).2.symm)
    ((mem_tight.mp ec).2.trans (mem_tight.mp fc).2.symm)
  have ho := fo.trans ((congrArg Lift.center he.symm).trans eo.symm)
  cases f
  cases g
  congr

#print axioms left_unique

/-- Every site is a vertex of every closed face containing it. The
tangent to the paraboloid at that site is strictly below other lifts. -/
theorem site_on_face (hf : f ∈ selected S t) {p : Point} (hp : p ∈ S)
    (hin : p ∈ convexHull ℝ f.vertices) : p ∈ f.vertices := by
  by_contra h
  obtain ⟨_,l,hl,_,ha,hb,hc⟩ := mem_faces.mp (subset_faces _ _ hf)
  let k : Lift := ⟨2*p.1,2*p.2,-height p⟩
  have he (x : Point) : height x - k.val x = ds x p := by
    simp only [k,height,Lift.val,ds]
    ring
  have hsub : f.vertices ⊆ {x | k.val x < l.val x} := by
    intro x hx
    have hn : x ≠ p := by rintro rfl; contradiction
    have hh : x ∈ tight S l := by
      rcases (show x = f.a ∨ x = f.b ∨ x = f.c from hx) with rfl|rfl|rfl
      · exact ha
      · exact hb
      · exact hc
    change k.val x < l.val x
    linarith only [he x,ds_pos hn,(mem_tight.mp hh).2]
  have hconv : Convex ℝ {x | k.val x < l.val x} := by
    intro x hx y hy a b ha hb hab
    change k.val x < l.val x at hx
    change k.val y < l.val y at hy
    change k.val (a • x + b • y) < l.val (a • x + b • y)
    rw [lift_affine k hab,lift_affine l hab]
    rcases ha.eq_or_lt with heq|ha'
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha)
        (mul_lt_mul_of_pos_left hy hb')
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
        (mul_le_mul_of_nonneg_left hy.le hb)
  have hk : k.val p < l.val p := convexHull_min hsub hconv hin
  have hp' := he p
  simp only [ds,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hp'
  linarith only [hk,hp',hl.1 _ hp]

#print axioms site_on_face

/-- Finite incidence formulation with the three cyclic rotations of
each triangle, the closed face intersection property and opposite sides. -/
structure Mesh (S : Finset Point) (F : Finset Face) : Prop where
  cover : EmptyCover (S : Set Point) F
  original : F ⊆ faces S
  rot : ∀ f ∈ F, f.rot ∈ F
  unique : ∀ f ∈ F, ∀ g ∈ F, g.a = f.a → g.b = f.b → g = f
  intersection : ∀ f ∈ F, ∀ g ∈ F, convexHull ℝ f.vertices ∩ convexHull ℝ g.vertices =
      convexHull ℝ (f.vertices ∩ g.vertices)
  vertex : ∀ f ∈ F, ∀ p ∈ S, p ∈ convexHull ℝ f.vertices → p ∈ f.vertices
  opposite : ∀ f ∈ F, (∃ q ∈ S, turn f.a f.b q < 0) →
      ∃ g ∈ F, g.a = f.b ∧ g.b = f.a

theorem mesh_exists (hspan : spans S) : ∃ F, Mesh S F := by
  obtain ⟨t,hs⟩ := stable_exists S
  exact ⟨selected S t,cover hs hspan,subset_faces S t,fun _ => rotate,
    fun _ hf _ hg => left_unique hs hf hg,fun _ hf _ hg => meet hs hf hg,
    fun _ hf _ hp => site_on_face hf hp,fun _ hf => neighbor hs hf⟩

#print axioms mesh_exists

end
end ErdosOlerCore.Delaunay.Triangulation
