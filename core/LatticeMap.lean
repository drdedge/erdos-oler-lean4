import TriVel
import LimitContacts

/-! Lattice coordinates turn all limiting contacts into the three
monotone projections of triangular-lattice velocities. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
variable {m n h k : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

theorem LimitTest.unit_step (Z : LimitTest n X Y g) {u v : Fin m}
    {s t : ℝ} (hx : X v-X u = s) (hy : Y v-Y u = t) (hu : s^2+t^2 = 1) :
    s*Z.a u+t*Z.b u ≤ s*Z.a v+t*Z.b v := by
  have hd : (X v-X u)^2+(Y v-Y u)^2 = 1 := by rw [hx,hy,hu]
  have ne : v ≠ u := by
    intro he
    rw [he] at hd
    norm_num at hd
  have e := Z.pair v u ne hd
  rw [hx,hy] at e
  linarith only [e]
#print axioms LimitTest.unit_step

theorem LimitTest.toTriVel (Z : LimitTest n X Y g) (f : ℕ → ℕ → Fin m)
    (site : ∀ i j, i+j ≤ n → (i,j) ≠ (h,k) →
      X (f i j) = (i:ℝ)+j/2 ∧ Y (f i j) = Real.sqrt 3*j/2)
    (pin₀ : f 0 0 ∈ g.1 ∧ f 0 0 ∈ g.2.1)
    (pin₁ : f n 0 ∈ g.1 ∧ f n 0 ∈ g.2.2.1)
    (pin₂ : f 0 n ∈ g.2.1 ∧ f 0 n ∈ g.2.2.1) :
    ∃ V : TriVel n h k, V.c = Z.c ∧
      (∀ i j, V.P i j = Z.a (f i j)) ∧
      (∀ i j, V.Q i j = Z.a (f i j) + Real.sqrt 3*Z.b (f i j)) ∧
      (∀ i j, V.R i j = -Z.a (f i j) + Real.sqrt 3*Z.b (f i j)) := by
  let r := Real.sqrt 3
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have left (i) (e : Z.b i ≤ r*Z.a i) : r*Z.b i ≤ 3*Z.a i := by
    linarith only [mul_le_mul_of_nonneg_left e hr.le,
      congrArg (fun z : ℝ => z*Z.a i) hr2]
  have right (i) (e : Z.b i ≤ -r*(Z.a i + Z.c)) :
      r*Z.b i ≤ -3*(Z.a i+Z.c) := by
    linarith only [mul_le_mul_of_nonneg_left e hr.le,
      congrArg (fun z : ℝ => z*(Z.a i+Z.c)) hr2]
  refine ⟨⟨Z.c,fun i j => Z.a (f i j),fun i j => Z.a (f i j) + r*Z.b (f i j),
    fun i j => -Z.a (f i j) + r*Z.b (f i j),Z.nonneg,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · intros; ring
  · have b := (Z.baseEq _ pin₀.1).2
    have a : Z.a (f 0 0) = 0 := (mul_eq_zero.mp
      (((Z.leftEq _ pin₀.2).2).symm.trans b)).resolve_left hr.ne'
    exact ⟨a,by rw [a,b];ring⟩
  · have b := (Z.baseEq _ pin₁.1).2
    have a := (mul_eq_zero.mp (((Z.rightEq _ pin₁.2).2).symm.trans b)).resolve_left
      (neg_ne_zero.mpr hr.ne')
    exact ⟨by linarith only [a], by rw [b]; linarith only [a]⟩
  · have e : Z.b (f 0 n) = r*Z.a (f 0 n) := (Z.leftEq _ pin₂.1).2
    have d : Z.b (f 0 n) = -r*(Z.a (f 0 n)+Z.c) := (Z.rightEq _ pin₂.2).2
    have he := congrArg (fun z : ℝ => r*z) e
    have hd := congrArg (fun z : ℝ => r*z) d
    have x := congrArg (fun z : ℝ => z*Z.a (f 0 n)) hr2
    have y := congrArg (fun z : ℝ => z*Z.c) hr2
    constructor <;> linarith only [he,hd,x,y]
  · intro i hi hv
    have hb := Z.base _ (show Y (f i 0) = 0 by rw [(site i 0 hi hv).2];simp)
    linarith only [mul_nonneg hr.le hb]
  · intro j hj hv
    obtain ⟨hx,hy⟩ := site 0 j (by omega) hv
    have he := left _ (Z.left (f 0 j) (by rw [hx,hy];push_cast;ring))
    linarith only [he]
  · intro i j hij hv
    obtain ⟨hx,hy⟩ := site i j hij.le hv
    have he := right _ (Z.right (f i j) (by rw [hx,hy,← hij];push_cast;ring))
    linarith only [he]
  · intro i j hij hv hw
    obtain ⟨hx,hy⟩ := site i j hij.le hv
    obtain ⟨hx',hy'⟩ := site (i+1) j (by omega) hw
    simpa using Z.unit_step (u := f i j) (v := f (i+1) j) (s := 1) (t := 0)
      (by rw [hx,hx'];push_cast;ring) (by rw [hy,hy'];ring) (by norm_num)
  · intro i j hij hv hw
    obtain ⟨hx,hy⟩ := site i j hij.le hv
    obtain ⟨hx',hy'⟩ := site i (j+1) (by omega) hw
    have e := Z.unit_step (u := f i j) (v := f i (j+1)) (s := 1/2) (t := r/2)
      (by rw [hx,hx'];push_cast;ring) (by rw [hy,hy'];push_cast;unfold r;ring)
      (by nlinarith only [hr2])
    linarith only [e]
  · intro i j hij hv hw
    obtain ⟨hx,hy⟩ := site (i+1) j (by omega) hv
    obtain ⟨hx',hy'⟩ := site i (j+1) (by omega) hw
    have e := Z.unit_step (u := f (i+1) j) (v := f i (j+1)) (s := -1/2) (t := r/2)
      (by rw [hx,hx'];push_cast;ring) (by rw [hy,hy'];push_cast;unfold r;ring)
      (by nlinarith only [hr2])
    linarith only [e]
#print axioms LimitTest.toTriVel


/-- A nonzero normalized velocity is impossible at a complete triangular
lattice with a single noncorner site removed. -/
theorem LimitTest.noLattice (Z : LimitTest n X Y g) (f : ℕ → ℕ → Fin m)
    (site : ∀ i j, i+j ≤ n → (i,j) ≠ (h,k) →
      X (f i j) = (i:ℝ)+j/2 ∧ Y (f i j) = Real.sqrt 3*j/2)
    (pin₀ : f 0 0 ∈ g.1 ∧ f 0 0 ∈ g.2.1)
    (pin₁ : f n 0 ∈ g.1 ∧ f n 0 ∈ g.2.2.1)
    (pin₂ : f 0 n ∈ g.2.1 ∧ f 0 n ∈ g.2.2.1)
    (onto : ∀ u, ∃ i j, i+j ≤ n ∧ (i,j) ≠ (h,k) ∧ f i j = u)
    (hh : h+k ≤ n) (h0 : 0 < h+k) (h1 : h < n) (h2 : k < n) : False := by
  obtain ⟨V,hc,hp,hq,_⟩ := Z.toTriVel f site pin₀ pin₁ pin₂
  obtain ⟨hz,hv⟩ := V.zero hh h0 h1 h2
  rcases Z.nonzero with pos|⟨u,hu⟩
  · exact pos.ne' (hc.symm.trans hz)
  obtain ⟨i,j,hij,he,rfl⟩ := onto u
  obtain ⟨p,q,_⟩ := hv i j hij he
  rw [hp] at p
  rw [hq,p,zero_add] at q
  have b := (mul_eq_zero.mp q).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact hu.elim (fun hn => hn p) (fun hn => hn b)
#print axioms LimitTest.noLattice

/-- Each marked corner has a preimage under the placement. Its coordinates
force that preimage to be the corresponding lattice corner. -/
theorem LimitTest.noGrid (Z : LimitTest n X Y g) (f : ℕ → ℕ → Fin m)
    (site : ∀ i j, i+j ≤ n → (i,j) ≠ (h,k) →
      X (f i j) = (i:ℝ)+j/2 ∧ Y (f i j) = Real.sqrt 3*j/2)
    (p q r : Fin m)
    (pins : p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧ r ∈ g.2.1 ∧ r ∈ g.2.2.1)
    (onto : ∀ u, ∃ i j, i+j ≤ n ∧ (i,j) ≠ (h,k) ∧ f i j = u)
    (hh : h+k ≤ n) : False := by
  obtain ⟨pb,pl,qb,qr,rl,rr⟩ := pins
  have root : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have base (i j : ℕ) (hij : i+j ≤ n) (he : (i,j) ≠ (h,k))
      (hb : f i j ∈ g.1) : j = 0 := by
    have hy := (Z.baseEq _ hb).1
    rw [(site i j hij he).2] at hy
    have hj := (mul_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right
      (by norm_num))).resolve_left root
    exact_mod_cast hj
  have left (i j : ℕ) (hij : i+j ≤ n) (he : (i,j) ≠ (h,k))
      (hl : f i j ∈ g.2.1) : i = 0 := by
    have hxy := (Z.leftEq _ hl).1
    obtain ⟨hx,hy⟩ := site i j hij he
    rw [hx,hy] at hxy
    have hi : (i:ℝ) = 0 := (mul_eq_zero.mp
      (show Real.sqrt 3 * i = 0 by linarith only [hxy])).resolve_left root
    exact_mod_cast hi
  have right (i j : ℕ) (hij : i+j ≤ n) (he : (i,j) ≠ (h,k))
      (hr : f i j ∈ g.2.2.1) : i+j = n := by
    have hxy := (Z.rightEq _ hr).1
    obtain ⟨hx,hy⟩ := site i j hij he
    rw [hx,hy] at hxy
    have hi : (i:ℝ)+j = n := mul_left_cancel₀ root (by linarith only [hxy])
    exact_mod_cast hi
  obtain ⟨i,j,hij,he,rfl⟩ := onto p
  obtain rfl := base i j hij he pb
  obtain rfl := left i 0 hij he pl
  obtain ⟨i,j,hij,he',rfl⟩ := onto q
  obtain rfl := base i j hij he' qb
  have hi : i = n := right i 0 hij he' qr
  subst i
  obtain ⟨i,j,hij,he'',rfl⟩ := onto r
  obtain rfl := left i j hij he'' rl
  have hj : j = n := by simpa using right 0 j hij he'' rr
  subst j
  apply Z.noLattice f site ⟨pb,pl⟩ ⟨qb,qr⟩ ⟨rl,rr⟩ onto hh
  all_goals simp only [ne_eq,Prod.mk.injEq] at he he' he''; omega
#print axioms LimitTest.noGrid

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
