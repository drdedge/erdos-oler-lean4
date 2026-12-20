import Vacancy

/-!
# Lattice exterior weights in Propositions 9.2, 9.3 and 9.5

Integer weights represent six times the coefficient of a vertex. The
zigzag and central patch use the Appendix B checks on the lattice with
one missing point. For a fan the two missing points are (0,0) and (1,0).
The checks below are extended from finite boxes to all lattice sites.
-/

namespace ErdosOlerCore.Patch.Lattice

abbrev Table := ℤ → ℤ → ℤ

def hole (fan : Bool) (x y : ℤ) : Bool :=
  if fan then (x == 0 || x == 1) && y == 0 else x == 0 && y == 0

def omitEdge (fan : Bool) (a b : Eis) : Bool :=
  if fan then false else isRimEdgeB a b

def facesAt (fan : Bool) (w : Table) (x y : ℤ) : Bool :=
  let f := hole fan
  (f x y || f (x+1) y || f x (y+1) ||
    (w x y + w (x+1) y + w x (y+1) - 3 * min (w x y) (min (w (x+1) y) (w x (y+1))) ≤ 12)) &&
  (f (x+1) y || f (x+1) (y+1) || f x (y+1) ||
    (w (x+1) y + w (x+1) (y+1) + w x (y+1) -
      3 * min (w (x+1) y) (min (w (x+1) (y+1)) (w x (y+1))) ≤ 12))

def edgesAt (fan : Bool) (w : Table) (x y : ℤ) : Bool :=
  let f := hole fan
  (f x y || f (x+1) y || f x (y+1) || f (x+1) (y-1) || omitEdge fan (x,y) (x+1,y) ||
    (w x y + w (x+1) y - w x (y+1) - w (x+1) (y-1) ≤ 6)) &&
  (f x y || f x (y+1) || f (x+1) y || f (x-1) (y+1) || omitEdge fan (x,y) (x,y+1) ||
    (w x y + w x (y+1) - w (x+1) y - w (x-1) (y+1) ≤ 6)) &&
  (f x y || f (x+1) (y-1) || f (x+1) y || f x (y-1) || omitEdge fan (x,y) (x+1,y-1) ||
    (w x y + w (x+1) (y-1) - w (x+1) y - w x (y-1) ≤ 6))

def step (p : Eis) (i : Fin 6) : Eis :=
  (p.1+(eisDir i).1,p.2+(eisDir i).2)

def omitWall (fan : Bool) (_p a b : Eis) : Bool :=
  if fan then false else a == (0,0) || b == (0,0)

def skipSector (fan : Bool) (p a b : Eis) : Bool :=
  if fan then false else isRimVertB p && !isExtRimPair p a b

def dirList : List (Fin 6) := [0,1,2,3,4,5]

def wallsAt (fan : Bool) (w : Table) (x y : ℤ) : Bool :=
  if hole fan x y then true
  else dirList.all fun i =>
    let a := step (x,y) i
    let b := step (x,y) (i+3)
    if omitWall fan (x,y) a b then true
    else if skipSector fan (x,y) a b then true
    else max 0 (w x y - w a.1 a.2) + max 0 (w x y - w b.1 b.2) ≤ 14

def short : List ℤ := [-3,-2,-1,0,1,2]
def normal : List ℤ := [-3,-2,-1,0,1,2,3]
def wide : List ℤ := [-3,-2,-1,0,1,2,3,4]
def hi (fan : Bool) : ℤ := if fan then 3 else 2
def faceXs (fan : Bool) := if fan then normal else short
def sideXs (fan : Bool) := if fan then wide else normal

def box (xs ys : List ℤ) (test : ℤ → ℤ → Bool) : Bool :=
  xs.all fun x => ys.all fun y => test x y

/-- A finite certificate and a constant background outside the support. -/
structure Grid where
  fan : Bool
  w : Table
  faces : box (faceXs fan) short (facesAt fan w) = true
  edges : box (sideXs fan) normal (edgesAt fan w) = true
  walls : box (sideXs fan) normal (wallsAt fan w) = true
  outer : ∀ x y, x < -2 ∨ hi fan < x ∨ y < -2 ∨ 2 < y → w x y = 3

def hexGrid (w : Table) (rw : Fin 6 → ℤ)
    (he : ∀ x y, w x y = extWeight rw tipMap radMap (x,y))
    (hf : checkFaceBox w = true) (hi : checkEdgeBox w = true)
    (hw : checkWallBox w = true) : Grid where
  fan := false
  w := w
  faces := hf
  edges := hi
  walls := hw
  outer := by
    intro x y h
    rw [he]
    apply extWeight_outer
    change x < -2 ∨ 2 < x ∨ y < -2 ∨ 2 < y at h
    dsimp only
    have := le_abs_self x
    have := le_abs_self y
    have := neg_le_abs x
    have := neg_le_abs y
    omega

def z1 := hexGrid wZ1 rw_z1 (fun x y => (extWeight_eq_at rw_z1 x y).symm)
  appendix_b_faces_z1 appendix_b_edges_z1 appendix_b_walls_z1
def z2 := hexGrid wZ2 rw_z2 (fun x y => (extWeight_eq_at rw_z2 x y).symm)
  appendix_b_faces_z2 appendix_b_edges_z2 appendix_b_walls_z2
def z3 := hexGrid wZ3 rw_z3 (fun x y => (extWeight_eq_at rw_z3 x y).symm)
  appendix_b_faces_z3 appendix_b_edges_z3 appendix_b_walls_z3
def z4 := hexGrid wZ4 rw_z4 (fun x y => (extWeight_eq_at rw_z4 x y).symm)
  appendix_b_faces_z4 appendix_b_edges_z4 appendix_b_walls_z4
def central := hexGrid wC rw_c (fun x y => (extWeight_eq_at rw_c x y).symm)
  appendix_b_faces_c appendix_b_edges_c appendix_b_walls_c

/-- Each Boolean selects the lower B weight (three tripled units). -/
def bw (b : Bool) : ℤ := if b then 6 else 10
def ab (b : Bool) : ℤ := if b then 8 else 10
def bc (b : Bool) : ℤ := if b then 4 else 2

/-- The link is (0,1), (-1,1), (-1,0), (0,-1), (1,-1), (2,-1),
(2,0), (1,1). Both missing sites carry the center weight for testing
a wall edge going into the center from a link vertex. -/
def fanTable (p q r s : Bool) (x y : ℤ) : ℤ :=
  if y == 0 then
    if x == -2 || x == 3 then 6 else if -1 ≤ x ∧ x ≤ 2 then 10 else 3
  else if y == 1 then
    if x == -2 then ab p else if x == -1 then bw p else if x == 0 then 0
    else if x == 1 then bw s else if x == 2 then ab s else 3
  else if y == -1 then
    if x == -1 then ab q else if x == 0 then bw q else if x == 1 then 0
    else if x == 2 then bw r else if x == 3 then ab r else 3
  else if y == 2 then
    if x == -2 || x == 1 then 6 else if x == -1 then bc p else if x == 0 then bc s else 3
  else if y == -2 then
    if x == 0 || x == 3 then 6 else if x == 1 then bc q else if x == 2 then bc r else 3
  else 3

theorem fan_outer (p q r s : Bool) (x y : ℤ)
    (h : x < -2 ∨ hi true < x ∨ y < -2 ∨ 2 < y) : fanTable p q r s x y = 3 := by
  change x < -2 ∨ 3 < x ∨ y < -2 ∨ 2 < y at h
  unfold fanTable
  simp only [Bool.or_eq_true,beq_iff_eq]
  split_ifs <;> omega

#print axioms fan_outer

theorem fan_faces (p q r s : Bool) :
    box normal short (facesAt true (fanTable p q r s)) = true := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

#print axioms fan_faces

theorem fan_edges (p q r s : Bool) :
    box wide normal (edgesAt true (fanTable p q r s)) = true := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

#print axioms fan_edges

theorem fan_walls (p q r s : Bool) :
    box wide normal (wallsAt true (fanTable p q r s)) = true := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

#print axioms fan_walls

def fanGrid (p q r s : Bool) : Grid :=
  ⟨true,fanTable p q r s,fan_faces p q r s,fan_edges p q r s,fan_walls p q r s,
    fan_outer p q r s⟩

theorem box_at {xs ys : List ℤ} {test : ℤ → ℤ → Bool} (h : box xs ys test = true)
    {x y : ℤ} (hx : x ∈ xs) (hy : y ∈ ys) : test x y = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy

#print axioms box_at

theorem step_bound (i : Fin 6) :
    -1 ≤ (eisDir i).1 ∧ (eisDir i).1 ≤ 1 ∧ -1 ≤ (eisDir i).2 ∧ (eisDir i).2 ≤ 1 := by
  fin_cases i <;> decide

#print axioms step_bound

namespace Grid

variable (G : Grid) (x y : ℤ)

def intWeight (p : Eis) := G.w p.1 p.2
noncomputable def weight (p : Eis) := (G.intWeight p : ℝ)/6

theorem all_faces : facesAt G.fan G.w x y = true := by
  by_cases h : -3 ≤ x ∧ x ≤ hi G.fan ∧ -3 ≤ y ∧ y ≤ 2
  · apply box_at G.faces
    · cases hfan : G.fan <;> simp [faceXs,short,normal] <;> simp [hi,hfan] at h <;> omega
    · simp [short]; omega
  · have h₁ := G.outer x y (by omega)
    have h₂ := G.outer (x+1) y (by omega)
    have h₃ := G.outer x (y+1) (by omega)
    have h₄ := G.outer (x+1) (y+1) (by omega)
    norm_num [facesAt,h₁,h₂,h₃,h₄]

#print axioms all_faces

theorem all_edges : edgesAt G.fan G.w x y = true := by
  by_cases h : -3 ≤ x ∧ x ≤ hi G.fan + 1 ∧ -3 ≤ y ∧ y ≤ 3
  · apply box_at G.edges
    · cases hfan : G.fan <;> simp [sideXs,wide,normal] <;> simp [hi,hfan] at h <;> omega
    · simp [normal]; omega
  · have h₁ := G.outer x y (by omega)
    have h₂ := G.outer (x+1) y (by omega)
    have h₃ := G.outer x (y+1) (by omega)
    have h₄ := G.outer (x+1) (y-1) (by omega)
    have h₅ := G.outer (x-1) (y+1) (by omega)
    have h₆ := G.outer x (y-1) (by omega)
    norm_num [edgesAt,h₁,h₂,h₃,h₄,h₅,h₆]

#print axioms all_edges

theorem all_walls : wallsAt G.fan G.w x y = true := by
  by_cases h : -3 ≤ x ∧ x ≤ hi G.fan + 1 ∧ -3 ≤ y ∧ y ≤ 3
  · apply box_at G.walls
    · cases hfan : G.fan <;> simp [sideXs,wide,normal] <;> simp [hi,hfan] at h <;> omega
    · simp [normal]; omega
  · have h₁ := G.outer x y (by omega)
    have h₂ : ∀ i, G.intWeight (step (x,y) i) = 3 := by
      intro i
      have := step_bound i
      apply G.outer
      simp only [step]
      omega
    unfold wallsAt
    split
    · rfl
    apply List.all_eq_true.mpr
    intro i _
    dsimp only
    split
    · rfl
    split
    · rfl
    unfold intWeight at h₂
    rw [h₁,h₂,h₂]
    decide

#print axioms all_walls

end Grid

/-- The two orientations of elementary triangles in lattice coordinates. -/
inductive Cell : Eis → Eis → Eis → Prop where
  | up (x y : ℤ) : Cell (x,y) (x+1,y) (x,y+1)
  | down (x y : ℤ) : Cell (x+1,y) (x+1,y+1) (x,y+1)

/-- Three orientations of an undirected edge with its two opposite vertices. -/
inductive Rhombus : Eis → Eis → Eis → Eis → Prop where
  | east (x y : ℤ) : Rhombus (x,y) (x+1,y) (x,y+1) (x+1,y-1)
  | north (x y : ℤ) : Rhombus (x,y) (x,y+1) (x+1,y) (x-1,y+1)
  | diagonal (x y : ℤ) : Rhombus (x,y) (x+1,y-1) (x+1,y) (x,y-1)

namespace Grid
variable (G : Grid) {a b c d : Eis}

def present (p : Eis) : Prop := hole G.fan p.1 p.2 = false

structure Face (a b c : Eis) : Prop where
  shape : Cell a b c
  va : G.present a
  vb : G.present b
  vc : G.present c

structure Edge (a b c d : Eis) : Prop where
  shape : Rhombus a b c d
  va : G.present a
  vb : G.present b
  vc : G.present c
  vd : G.present d
  interior : omitEdge G.fan a b = false

theorem face_ok (h : G.Face a b c) : faceOk G.intWeight a b c := by
  obtain ⟨hs,ha,hb,hc⟩ := h
  unfold present at ha hb hc
  unfold faceOk intWeight
  cases hs with
  | up x y =>
    have he := G.all_faces x y
    simp only [facesAt,Bool.and_eq_true] at he
    dsimp only at ha hb hc
    simpa only [ha,hb,hc,Bool.false_or,decide_eq_true_eq] using he.1
  | down x y =>
    have he := G.all_faces x y
    simp only [facesAt,Bool.and_eq_true] at he
    dsimp only at ha hb hc
    simpa only [ha,hb,hc,Bool.false_or,decide_eq_true_eq] using he.2

#print axioms face_ok

theorem edge_ok (h : G.Edge a b c d) : edgeOk G.intWeight a b c d := by
  obtain ⟨hs,ha,hb,hc,hd,hi⟩ := h
  unfold present at ha hb hc hd
  unfold edgeOk intWeight
  cases hs with
  | east x y =>
    have he := G.all_edges x y
    simp only [edgesAt,Bool.and_eq_true] at he
    dsimp only at ha hb hc hd
    simpa only [ha,hb,hc,hd,hi,Bool.false_or,decide_eq_true_eq] using he.1.1
  | north x y =>
    have he := G.all_edges x y
    simp only [edgesAt,Bool.and_eq_true] at he
    dsimp only at ha hb hc hd
    simpa only [ha,hb,hc,hd,hi,Bool.false_or,decide_eq_true_eq] using he.1.2
  | diagonal x y =>
    have he := G.all_edges x y
    simp only [edgesAt,Bool.and_eq_true] at he
    dsimp only at ha hb hc hd
    simpa only [ha,hb,hc,hd,hi,Bool.false_or,decide_eq_true_eq] using he.2

#print axioms edge_ok

theorem face_test (h : G.Face a b c) (hd : d=a ∨ d=b ∨ d=c) :
    G.weight a + G.weight b + G.weight c - 3*G.weight d ≤ 2 := by
  have he := G.face_ok h
  unfold faceOk at he
  have hi : G.intWeight a + G.intWeight b + G.intWeight c - 3*G.intWeight d ≤ 12 := by
    rcases hd with rfl|rfl|rfl <;> omega
  have hr : (G.intWeight a : ℝ) + G.intWeight b + G.intWeight c - 3*G.intWeight d ≤ 12 :=
    by exact_mod_cast hi
  unfold weight
  linarith only [hr]

#print axioms face_test

theorem edge_test (h : G.Edge a b c d) :
    G.weight a + G.weight b - G.weight c - G.weight d ≤ 1 := by
  have hi := G.edge_ok h
  unfold edgeOk at hi
  have hr : (G.intWeight a : ℝ) + G.intWeight b - G.intWeight c - G.intWeight d ≤ 6 :=
    by exact_mod_cast hi
  unfold weight
  linarith only [hr]

#print axioms edge_test

/-- A wall interval consisting of three consecutive virtual sectors.
On the hexagonal rim these must be exterior sectors. -/
def Straight (p a b : Eis) : Prop :=
  G.present p ∧ omitWall G.fan p a b = false ∧ skipSector G.fan p a b = false ∧
    ∃ i : Fin 6, a = step p i ∧ b = step p (i+3)

theorem straight_int {p : Eis} (h : G.Straight p a b) :
    max 0 (G.intWeight p - G.intWeight a) + max 0 (G.intWeight p - G.intWeight b) ≤ 14 := by
  obtain ⟨hp,he,hs,i,rfl,rfl⟩ := h
  have hw := G.all_walls p.1 p.2
  unfold present at hp
  simp only [wallsAt,hp,Bool.false_eq_true,↓reduceIte,Prod.mk.eta] at hw
  have hi : i ∈ dirList := by fin_cases i <;> decide
  have h' := List.all_eq_true.mp hw i hi
  simpa only [he,hs,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,intWeight] using h'

#print axioms straight_int

theorem straight_test {p : Eis} (h : G.Straight p a b) :
    max 0 (G.weight p-G.weight a) + max 0 (G.weight p-G.weight b) ≤ 7/3 := by
  have hr : max 0 ((G.intWeight p : ℝ) - G.intWeight a) +
      max 0 ((G.intWeight p : ℝ) - G.intWeight b) ≤ 14 := by exact_mod_cast G.straight_int h
  unfold weight
  rw [max_def,max_def] at hr ⊢
  split_ifs at hr ⊢ <;> linarith

#print axioms straight_test

end Grid

def zigGrid : Bool → Bool → Grid
  | true, true => z1
  | true, false => z2
  | false, true => z3
  | false, false => z4

def hexLink : Fin 6 → Eis := rimVert
def hexTip (i : Fin 6) : Eis := hexLink i + hexLink (i+1)
def zigCap : Fin 6 → ℤ := ![0,6,6,0,6,6]

def fanLink : Fin 8 → Eis :=
  ![(0,1),(-1,1),(-1,0),(0,-1),(1,-1),(2,-1),(2,0),(1,1)]
def fanTip : Fin 8 → Eis :=
  ![(-1,2),(-2,1),(-1,-1),(1,-2),(2,-2),(3,-1),(2,1),(0,2)]
def fanCap : Fin 8 → ℤ := ![6,0,0,6,6,0,0,6]

theorem zig_weights (p q : Bool) (i : Fin 6) :
    (zigGrid p q).intWeight (hexLink i) = ![10,bw p,0,10,bw q,0] i := by
  cases p <;> cases q <;> fin_cases i <;> rfl

#print axioms zig_weights

theorem central_weights (i : Fin 6) :
    central.intWeight (hexLink i) = ![8,0,8,0,8,0] i := by
  fin_cases i <;> rfl

#print axioms central_weights

theorem fan_weights (p q r s : Bool) (i : Fin 8) :
    (fanGrid p q r s).intWeight (fanLink i) = ![0,bw p,10,bw q,0,bw r,10,bw s] i := by
  fin_cases i <;> rfl

#print axioms fan_weights

/-- The two endpoints and the exterior tip specify the coefficient
charged to a patch rim. cap6 is measured in the same units as the table. -/
structure Ports (G : Grid) (n : ℕ) [NeZero n] where
  site : Fin n → Eis
  tip : Fin n → Eis
  cap6 : Fin n → ℤ
  check : ∀ i, max 0 (G.intWeight (site i) + G.intWeight (site (i+1)) -
    2*G.intWeight (tip i)) ≤ cap6 i

def zigPorts (p q : Bool) : Ports (zigGrid p q) 6 where
  site := hexLink
  tip := hexTip
  cap6 := zigCap
  check := by
    intro i
    cases p <;> cases q <;> fin_cases i <;> decide

def centralPorts : Ports central 6 where
  site := hexLink
  tip := hexTip
  cap6 := fun _ => 0
  check := by intro i; fin_cases i <;> decide

theorem fan_check (p q r s : Bool) (i : Fin 8) :
    max 0 ((fanGrid p q r s).intWeight (fanLink i) +
      (fanGrid p q r s).intWeight (fanLink (i+1)) -
      2*(fanGrid p q r s).intWeight (fanTip i)) ≤ fanCap i := by
  cases p <;> cases q <;> cases r <;> cases s <;> fin_cases i <;> decide

#print axioms fan_check

def fanPorts (p q r s : Bool) : Ports (fanGrid p q r s) 8 where
  site := fanLink
  tip := fanTip
  cap6 := fanCap
  check := fan_check p q r s

namespace Ports

variable {G : Grid} {n : ℕ} [NeZero n] (P : Ports G n)

noncomputable def cap (i : Fin n) := (P.cap6 i : ℝ)/6

theorem test (i : Fin n) :
    max 0 (G.weight (P.site i) + G.weight (P.site (i+1)) - 2*G.weight (P.tip i)) ≤ P.cap i := by
  have h : max 0 ((G.intWeight (P.site i) : ℝ) + G.intWeight (P.site (i+1)) -
      2*G.intWeight (P.tip i)) ≤ (P.cap6 i : ℝ) := by exact_mod_cast P.check i
  unfold Grid.weight cap
  rw [max_le_iff] at h ⊢
  constructor <;> linarith

#print axioms test

theorem cap_nonneg (i : Fin n) : 0 ≤ P.cap i := le_trans (le_max_left _ _) (P.test i)

#print axioms cap_nonneg

end Ports

noncomputable def low (t : ℝ) : Bool := if t = 0 then false else true

theorem low_value {t : ℝ} (h : t=0 ∨ t=2/3) :
    (bw (low t) : ℝ)/6 = 5/3 - t := by
  rcases h with rfl|rfl <;> norm_num [bw,low]

#print axioms low_value

end ErdosOlerCore.Patch.Lattice

namespace ErdosOlerCore.Patch
open ErdosOlerCore.Patch.Lattice
noncomputable section

theorem PhysicalPair.slope_cases (p : PhysicalPair) : p.slope = 0 ∨ p.slope = 2/3 :=
  (Block.physical p).slope_cases

#print axioms PhysicalPair.slope_cases

def Zigzag.grid (X : Zigzag) := zigGrid (low X.p.slope) (low X.q.slope)
def Zigzag.ports (X : Zigzag) : Ports X.grid 6 := zigPorts (low X.p.slope) (low X.q.slope)

theorem Zigzag.grid_weight (X : Zigzag) (i : Fin 6) :
    X.grid.weight (hexLink i) = X.weight i := by
  unfold grid Grid.weight weight
  rw [zig_weights]
  fin_cases i <;> norm_num [low_value X.p.slope_cases,low_value X.q.slope_cases]

#print axioms Zigzag.grid_weight

def Fan.grid (X : Fan) := fanGrid (low X.p.slope) (low X.q.slope) (low X.r.slope) (low X.s.slope)
def Fan.ports (X : Fan) : Ports X.grid 8 :=
  fanPorts (low X.p.slope) (low X.q.slope) (low X.r.slope) (low X.s.slope)

theorem Fan.grid_weight (X : Fan) (i : Fin 8) :
    X.grid.weight (fanLink i) = X.weight i := by
  unfold grid Grid.weight weight
  rw [fan_weights]
  fin_cases i <;> norm_num [low_value X.p.slope_cases,low_value X.q.slope_cases,
    low_value X.r.slope_cases,low_value X.s.slope_cases]

#print axioms Fan.grid_weight

theorem Fan.grid_center (X : Fan) : X.grid.weight (0,0) = 5/3 ∧ X.grid.weight (1,0) = 5/3 := by
  change (↑(10 : ℤ) : ℝ)/6 = 5/3 ∧ (↑(10 : ℤ) : ℝ)/6 = 5/3
  norm_num

#print axioms Fan.grid_center

theorem Lattice.central_grid_weight (i : Fin 6) :
    central.weight (hexLink i) = ![4/3,0,4/3,0,4/3,0] i := by
  unfold Grid.weight
  rw [central_weights]
  fin_cases i <;> norm_num

#print axioms Lattice.central_grid_weight

end
end ErdosOlerCore.Patch

namespace ErdosOlerCore.Patch.Lattice
open Exterior
noncomputable section

variable {F I W R : Type*} {n : ℕ} [NeZero n] {G : Grid}
variable (P : Ports G n) (e : (F × Fin 3) ≃ ((I × Bool) ⊕ (W ⊕ R)))
    (V : F × Fin 3 → Eis) (idx : R → Fin n)

/-- The distinguished side at a corner has unordered endpoints a,b
and opposite vertex c. No ordering of lengths in the chart is imposed. -/
def Side (p : F × Fin 3) (a b c : Eis) : Prop :=
  V p = c ∧ ((V (p.1,p.2+1) = a ∧ V (p.1,p.2+2) = b) ∨
    (V (p.1,p.2+1) = b ∧ V (p.1,p.2+2) = a))

/-- Local development into the lattice. The face chart is allowed to
rotate or reverse relative to the metric order of the physical face. -/
structure Charts : Prop where
  face : ∀ p, ∃ a b c, G.Face a b c ∧
    (Side V p a b c ∨ Side V p b c a ∨ Side V p c a b)
  edge : ∀ i, ∃ a b c d, G.Edge a b c d ∧
    ((Side V (e.symm (.inl (i,true))) a b c ∧ Side V (e.symm (.inl (i,false))) a b d) ∨
     (Side V (e.symm (.inl (i,true))) a b d ∧ Side V (e.symm (.inl (i,false))) a b c))
  rim : ∀ r, Side V (Exterior.edge e r) (P.site (idx r)) (P.site (idx r + 1)) (P.tip (idx r))

variable {P e V idx}

theorem Side.weight_eq {p : F × Fin 3} {a b c : Eis} (h : Side V p a b c)
    (G : Grid) : oppositeWeight (G.weight ∘ V) p = G.weight a + G.weight b - 2*G.weight c := by
  obtain ⟨f,j⟩ := p
  have he : (∑ k, G.weight (V (f,k))) =
      G.weight (V (f,j)) + G.weight (V (f,j+1)) + G.weight (V (f,j+2)) := by
    fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring
  unfold oppositeWeight
  simp only [Function.comp_apply,he]
  rcases h with ⟨hc,⟨ha,hb⟩|⟨hb,ha⟩⟩ <;> dsimp only at ha hb hc <;> rw [ha,hb,hc] <;> ring

#print axioms Side.weight_eq

namespace Charts

variable (h : Charts P e V idx)
include h

theorem face_test (p : F × Fin 3) : oppositeWeight (G.weight ∘ V) p ≤ 2 := by
  obtain ⟨a,b,c,ht,hs⟩ := h.face p
  rcases hs with hs|hs|hs
  · rw [hs.weight_eq]
    linarith only [G.face_test ht (d := c) (by simp)]
  · rw [hs.weight_eq]
    linarith only [G.face_test ht (d := a) (by simp)]
  · rw [hs.weight_eq]
    linarith only [G.face_test ht (d := b) (by simp)]

#print axioms face_test

theorem edge_test (i : I) :
    oppositeWeight (G.weight ∘ V) (e.symm (.inl (i,true))) +
      oppositeWeight (G.weight ∘ V) (e.symm (.inl (i,false))) ≤ 2 := by
  obtain ⟨a,b,c,d,ht,hs⟩ := h.edge i
  rcases hs with ⟨hs,hr⟩|⟨hs,hr⟩ <;> rw [hs.weight_eq,hr.weight_eq] <;>
    linarith only [G.edge_test ht]

#print axioms edge_test

theorem rim_test (r : R) :
    max 0 (oppositeWeight (G.weight ∘ V) (Exterior.edge e r)) ≤ P.cap (idx r) := by
  rw [(h.rim r).weight_eq]
  exact P.test _

#print axioms rim_test

/-- All three exterior coefficient requirements follow from the charts.
The remaining arguments are metric, including the opposite angles on
the physical interface. -/
theorem tests {X θ : F × Fin 3 → ℝ} {area : F → ℝ} {len : W → ℝ} {b : R → ℝ}
    (hm : DiskMetric X θ area)
    (hshared : ∀ i, X (e.symm (.inl (i,true))) = X (e.symm (.inl (i,false))))
    (hang : ∀ i, θ (e.symm (.inl (i,true))) + θ (e.symm (.inl (i,false))) ≤ 180)
    (hlen : ∀ w, X (e.symm (.inr (.inl w))) = len w ^ 2)
    (hunit : ∀ w, 1 ≤ len w)
    (hb : ∀ r, b r ≤ 120)
    (hd : ∀ r, θ (Exterior.edge e r)+b r ≤ 180)
    (hc : ∀ r, b r > 90 → 2+2*Real.sin ((b r-90)*Real.pi/180) ≤ X (Exterior.edge e r)) :
    Exterior.Tests e X θ area (G.weight ∘ V) len b (P.cap ∘ idx) :=
  ⟨hm,h.face_test,hshared,hang,h.edge_test,hlen,hunit,
    fun r => ⟨h.rim_test r,hb r,hd r,hc r⟩⟩

#print axioms tests

end Charts

/-- Physical sides exposed by the patch. The mixed fan has one exposed
spoke CO without a rim address. It must belong to the wall part of the
partition, so no exterior face can claim its length allowance. -/
structure Costs (P : Ports G n) (k : ℕ) (total : ℝ) where
  terms : Fin k → Missing
  address : Fin k → Option (Fin n)
  matched : ∀ j i, address j = some i → (terms j).cap = P.cap i
  balance : total = ∑ j, (terms j).cost

namespace Costs

variable {k : ℕ} {total : ℝ} {M : Type*} (C : Costs P k total)
  (parts : (R ⊕ M) ≃ Fin k)

def outer (r : R) := C.terms (parts (.inl r))
def missing (i : M) := C.terms (parts (.inr i))

/-- A partition into exterior interfaces and patch-only walls. The
interior and exterior labels agree on both the slot and its squared length. -/
structure Match (X : F × Fin 3 → ℝ) (θ : F × Fin 3 → ℝ)
    (e : (F × Fin 3) ≃ ((I × Bool) ⊕ (W ⊕ R))) (idx : R → Fin n) : Prop where
  slot : ∀ r, C.address (parts (.inl r)) = some (idx r)
  length : ∀ r, X (Exterior.edge e r) = (C.outer parts r).l^2
  opposite : ∀ r, θ (Exterior.edge e r) + (C.outer parts r).angle ≤ 180

variable {C parts} {X θ : F × Fin 3 → ℝ} (h : C.Match parts X θ e idx)

include h

theorem Match.tests {area : F → ℝ} {len : W → ℝ} (chart : Charts P e V idx)
    (hm : DiskMetric X θ area)
    (hshared : ∀ i, X (e.symm (.inl (i,true))) = X (e.symm (.inl (i,false))))
    (hang : ∀ i, θ (e.symm (.inl (i,true))) + θ (e.symm (.inl (i,false))) ≤ 180)
    (hlen : ∀ w, X (e.symm (.inr (.inl w))) = len w ^ 2)
    (hunit : ∀ w, 1 ≤ len w) :
    Exterior.Tests e X θ area (G.weight ∘ V) len (fun r => (C.outer parts r).angle)
      (P.cap ∘ idx) := by
  refine chart.tests hm hshared hang hlen hunit (fun r => (C.outer parts r).small)
    h.opposite ?_
  intro r
  rw [h.length]
  exact (C.outer parts r).cosine

#print axioms Match.tests

theorem Match.rimSum [Fintype R] [Fintype M] :
    total = (∑ r, rim (X (Exterior.edge e r)) (C.outer parts r).angle (P.cap (idx r))) +
      ∑ i, (C.missing parts i).cost := by
  apply C.balance.trans
  rw [← Equiv.sum_comp parts (fun j => (C.terms j).cost),Fintype.sum_sum_type]
  apply congrArg (· + ∑ i, (C.missing parts i).cost)
  apply Finset.sum_congr rfl
  intro r _
  rw [h.length,← C.matched _ _ (h.slot r)]
  rfl

#print axioms Match.rimSum

end Costs

end
end ErdosOlerCore.Patch.Lattice

namespace ErdosOlerCore.Patch
open ErdosOlerCore.Patch.Lattice Exterior Real
noncomputable section

def Bank.xSlot (p : Bank) (cap : ℕ) : Missing where
  l := √p.x
  angle := p.first
  cap := cap
  unit := p.triangle.hx
  nonneg := by positivity
  small := p.first_cap
  cosine := by rw [p.x_sq]; exact p.first_cosine

def Bank.ySlot (p : Bank) : Missing where
  l := √p.y
  angle := p.second
  cap := 1
  unit := p.triangle.hy
  nonneg := by norm_num
  small := p.second_cap
  cosine := by rw [p.y_sq]; exact p.second_cosine

theorem Bank.cost_saved (p : Bank) : (p.xSlot 0).cost = p.px - Hsq p.x := by
  simp [xSlot,Missing.cost,rim,px,p.x_sq,sub_eq_add_neg]

#print axioms Bank.cost_saved

theorem Bank.cost_x (p : Bank) : (p.xSlot 1).cost = p.px := by
  simp [xSlot,Missing.cost,rim,px,p.x_sq]

#print axioms Bank.cost_x

theorem Bank.cost_y (p : Bank) : p.ySlot.cost = p.py := by
  simp [ySlot,Missing.cost,rim,py,p.y_sq]

#print axioms Bank.cost_y

theorem Zigzag.port_cap (X : Zigzag) (i : Fin 6) :
    X.ports.cap i = ![0,1,1,0,1,1] i := by
  change (zigCap i : ℝ)/6 = _
  fin_cases i <;> norm_num [zigCap]

#print axioms Zigzag.port_cap

theorem Fan.port_cap (X : Fan) (i : Fin 8) :
    X.ports.cap i = ![1,0,0,1,1,0,0,1] i := by
  change (fanCap i : ℝ)/6 = _
  fin_cases i <;> norm_num [fanCap]

#print axioms Fan.port_cap

/-- AB, BC, CD, DE, EF, FA in the zigzag. -/
def Zigzag.costs (X : Zigzag) : Costs X.ports 6
    (X.p.linkCost + X.p.right.px + X.q.linkCost + X.q.right.px) where
  terms := ![X.p.left.xSlot 0,X.p.right.ySlot,X.p.right.xSlot 1,
    X.q.left.xSlot 0,X.q.right.ySlot,X.q.right.xSlot 1]
  address := some
  matched := by
    intro j i h
    obtain rfl := Option.some.inj h
    rw [X.port_cap]
    fin_cases j <;> norm_num [Bank.xSlot,Bank.ySlot]
  balance := by
    simp [Fin.sum_univ_succ,PhysicalPair.linkCost,Bank.cost_saved,Bank.cost_x,Bank.cost_y]
    ring

/-- Two link edges per physical pair, ordered from C₀ around the fan. -/
def Fan.fullCosts (p q r s : PhysicalPair) : Costs (full p q r s).ports 8
    (p.linkCost + q.linkCost + r.linkCost + s.linkCost) where
  terms := ![p.right.ySlot,p.left.xSlot 0,q.left.xSlot 0,q.right.ySlot,
    r.right.ySlot,r.left.xSlot 0,s.left.xSlot 0,s.right.ySlot]
  address := some
  matched := by
    intro j i h
    obtain rfl := Option.some.inj h
    rw [Fan.port_cap]
    fin_cases j <;> norm_num [Bank.xSlot,Bank.ySlot]
  balance := by
    simp [Fin.sum_univ_succ,PhysicalPair.linkCost,Bank.cost_saved,Bank.cost_y]
    ring

/-- Five physical link edges and the unmatched CO wall spoke.
The mixed BO spoke uses its own allowance in (9.8). -/
def Fan.wallCosts (p q : PhysicalPair) (b : Bank) : Costs (wall p q b).ports 6
    (p.linkCost + q.linkCost + b.py + q.right.px) where
  terms := ![p.right.ySlot,p.left.xSlot 0,q.left.xSlot 0,q.right.ySlot,b.ySlot,q.right.xSlot 1]
  address := ![some 0,some 1,some 2,some 3,some 7,none]
  matched := by
    intro j i h
    rw [Fan.port_cap]
    fin_cases j <;> simp at h <;> subst i <;> norm_num [Bank.xSlot,Bank.ySlot]
  balance := by
    simp [Fin.sum_univ_succ,PhysicalPair.linkCost,Bank.cost_saved,Bank.cost_x,Bank.cost_y]
    ring

end
end ErdosOlerCore.Patch

namespace ErdosOlerCore.Central
open ErdosOlerCore.Patch.Lattice Real
noncomputable section

theorem rim_cosine {R a b c : ℝ} (ha : 1 ≤ len R a) (hb : 1 ≤ len R b)
    (hs : a+b+c=180) (hc : c ≤ 120) (ho : c > 90) :
    2+2*sin ((c-90)*π/180) ≤ len R c ^ 2 := by
  have hp := pi_pos
  have hneg : cos (rad c) ≤ 0 := by
    have h := strictAntiOn_cos.antitoneOn
      (show π/2 ∈ Set.Icc 0 π from ⟨by linarith,by linarith⟩)
      (show rad c ∈ Set.Icc 0 π from ⟨by unfold rad; nlinarith,by unfold rad; nlinarith⟩)
      (by unfold rad; nlinarith)
    rwa [cos_pi_div_two] at h
  rw [show (c-90)*π/180 = rad c-π/2 by unfold rad; ring,
    sin_sub,sin_pi_div_two,cos_pi_div_two,cosine_rule R hs]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ len R a*len R b-1 by nlinarith) hneg]

#print axioms rim_cosine

namespace Ear

variable {a x : ℝ} (u : Ear a x)

/-- Swapping the cyclic order of the two base vertices does not change
the ordered-angle convention in the central area calculation. -/
def betaSlot : Exterior.Missing where
  l := len u.ρ u.β
  angle := u.β
  cap := 0
  unit := u.unit₁
  nonneg := le_rfl
  small := by linarith [u.sum,u.γlo,u.clo]
  cosine := rim_cosine u.unit₂ u.unit₃ (by linarith [u.sum])
    (by linarith [u.sum,u.γlo,u.clo])

def gammaSlot : Exterior.Missing where
  l := len u.ρ u.γ
  angle := u.γ
  cap := 0
  unit := u.unit₂
  nonneg := le_rfl
  small := by linarith [u.sum,u.βlo,u.clo]
  cosine := rim_cosine u.unit₁ u.unit₃ (by linarith [u.sum])
    (by linarith [u.sum,u.βlo,u.clo])

def slot (reverse : Bool) := if reverse then u.gammaSlot else u.betaSlot

theorem slot_cap (r : Bool) : (u.slot r).cap = 0 := by cases r <;> rfl

#print axioms slot_cap

theorem slot_sum (r : Bool) : (u.slot r).cost + (u.slot (!r)).cost = u.rim := by
  cases r <;>
    simp [slot,betaSlot,gammaSlot,Exterior.Missing.cost,Exterior.rim,rim,charge] <;> ring

#print axioms slot_sum

end Ear

def centralCosts {a b c x y z : ℝ} (u : Ear a x) (v : Ear b y) (w : Ear c z)
    (ru rv rw : Bool) : Costs centralPorts 6 (u.rim + v.rim + w.rim) where
  terms := ![u.slot ru,u.slot (!ru),v.slot rv,v.slot (!rv),w.slot rw,w.slot (!rw)]
  address := some
  matched := by
    intro j i h
    obtain rfl := Option.some.inj h
    have he : centralPorts.cap j = 0 := by
      change ((0 : ℤ) : ℝ)/6 = 0
      norm_num
    rw [he]
    fin_cases j <;> simp [Ear.slot_cap]
  balance := by
    simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton]
    norm_num
    linarith only [u.slot_sum ru,v.slot_sum rv,w.slot_sum rw]

end
end ErdosOlerCore.Central

namespace ErdosOlerCore.Patch.Lattice
noncomputable section

theorem fan_range (p q r s : Bool) (a : Eis) :
    0 ≤ (fanGrid p q r s).weight a ∧ (fanGrid p q r s).weight a ≤ 5/3 := by
  have hb (i : Bool) : 0 ≤ bw i ∧ bw i ≤ 10 ∧ 0 ≤ bc i ∧ bc i ≤ 10 ∧
      0 ≤ ab i ∧ ab i ≤ 10 := by cases i <;> decide
  have hi : 0 ≤ fanTable p q r s a.1 a.2 ∧ fanTable p q r s a.1 a.2 ≤ 10 := by
    unfold fanTable
    have hp := hb p
    have hq := hb q
    have hr := hb r
    have hs := hb s
    split_ifs <;> omega
  have h : 0 ≤ (fanTable p q r s a.1 a.2 : ℝ) ∧ (fanTable p q r s a.1 a.2 : ℝ) ≤ 10 := by
    exact_mod_cast hi
  change 0 ≤ (fanTable p q r s a.1 a.2 : ℝ)/6 ∧ (fanTable p q r s a.1 a.2 : ℝ)/6 ≤ 5/3
  constructor <;> linarith

#print axioms fan_range

def centerSite (x : Eis) : Prop := x = (0,0) ∨ x = (1,0)
def bSite (x : Eis) : Prop := ∃ j : Fin 8, j.val % 2 = 1 ∧ x = fanLink j

theorem center_weight (p q r s : Bool) {x : Eis} (h : centerSite x) :
    (fanGrid p q r s).weight x = 5/3 := by
  rcases h with h|h <;> rw [h] <;> change ((10 : ℤ) : ℝ)/6 = 5/3 <;> norm_num

#print axioms center_weight

theorem b_weight (p q r s : Bool) {x : Eis} (h : bSite x) :
    1 ≤ (fanGrid p q r s).weight x := by
  obtain ⟨j,hj,rfl⟩ := h
  unfold Grid.weight
  rw [fan_weights]
  fin_cases j <;> norm_num at hj <;> norm_num <;> unfold bw <;> split <;> norm_num

#print axioms b_weight

/-- Three exterior sectors, or a wall passing through the fan center.
At the center itself at least one of the adjacent wall links goes to B. -/
inductive Wall : Grid → Eis → Eis → Eis → Prop where
  | straight {G : Grid} {p a b : Eis} (h : G.Straight p a b) : Wall G p a b
  | along {u v w z : Bool} {p a b : Eis} (h : centerSite a ∨ centerSite b) :
      Wall (fanGrid u v w z) p a b
  | center {u v w z : Bool} {p a b : Eis} (hc : centerSite p) (h : bSite a ∨ bSite b) :
      Wall (fanGrid u v w z) p a b

theorem Wall.test {G : Grid} {p a b : Eis} (h : Wall G p a b) :
    max 0 (G.weight p - G.weight a) + max 0 (G.weight p - G.weight b) ≤ 7/3 := by
  cases h with
  | straight h => exact G.straight_test h
  | @along u v w z _ _ _ h =>
    have hp := fan_range u v w z p
    have ha := fan_range u v w z a
    have hb := fan_range u v w z b
    rw [max_def,max_def]
    rcases h with h|h <;> have hi := center_weight u v w z h <;> split_ifs <;> linarith
  | @center u v w z _ _ _ hc h =>
    have hp := center_weight u v w z hc
    have ha := fan_range u v w z a
    have hb := fan_range u v w z b
    rw [max_def,max_def]
    rcases h with h|h <;> have hi := b_weight u v w z h <;> split_ifs <;> linarith

#print axioms Wall.test

variable {B : Type*} [Fintype B] {Eb J : ℝ}

def wallData (G : Grid) (s : Equiv.Perm B) (loc : B → Eis)
    (ψ height length : B → ℝ)
    (hn : ∀ i, 0 ≤ height i)
    (hs : ∀ i, |ψ i| ≤ 30)
    (hu : ∀ i, 1 ≤ length i)
    (hr : ∀ i, height (s i) - height i = length i * Real.sin (ψ i * Real.pi / 180))
    (hw : ∀ i, 0 < height i → Wall G (loc i) (loc (s i)) (loc (s.symm i)))
    (hb : 2 * (Real.sqrt 3 - 1) * (∑ i, height i) ≤ Eb)
    (hm : J ≤ 2 * (2 - Real.sqrt 3) * (∑ i, height i)) : Exterior.WallData B Eb J :=
  ⟨s,G.weight ∘ loc,ψ,height,length,hn,hs,hu,hr,fun i hi => (hw i hi).test,hb,hm⟩

end
end ErdosOlerCore.Patch.Lattice
