module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # The six model columns

Vertices have cyclic order A,U,V,W,Z,D. The indices used for the columns are
instead V,U,Z,W,A,D, the order of the unoriented slopes. The two rows
are divided by the *nominal* stations b,d, including after a perturbation.
-/

noncomputable section

namespace Tame.Model

def ξ (μ s : ℝ) := μ * s - μ * (s - 1) / 4

def X (μ s : ℝ) := ξ μ s / s

def frac (s : ℝ) := (s - 1) / s

/-- Columns after reversing V,U,A,D to put them in the first quadrant. -/
def dir (p μ κ b d : ℝ) : Fin 6 → ℝ × ℝ
  | 0 => (1 / b, 0)
  | 1 => ((1 - κ) * frac b, κ * frac d)
  | 2 => (p + X μ b, p - X μ d)
  | 3 => (1 - p - X μ b, 1 - p + X μ d)
  | 4 => (κ * frac b, (1 - κ) * frac d)
  | 5 => (0, 1 / d)

/-- The positive margin for the transverse term. -/
theorem bounds_X {μ s : ℝ} (hm : 0 < μ) (hs : 1 < s) :
    3 * μ / 4 < X μ s ∧ X μ s < μ := by
  have h : 0 < s := by linarith
  unfold X ξ
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · linarith
  · linarith [mul_pos hm (sub_pos.mpr hs)]

theorem bounds_frac {s : ℝ} (hs : 1 < s) : 0 < frac s ∧ frac s < 1 := by
  have h : 0 < s := by linarith
  exact ⟨div_pos (by linarith) h, (div_lt_iff₀ h).mpr (by linarith)⟩

/-- A sign and angular certificate with pairwise disjoint open sectors. -/
structure Sectors (f : Fin 6 → ℝ × ℝ) : Prop where
  Vx : 0 < (f 0).1
  Vy : (f 0).2 = 0
  Uy : 0 < (f 1).2
  U : 3 * (f 1).2 < (f 1).1
  Zlo : (f 2).1 < 3 * (f 2).2
  Zhi : (f 2).2 < (f 2).1
  Wlo : (f 3).1 < (f 3).2
  Whi : (f 3).2 < 3 * (f 3).1
  Ax : 0 < (f 4).1
  A : 3 * (f 4).1 < (f 4).2
  Dx : (f 5).1 = 0
  Dy : 0 < (f 5).2

theorem sectors {p μ κ b d : ℝ} (_hp : 0 < p) (_hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (hb : 1 < b) (hd : 1 < d)
    (hkb : 4 * κ < (b - 1) / b) (hkd : 4 * κ < (d - 1) / d) :
    Sectors (dir p μ κ b d) := by
  obtain ⟨xb, xb'⟩ := bounds_X hm hb
  obtain ⟨xd, xd'⟩ := bounds_X hm hd
  obtain ⟨fb, fb'⟩ := bounds_frac hb
  obtain ⟨fd, fd'⟩ := bounds_frac hd
  change 4 * κ < frac b at hkb
  change 4 * κ < frac d at hkd
  have ub := mul_lt_of_lt_one_right hk fb'
  have ud := mul_lt_of_lt_one_right hk fd'
  constructor <;> simp only [dir]
  · exact one_div_pos.mpr (by linarith)
  · exact mul_pos hk fd
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact mul_pos hk fb
  · linarith
  · exact one_div_pos.mpr (by linarith)

/-- Every direction is nonnegative and nonzero. -/
theorem Sectors.first {f : Fin 6 → ℝ × ℝ} (h : Sectors f) (i : Fin 6) :
    0 ≤ (f i).1 ∧ 0 ≤ (f i).2 ∧ 0 < (f i).1 + (f i).2 := by
  rcases h with ⟨vx,vy,uy,u,zl,zh,wl,wh,ax,a,dx,dy⟩
  fin_cases i <;> simp <;> constructor <;> first | linarith | constructor <;> linarith

/-- Angular coordinate on the full closed first quadrant, including the vertical ray. -/
def angle (v : ℝ × ℝ) := v.2 / (v.1 + v.2)

theorem Sectors.strictMono {f : Fin 6 → ℝ × ℝ} (h : Sectors f) :
    StrictMono (fun i => angle (f i)) := by
  have lo (i : Fin 6) (s : ℝ) (e : (f i).2 < s * ((f i).1 + (f i).2)) :
      angle (f i) < s := (div_lt_iff₀ (h.first i).2.2).mpr e
  have hi (i : Fin 6) (s : ℝ) (e : s * ((f i).1 + (f i).2) < (f i).2) :
      s < angle (f i) := (lt_div_iff₀ (h.first i).2.2).mpr e
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change angle (f 0) < angle (f 1)
    have zero : angle (f 0) = 0 := by simp [angle, h.Vy]
    exact zero.trans_lt (hi 1 0 (by linarith [h.Uy]))
  · exact (lo 1 (1/4) (by linarith [h.U])).trans (hi 2 (1/4) (by linarith [h.Zlo]))
  · exact (lo 2 (1/2) (by linarith [h.Zhi])).trans (hi 3 (1/2) (by linarith [h.Wlo]))
  · exact (lo 3 (3/4) (by linarith [h.Whi])).trans (hi 4 (3/4) (by linarith [h.A]))
  · change angle (f 4) < angle (f 5)
    have one : angle (f 5) = 1 := by simp [angle, h.Dx, h.Dy.ne']
    exact (lo 4 1 (by linarith [h.Ax])).trans_eq one.symm

theorem Sectors.det {f : Fin 6 → ℝ × ℝ} (h : Sectors f) (i j : Fin 6) (hij : i < j) :
    (f i).1 * (f j).2 > (f i).2 * (f j).1 := by
  have e := (div_lt_div_iff₀ (h.first i).2.2 (h.first j).2.2).mp (h.strictMono hij)
  linarith

theorem ordered {p μ κ b d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (hb : 1 < b) (hd : 1 < d)
    (hkb : 4 * κ < (b - 1) / b) (hkd : 4 * κ < (d - 1) / d) :
    (∀ i, 0 ≤ (dir p μ κ b d i).1 ∧ 0 ≤ (dir p μ κ b d i).2) ∧
    (∀ i j, i < j → (dir p μ κ b d i).1 * (dir p μ κ b d j).2 >
      (dir p μ κ b d i).2 * (dir p μ κ b d j).1) := by
  have cert := sectors hp hp' hm hmp hm' hk hb hd hkb hkd
  exact ⟨fun i => ⟨(cert.first i).1, (cert.first i).2.1⟩, cert.det⟩


/-! ## The frame formula and the two row relations

Every spatial position is treated one scalar coordinate at a time.
In particular the frame calculation applies to a height above any plane.
-/

abbrev Point := ℝ × ℝ × ℝ

def V (μ κ b : ℝ) : Point := (b, ξ μ b, (1 - 2 * κ) * (b - 1))

def D (μ κ d : ℝ) : Point := (d, -ξ μ d, -(1 - 2 * κ) * (d - 1))

/-- Position of each model vertex, allowing arbitrary changed hit triples. -/
def vertex (p : ℝ) (v w : Point) : Fin 6 → Point
  | 0 => v
  | 1 => (0,0,-1)
  | 2 => (1,1-p,0)
  | 3 => (1,-p,0)
  | 4 => (0,0,1)
  | 5 => w

def frame (p : ℝ) (h : Fin 6 → ℝ) (q : Point) : ℝ :=
  (h 4 + h 1)/2 + q.1 * ((1-p) * h 3 + p * h 2 - (h 4 + h 1)/2) +
    q.2.1 * (h 2 - h 3) + q.2.2 * (h 4 - h 1)/2

/-- The positions prescribed on the two rays are precisely the frame images. -/
theorem frame_hits (p μ κ b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) (h : Fin 6 → ℝ) :
    frame p h (V μ κ b) =
      (1-b)*(κ*h 4 + (1-κ)*h 1) + b*((1-p-X μ b)*h 3 + (p+X μ b)*h 2) ∧
    frame p h (D μ κ d) =
      (1-d)*((1-κ)*h 4 + κ*h 1) + d*((1-p+X μ d)*h 3 + (p-X μ d)*h 2) := by
  simp only [frame,V,D,X]
  constructor <;> field_simp <;> ring

/-- Normalized reoriented columns for arbitrary perturbed hit coordinates. -/
def changed (p b d : ℝ) (v w : Point) : Fin 6 → ℝ × ℝ
  | 0 => (1/b, 0)
  | 1 => ((v.1 - 1 + v.2.2)/(2*b), (w.1 - 1 + w.2.2)/(2*d))
  | 2 => ((p*v.1 + v.2.1)/b, (p*w.1 + w.2.1)/d)
  | 3 => (((1-p)*v.1 - v.2.1)/b, ((1-p)*w.1 - w.2.1)/d)
  | 4 => ((v.1 - 1 - v.2.2)/(2*b), (w.1 - 1 - w.2.2)/(2*d))
  | 5 => (0, 1/d)

theorem changed_nominal (p μ κ b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    changed p b d (V μ κ b) (D μ κ d) = dir p μ κ b d := by
  funext i
  fin_cases i <;> apply Prod.ext <;>
    simp [changed, V, D, dir, X, frac] <;> field_simp <;> ring

/-- The frame coefficients at V,U,A,D are negated to restore the signed rows. -/
def row (r : Fin 6 → ℝ) (h : Fin 6 → ℝ) : ℝ :=
  -r 0*h 0 - r 1*h 1 + r 2*h 2 + r 3*h 3 - r 4*h 4 - r 5*h 5

def kernel (f : Fin 6 → ℝ × ℝ) (h : Fin 6 → ℝ) : Prop :=
  row (fun i => (f i).1) h = 0 ∧ row (fun i => (f i).2) h = 0

theorem row_equations (p b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)
    (v w : Point) (h : Fin 6 → ℝ) :
    row (fun i => (changed p b d v w i).1) h = (frame p h v - h 0)/b ∧
    row (fun i => (changed p b d v w i).2) h = (frame p h w - h 5)/d := by
  simp only [row, changed, frame]
  constructor <;> field_simp <;> ring

theorem kernel_iff_frame (p b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)
    (v w : Point) (h : Fin 6 → ℝ) :
    kernel (changed p b d v w) h ↔ frame p h v = h 0 ∧ frame p h w = h 5 := by
  obtain ⟨r,u⟩ := row_equations p b d hb hd v w h
  simp only [kernel, r, u, div_eq_zero_iff, hb, hd, or_false, sub_eq_zero]

def form (c s x y : ℝ) (q : Point) := c + s*q.1 + x*q.2.1 + y*q.2.2

/-- No rank assumption on the image of the frame is needed. -/
theorem kernel_iff_affine (p b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)
    (v w : Point) (h : Fin 6 → ℝ) :
    kernel (changed p b d v w) h ↔
      ∃ c s x y : ℝ, ∀ i, form c s x y (vertex p v w i) = h i := by
  rw [kernel_iff_frame p b d hb hd]
  constructor
  · rintro ⟨a,z⟩
    refine ⟨(h 4 + h 1)/2, (1-p)*h 3 + p*h 2 - (h 4 + h 1)/2,
        h 2 - h 3, (h 4 - h 1)/2, ?_⟩
    intro i
    fin_cases i <;> simp [form,vertex]
    · rw [← a]; unfold frame; ring
    · ring
    · ring
    · ring
    · ring
    · rw [← z]; unfold frame; ring
  · rintro ⟨c,s,x,y,r⟩
    simp only [frame, ← r, vertex, form]
    constructor <;> ring

/-! ## Uniform stability under changes to the two triples -/

open Filter Topology

theorem Sectors.stable {α : Type*} [TopologicalSpace α] {a : α}
    {F : α → Fin 6 → ℝ × ℝ} (ha : Sectors (F a))
    (hc : ∀ i, ContinuousAt (fun t => F t i) a)
    (hv : ∀ t, (F t 0).2 = 0) (hd : ∀ t, (F t 5).1 = 0) :
    ∀ᶠ t in 𝓝 a, Sectors (F t) := by
  have x (i : Fin 6) : ContinuousAt (fun t => (F t i).1) a := (hc i).fst
  have y (i : Fin 6) : ContinuousAt (fun t => (F t i).2) a := (hc i).snd
  have c (r : ℝ) : ContinuousAt (fun _ : α => r) a := continuousAt_const
  filter_upwards [(c 0).eventually_lt (x 0) ha.Vx, (c 0).eventually_lt (y 1) ha.Uy,
    ((c 3).mul (y 1)).eventually_lt (x 1) ha.U,
    (x 2).eventually_lt ((c 3).mul (y 2)) ha.Zlo, (y 2).eventually_lt (x 2) ha.Zhi,
    (x 3).eventually_lt (y 3) ha.Wlo, (y 3).eventually_lt ((c 3).mul (x 3)) ha.Whi,
    (c 0).eventually_lt (x 4) ha.Ax, ((c 3).mul (x 4)).eventually_lt (y 4) ha.A,
    (c 0).eventually_lt (y 5) ha.Dy] with t vx uy u zl zh wl wh ax a dy
  exact ⟨vx,hv t,uy,u,zl,zh,wl,wh,ax,a,hd t,dy⟩

/-- e is an independent additive change to the two triples, not a change in
the nominal station factors used to normalize the rows. -/
def moved (p μ κ : ℝ) (q : ℝ × ℝ) (e : Point × Point) :=
  changed p q.1 q.2 (V μ κ q.1 + e.1) (D μ κ q.2 + e.2)

theorem moved_continuous {p μ κ : ℝ} {a : (ℝ × ℝ) × (Point × Point)}
    (hb : 0 < a.1.1) (hd : 0 < a.1.2) (i : Fin 6) :
    ContinuousAt (fun t : (ℝ × ℝ) × (Point × Point) => moved p μ κ t.1 t.2 i) a := by
  have b : a.1.1 ≠ 0 := hb.ne'
  have d : a.1.2 ≠ 0 := hd.ne'
  have b' : 2 * a.1.1 ≠ 0 := mul_ne_zero (by norm_num) b
  have d' : 2 * a.1.2 ≠ 0 := mul_ne_zero (by norm_num) d
  fin_cases i <;> simp [moved, changed, V, D, ξ] <;> fun_prop (disch := first | assumption | norm_num)

theorem uniform_stability {p μ κ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (stations : ∀ q ∈ K, 1 < q.1 ∧ 1 < q.2 ∧ 4*κ < frac q.1 ∧ 4*κ < frac q.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ∀ e : Point × Point, dist e 0 < ε →
      Sectors (moved p μ κ q e) := by
  let N : Set ((ℝ × ℝ) × (Point × Point)) :=
    {t | 0 < t.1.1 ∧ 0 < t.1.2 ∧ Sectors (moved p μ κ t.1 t.2)}
  have hopen : IsOpen N := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    rcases ha with ⟨b,d,s⟩
    have cb : ContinuousAt (fun t => t.1.1) a := by fun_prop
    have cd : ContinuousAt (fun t => t.1.2) a := by fun_prop
    have c0 : ContinuousAt (fun _ => (0:ℝ)) a := continuousAt_const
    have h := Sectors.stable (F := fun t => moved p μ κ t.1 t.2) (a := a) s
      (moved_continuous b d) (fun _ => rfl) (fun _ => rfl)
    exact (c0.eventually_lt cb b).and ((c0.eventually_lt cd d).and h)
  have hsub : K ×ˢ ({0} : Set (Point × Point)) ⊆ N := by
    rintro ⟨q,e⟩ ⟨hq, he⟩
    change e = 0 at he
    subst e
    obtain ⟨hb,hd,hkb,hkd⟩ := stations q hq
    have b : 0 < q.1 := by linarith
    have d : 0 < q.2 := by linarith
    refine ⟨b,d,?_⟩
    change Sectors (moved p μ κ q 0)
    simp only [moved, Prod.fst_zero, Prod.snd_zero, add_zero, changed_nominal _ _ _ _ _ b.ne' d.ne']
    exact sectors hp hp' hm hmp hm' hk hb hd hkb hkd
  obtain ⟨U,E,_,oE,sU,sE,inc⟩ := generalized_tube_lemma hK isCompact_singleton hopen hsub
  have member : (0 : Point × Point) ∈ E := sE (by simp)
  obtain ⟨ε,pos,w⟩ := Metric.eventually_nhds_iff.mp (oE.eventually_mem member)
  exact ⟨ε,pos,fun q hq e he => (inc (a := (q,e)) ⟨sU hq,w he⟩).2.2⟩


/-! ## Four-point independence -/

/-- Restore the signs of the physical columns. -/
def orient (i : Fin 6) : ℝ := if i = 2 ∨ i = 3 then 1 else -1

theorem orient_ne (i : Fin 6) : orient i ≠ 0 := by
  unfold orient
  split <;> norm_num

theorem row_sum (r h : Fin 6 → ℝ) :
    row r h = ∑ i, h i * (orient i * r i) := by
  simp [Fin.sum_univ_succ, row, orient]
  ring

theorem row_pair {i j : Fin 6} (hij : i ≠ j) {h : Fin 6 → ℝ}
    (hs : ∀ k, k ≠ i → k ≠ j → h k = 0) (r : Fin 6 → ℝ) :
    row r h = (h i * orient i) * r i + (h j * orient j) * r j := by
  rw [row_sum, mul_assoc, mul_assoc (h j), ← Finset.sum_pair
    (f := fun k => h k * (orient k * r k)) hij]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [hs k hk.1 hk.2, zero_mul]

/-- A height satisfying both equations and supported on at most two labels vanishes. -/
theorem Sectors.kernel_pair {f : Fin 6 → ℝ × ℝ} (h : Sectors f)
    {c : Fin 6 → ℝ} (hk : kernel f c) {i j : Fin 6} (hij : i < j)
    (hs : ∀ k, k ≠ i → k ≠ j → c k = 0) : ∀ k, c k = 0 := by
  have nd := (sub_pos.mpr (h.det i j hij)).ne'
  obtain ⟨r,b⟩ := hk
  rw [row_pair hij.ne hs] at r b
  have ei : c i * orient i * ((f i).1 * (f j).2 - (f i).2 * (f j).1) = 0 := by
    linarith only [congrArg (fun z => z * (f j).2) r, congrArg (fun z => z * (f j).1) b]
  have ej : c j * orient j * ((f i).1 * (f j).2 - (f i).2 * (f j).1) = 0 := by
    linarith only [congrArg (fun z => z * (f i).2) r, congrArg (fun z => z * (f i).1) b]
  intro k
  by_cases hi : k = i
  · exact hi.symm ▸ (mul_eq_zero.mp ((mul_eq_zero.mp ei).resolve_right nd)).resolve_right (orient_ne i)
  by_cases hj : k = j
  · exact hj.symm ▸ (mul_eq_zero.mp ((mul_eq_zero.mp ej).resolve_right nd)).resolve_right (orient_ne j)
  exact hs k hi hj

/-- No nonzero affine equation can vanish on four of the model vertices,
including the allowed perturbations of the two hits. -/
theorem no_four_coplanar {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) {i j : Fin 6} (hij : i < j)
    {c s x y : ℝ} (hz : ∀ k, k ≠ i → k ≠ j → form c s x y (vertex p v w k) = 0) :
    c = 0 ∧ s = 0 ∧ x = 0 ∧ y = 0 := by
  have ker : kernel (changed p b d v w) (fun k => form c s x y (vertex p v w k)) :=
    (kernel_iff_affine p b d hb hd v w _).mpr ⟨c,s,x,y,fun _ => rfl⟩
  have all := sec.kernel_pair ker hij hz
  have hu := all 1
  have hZ := all 2
  have hW := all 3
  have ha := all 4
  simp [form,vertex] at hu hZ hW ha
  have cx : x = 0 := by linarith
  rw [cx] at hW
  exact ⟨by linarith, by linarith, cx, by linarith⟩

end Tame.Model
