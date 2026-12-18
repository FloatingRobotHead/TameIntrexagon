module
public import SweepBase
public import PLThree

/-!
# Slicing a polyhedral map into successive affine trapezoids

Collect the finitely many halfplanes defining the domains of the
map. A nonvertical bounding line gives a level y as a function of x.
Insert vertical cuts at changes in the order of the levels and at the
zeros of the halfplane equations restricted to the levels. Between
cuts, successive levels in the order at the midpoint bound a trapezoid.

A single interior sample selects a polyhedral domain. Each halfplane
containing this sample contains all four corners, so the entire
trapezoid lies in the selected domain.
-/
@[expose] public section
namespace WeakSakuma
open Set Relation
noncomputable section

namespace Slice

/-- A finite set of ordered breakpoints. Equal values need no step. -/
theorem subdivide {α β : Type} (eval : α → ℝ) (out : α → β) (P : α → Prop)
    {step : β → β → Prop} {S : Set α} (fin : S.Finite)
    (valid : ∀ x ∈ S, P x) {a b : α} (ha : P a) (hb : P b) (ord : eval a < eval b)
    (piece : ∀ x y, P x → P y → eval a ≤ eval x → eval x < eval y → eval y ≤ eval b →
      (∀ z ∈ S, ¬ (eval x < eval z ∧ eval z < eval y)) → step (out x) (out y)) :
    ReflTransGen step (out a) (out b) := by
  induction S,fin using Set.Finite.induction_on generalizing a b with
  | empty => exact .single (piece a b ha hb le_rfl ord le_rfl (by simp))
  | @insert c S _ _ ih =>
    have hc := valid _ (mem_insert _ _)
    have hs : ∀ z ∈ S, P z := fun z hz => valid z (mem_insert_of_mem _ hz)
    by_cases inner : eval a < eval c ∧ eval c < eval b
    · apply ReflTransGen.trans (b := out c)
      · apply ih hs ha hc inner.1
        intro x y hx hy l m r gap
        apply piece x y hx hy l m (r.trans inner.2.le)
        rintro z (rfl|h)
        · exact fun bad => bad.2.not_ge r
        exact gap z h
      · apply ih hs hc hb inner.2
        intro x y hx hy l m r gap
        apply piece x y hx hy (inner.1.le.trans l) m r
        rintro z (rfl|h)
        · exact fun bad => bad.1.not_ge l
        exact gap z h
    apply ih hs ha hb ord
    intro x y hx hy l m r gap
    apply piece x y hx hy l m r
    rintro z (rfl|h)
    · exact fun bad => inner ⟨l.trans_lt bad.1,bad.2.trans_le r⟩
    exact gap z h

def test (h : R3) (p : Plane) := h.1 + h.2.1 * p.1 + h.2.2 * p.2

theorem halfplanes {R : Set Plane} (p : PolyhedralOn univ R) :
    ∃ H : Set R3, H.Finite ∧ ∀ x, x ∈ R ↔ ∀ h ∈ H, test h x ≤ 0 := by
  obtain ⟨ι,_,c,a,b,rfl⟩ := p
  refine ⟨range (fun i => (c i,a i,b i)),finite_range _,fun x => ?_⟩
  simp [test]

/-- All sample tests needed to choose a single affine formula. -/
def Controls (d : Plane → R3) (H : Set R3) :=
  ∀ x ∈ slab, ∃ R : Set Plane, Convex ℝ R ∧
    (∀ y, (∀ h ∈ H, test h x ≤ 0 → test h y ≤ 0) → y ∈ R) ∧
    ∃ c i j : R3, ∀ p ∈ R, d p = c + p.1 • i + p.2 • j

theorem controls {d : Plane → R3} (hd : PolyhedralMap d) :
    ∃ H : Set R3, H.Finite ∧ Controls d H := by
  obtain ⟨ι,_,R,c,a,b,cov,cell⟩ := hd
  choose H fin dom using fun i => halfplanes (cell i).2.1
  refine ⟨⋃ i, H i,finite_iUnion fin,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := cov x hx
  refine ⟨R i,(cell i).2.2.1,?_,c i,a i,b i,(cell i).2.2.2.2⟩
  exact fun y h => (dom i y).mpr fun z hz =>
    h z (mem_iUnion.mpr ⟨i,hz⟩) ((dom i x).mp hi z hz)

def val (L : Plane) (x : ℝ) := L.1 + L.2 * x
def zero (L : Plane) : ℝ := -L.1 / L.2
def height (h : R3) : Plane := (-h.1 / h.2.2,-h.2.1 / h.2.2)
def side (h : R3) (L : Plane) : Plane :=
  (h.1 + h.2.2 * L.1, h.2.1 + h.2.2 * L.2)
def pair (u v : ℝ) (L : Plane) : Plane := (val L u,val L v)

theorem side_val (h : R3) (L : Plane) (x : ℝ) :
    val (side h L) x = test h (x,val L x) := by
  simp only [val,side,test]
  ring

theorem sub_val (L M : Plane) (x : ℝ) : val (L-M) x = val L x - val M x := by
  simp only [val,Prod.fst_sub,Prod.snd_sub]
  ring

theorem height_val (h : R3) (x : ℝ) :
    val (height h) x = -(h.1 + h.2.1 * x) / h.2.2 := by
  simp only [val,height,div_eq_mul_inv]
  ring

theorem stable_sign {u x v : ℝ} {L : Plane} (lo : u < x) (hi : x < v)
    (avoid : ¬ (u < zero L ∧ zero L < v)) (sign : val L x ≤ 0) :
    val L u ≤ 0 ∧ val L v ≤ 0 := by
  unfold zero at avoid
  unfold val at sign ⊢
  rcases lt_trichotomy L.2 0 with h|h|h
  · refine ⟨?_,by nlinarith⟩
    by_contra! bad
    exact avoid ⟨(lt_div_iff_of_neg h).mpr (by nlinarith),
      (div_lt_iff_of_neg h).mpr (by nlinarith)⟩
  · simp only [h,zero_mul,add_zero] at sign ⊢
    exact ⟨sign,sign⟩
  refine ⟨by nlinarith,?_⟩
  by_contra! bad
  exact avoid ⟨(lt_div_iff₀ h).mpr (by nlinarith),
    (div_lt_iff₀ h).mpr (by nlinarith)⟩

theorem height_sign {x L M y : ℝ} {h : R3} (lo : L < y) (hi : y < M)
    (avoid : ¬ (L < val (height h) x ∧ val (height h) x < M))
    (sign : test h (x,y) ≤ 0) : test h (x,L) ≤ 0 ∧ test h (x,M) ≤ 0 := by
  rw [height_val] at avoid
  simp only [test] at sign ⊢
  rcases lt_trichotomy h.2.2 0 with s|s|s
  · refine ⟨?_,by nlinarith⟩
    by_contra! bad
    exact avoid ⟨(lt_div_iff_of_neg s).mpr (by nlinarith),
      (div_lt_iff_of_neg s).mpr (by nlinarith)⟩
  · simp only [s,zero_mul,add_zero] at sign ⊢
    exact ⟨sign,sign⟩
  refine ⟨by nlinarith,?_⟩
  by_contra! bad
  exact avoid ⟨(lt_div_iff₀ s).mpr (by nlinarith),
    (div_lt_iff₀ s).mpr (by nlinarith)⟩

def levels (H : Set R3) (b t : ℝ) : Set Plane :=
  insert (b,0) (insert (t,0) (height '' H))

theorem finite_levels {H : Set R3} (h : H.Finite) (b t : ℝ) : (levels H b t).Finite :=
  ((h.image height).insert _).insert _

def cuts (H : Set R3) (S : Set Plane) : Set ℝ :=
  (fun z : Plane × Plane => zero (z.1-z.2)) '' (S ×ˢ S) ∪
    (fun z : R3 × Plane => zero (side z.1 z.2)) '' (H ×ˢ S)

theorem finite_cuts {H : Set R3} {S : Set Plane} (h : H.Finite) (s : S.Finite) :
    (cuts H S).Finite :=
  ((s.prod s).image _).union ((h.prod s).image _)

variable {u x v b t : ℝ} {L M : Plane} {H : Set R3}

def Uncut (H : Set R3) (b t u v : ℝ) :=
  ∀ z ∈ cuts H (levels H b t), ¬ (u < z ∧ z < v)

theorem Uncut.order (free : Uncut H b t u v) (lo : u < x) (hi : x < v)
    (a : L ∈ levels H b t) (c : M ∈ levels H b t) (h : val L x ≤ val M x) :
    val L u ≤ val M u ∧ val L v ≤ val M v := by
  have bad : zero (L-M) ∈ cuts H (levels H b t) :=
    .inl ⟨(L,M),⟨a,c⟩,rfl⟩
  have s := stable_sign lo hi (free _ bad) (show val (L-M) x ≤ 0 by
    rw [sub_val]; exact sub_nonpos.mpr h)
  simpa only [sub_val,sub_nonpos] using s

theorem Uncut.sign (free : Uncut H b t u v) (lo : u < x) (hi : x < v)
    (a : L ∈ levels H b t) {h : R3} (hh : h ∈ H) (s : test h (x,val L x) ≤ 0) :
    test h (u,val L u) ≤ 0 ∧ test h (v,val L v) ≤ 0 := by
  have bad : zero (side h L) ∈ cuts H (levels H b t) := .inr ⟨(h,L),⟨hh,a⟩,rfl⟩
  rw [← side_val] at s
  simpa only [side_val] using stable_sign lo hi (free _ bad) s

/-- Consecutive levels at x force all four corners into the affine
patch selected by any intermediate value. -/
theorem Uncut.cell {d : Plane → R3} (ctl : Controls d H)
    (free : Uncut H b t u v) (lo : u < x) (hi : x < v)
    (xx : -1 ≤ x ∧ x ≤ 1) (bb : -1 ≤ b) (tt : t ≤ 1)
    (a : L ∈ levels H b t) (c : M ∈ levels H b t)
    (low : b ≤ val L x) (lt : val L x < val M x) (high : val M x ≤ t)
    (gap : ∀ N ∈ levels H b t, ¬ (val L x < val N x ∧ val N x < val M x)) :
    CellStep d u v b t (pair u v L) (pair u v M) := by
  have base : (b,0) ∈ levels H b t := mem_insert _ _
  have roof : (t,0) ∈ levels H b t := .inr (mem_insert _ _)
  have e₁ : b ≤ val L u ∧ b ≤ val L v := by
    simpa only [val,zero_mul,add_zero] using free.order lo hi base a (by simpa [val] using low)
  have e₂ : val M u ≤ t ∧ val M v ≤ t := by
    simpa only [val,zero_mul,add_zero] using free.order lo hi c roof (by simpa [val] using high)
  have e := free.order lo hi a c lt.le
  refine ⟨e₁.1,e₁.2,e.1,e.2,e₂.1,e₂.2,?_⟩
  obtain ⟨y,ly,hy⟩ := exists_between lt
  have mid : (x,y) ∈ slab := by
    have yy : -1 ≤ y ∧ y ≤ 1 :=
      ⟨bb.trans (low.trans ly.le),hy.le.trans (high.trans tt)⟩
    simpa only [slab,mem_setOf_eq,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] using
      And.intro xx yy
  obtain ⟨R,conv,inc,c₀,i,j,rule⟩ := ctl (x,y) mid
  have all {h : R3} (hh : h ∈ H) (sg : test h (x,y) ≤ 0) :
      (test h (u,val L u) ≤ 0 ∧ test h (v,val L v) ≤ 0) ∧
      (test h (u,val M u) ≤ 0 ∧ test h (v,val M v) ≤ 0) := by
    have ha : height h ∈ levels H b t := .inr (.inr ⟨_,hh,rfl⟩)
    have both := height_sign ly hy (gap _ ha) sg
    exact ⟨free.sign lo hi a hh both.1,free.sign lo hi c hh both.2⟩
  have sub : ({(u,val M u),(u,val L u),(v,val L v),(v,val M v)} : Set Plane) ⊆ R := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨inc _ (fun _ k r => (all k r).2.1), inc _ (fun _ k r => (all k r).1.1),
      inc _ (fun _ k r => (all k r).1.2), inc _ (fun _ k r => (all k r).2.2)⟩
  exact ⟨c₀,i,j,fun p hp => rule _ (convexHull_min sub conv hp)⟩

theorem Uncut.chain {d : Plane → R3} (ctl : Controls d H) (fin : H.Finite)
    (free : Uncut H b t u v) (uv : u < v) (l : -1 ≤ u) (r : v ≤ 1)
    (bb : -1 ≤ b) (bt : b < t) (tt : t ≤ 1) :
    ReflTransGen (CellStep d u v b t) (b,b) (t,t) := by
  obtain ⟨x,lo,hi⟩ := exists_between uv
  have base : (b,0) ∈ levels H b t := mem_insert _ _
  have roof : (t,0) ∈ levels H b t := .inr (mem_insert _ _)
  have xx : -1 ≤ x ∧ x ≤ 1 := ⟨l.trans lo.le,hi.le.trans r⟩
  have ord : val (b,0) x < val (t,0) x := by simpa only [val,zero_mul,add_zero] using bt
  have result : ReflTransGen (CellStep d u v b t) (pair u v (b,0)) (pair u v (t,0)) := by
    apply subdivide (fun n => val n x) (pair u v) (fun n => n ∈ levels H b t)
      (finite_levels fin b t) (fun _ h => h) base roof ord
    intro L M a c low lt high gap
    apply free.cell ctl lo hi xx bb tt a c _ lt _ gap
    · simpa only [val,zero_mul,add_zero] using low
    · simpa only [val,zero_mul,add_zero] using high
  simpa [pair,val] using result

end Slice

open Slice in
/-- Finite decomposition of the rectangle into vertical strips. In
each strip a chain of trapezoids sweeps the full height. The affine
pieces need no given face-to-face triangulation. -/
theorem slices {d : Plane → R3} (hd : PolyhedralMap d) {l r b t : ℝ}
    (a : -1 ≤ l) (c : l < r) (e : r ≤ 1) (f : -1 ≤ b) (h : b < t) (k : t ≤ 1) :
    ReflTransGen (SlabStep d l r b t) l r := by
  obtain ⟨H,fin,ctl⟩ := controls hd
  apply subdivide id id (fun _ => True) (finite_cuts fin (finite_levels fin b t))
    (fun _ _ => trivial) trivial trivial c
  intro u v _ _ lo lt hi gap
  have free : Uncut H b t u v := gap
  exact ⟨lo,lt,hi,free.chain ctl fin lt (a.trans lo) (hi.trans e) f h k⟩

end
end WeakSakuma
end
