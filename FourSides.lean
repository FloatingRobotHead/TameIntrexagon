module
public import SweepBase
public import SmallMove

/-!
# Reducing a square to any strictly interior rectangle

Horizontal reflection turns the left side movement into a right side
movement. Interchanging the coordinates applies the two moves vertically.
The two changes of coordinates preserve both the polyhedral cover of the
closed square and injectivity on the whole square.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

def LeftSweep : Prop :=
  ∀ (d : Plane → R3), PolyhedralMap d → InjOn d slab → ∀ l r w b t : ℝ,
    -1 ≤ l → l < r → r < w → w ≤ 1 → -1 ≤ b → b < t → t ≤ 1 →
    AmbientIsotopic (d '' rectRim l w b t) (d '' rectRim r w b t)

namespace FourSides

/-- A coordinate change pulls back every closed halfplane, as well as
the vector-valued affine formula for each piece. -/
structure Change (e : Plane → Plane) : Prop where
  inv : Involutive e
  norm_eq : ∀ x, ‖e x‖ = ‖x‖
  tests : ∀ a b : ℝ, ∃ u v : ℝ, ∀ x, a * (e x).1 + b * (e x).2 = u * x.1 + v * x.2
  maps : ∀ a b : R3, ∃ u v : R3, ∀ x,
    (e x).1 • a + (e x).2 • b = x.1 • u + x.2 • v

variable {e : Plane → Plane} {d : Plane → R3}
theorem Change.into (g : Change e) : MapsTo e slab slab := by
  intro x hx
  change ‖e x‖ ≤ 1
  rwa [g.norm_eq]

theorem Change.inj (g : Change e) (h : InjOn d slab) : InjOn (d ∘ e) slab :=
  h.comp g.inv.injective.injOn g.into

theorem Change.pre (g : Change e) {S : Set Plane} (p : PolyhedralOn univ S) :
    PolyhedralOn slab (slab ∩ e ⁻¹' S) := by
  obtain ⟨ι,fi,c,a,b,rfl⟩ := p
  choose u v h using (fun i => g.tests (a i) (b i))
  refine ⟨ι,fi,c,u,v,?_⟩
  ext x
  simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,mem_univ,true_and,add_assoc,h]

theorem Change.poly (g : Change e) (p : PolyhedralMap d) : PolyhedralMap (d ∘ e) := by
  obtain ⟨ι,fi,R,c,a,b,cover,part⟩ := p
  choose u v h using (fun i => g.maps (a i) (b i))
  refine ⟨ι,fi,fun i => slab ∩ e ⁻¹' R i,c,u,v,?_,?_⟩
  · intro x hx
    obtain ⟨i,m⟩ := cover _ (g.into hx)
    exact ⟨i,hx,m⟩
  intro i
  have poly := g.pre (part i).2.1
  refine ⟨poly.subset,PolyhedralOn.square.trans poly,
    poly.convex (PolyhedralOn.square.convex convex_univ),poly.square_compact,?_⟩
  intro x hx
  rw [comp_apply,(part i).2.2.2.2 _ hx.2,add_assoc,h,add_assoc]

theorem Change.image (g : Change e) {S T : Set Plane} (h : ∀ x, x ∈ S ↔ e x ∈ T)
    (d : Plane → R3) : (d ∘ e) '' S = d '' T := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e x,(h x).mp hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨e x,(h _).mpr (by rwa [g.inv]),congrArg d (g.inv x)⟩

def flip (x : Plane) := (-x.1,x.2)
def swap (x : Plane) := (x.2,x.1)

theorem flip_change : Change flip where
  inv := fun x => by simp [flip]
  norm_eq := fun x => by simp [flip,Prod.norm_def]
  tests := fun a b => ⟨-a,b,fun x => by simp [flip]⟩
  maps := fun a b => ⟨-a,b,fun x => by simp [flip]⟩

theorem swap_change : Change swap where
  inv := fun x => rfl
  norm_eq := fun x => by simp [swap,Prod.norm_def,max_comm]
  tests := fun a b => ⟨b,a,fun x => add_comm _ _⟩
  maps := fun a b => ⟨b,a,fun x => add_comm _ _⟩

theorem flip_rim (d : Plane → R3) (l r b t : ℝ) :
    (d ∘ flip) '' rectRim l r b t = d '' rectRim (-r) (-l) b t := by
  apply flip_change.image
  intro x
  simp only [rectRim,mem_setOf_eq,flip,neg_le_neg_iff,neg_inj]
  tauto

theorem swap_rim (d : Plane → R3) (l r b t : ℝ) :
    (d ∘ swap) '' rectRim l r b t = d '' rectRim b t l r := by
  apply swap_change.image
  intro x
  simp only [rectRim,mem_setOf_eq,swap]
  tauto

theorem horizontal (sweep : LeftSweep)
    (p : PolyhedralMap d) (h : InjOn d slab)
    {l r b t : ℝ} (hl : -1 < l) (hlr : l < r) (hr : r < 1)
    (hb : -1 ≤ b) (hbt : b < t) (ht : t ≤ 1) :
    AmbientIsotopic (d '' rectRim (-1) 1 b t) (d '' rectRim l r b t) := by
  have a := sweep d p h (-1) l 1 b t le_rfl hl (hlr.trans hr) le_rfl hb hbt ht
  have z := sweep _ (flip_change.poly p) (flip_change.inj h) (-1) (-r) (-l) b t
    le_rfl (neg_lt_neg hr) (neg_lt_neg hlr) (by linarith) hb hbt ht
  rw [flip_rim,flip_rim,neg_neg,neg_neg,neg_neg] at z
  exact a.trans z

end FourSides

open FourSides

theorem four_sides (sweep : LeftSweep) {d : Plane → R3} (p : PolyhedralMap d)
    (h : InjOn d slab) {l r b t : ℝ} (hl : -1 < l) (hlr : l < r) (hr : r < 1)
    (hb : -1 < b) (hbt : b < t) (ht : t < 1) :
    AmbientIsotopic (d '' rectRim (-1) 1 (-1) 1) (d '' rectRim l r b t) := by
  have a := horizontal sweep p h hl hlr hr le_rfl (by norm_num : (-1:ℝ) < 1) le_rfl
  have z := horizontal sweep (swap_change.poly p) (swap_change.inj h) hb hbt ht hl.le hlr hr.le
  rw [swap_rim,swap_rim] at z
  exact a.trans z

theorem rim_rect : Set.range rim = rectRim (-1) 1 (-1) 1 := by
  ext x
  have eq : x ∈ range rim ↔ ‖x‖ = 1 := by
    constructor
    · rintro ⟨s,rfl⟩
      exact rim_norm s
    intro h
    have pos : 0 < ‖x‖ := by linarith
    exact ⟨angle x pos,by rw [rim_angle,h,inv_one,one_smul]⟩
  rw [eq,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [rectRim,mem_setOf_eq,abs_eq_max_neg]
  grind

end
end WeakSakuma
end
