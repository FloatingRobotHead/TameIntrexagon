module
public import VertexLink

/-!
# Projection on a closed vertex star

Contract two points to the vertex. Equal projections give equal projected
paths, so local injectivity along the paths gives equality in the star.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal unitInterval
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

def starTip (v : D.V) : H.B.X :=
  D.e ⟨fun i => if i = v then 1 else 0, by
    obtain ⟨p,hp⟩ := D.vertices v
    apply D.K.face _ p.property
    · intro i
      split <;> norm_num
    · simp
    · intro i hi
      exact if_neg fun eq : i = v => hp.ne' (eq ▸ hi)⟩

@[simp] theorem starTip_coord (v i : D.V) :
    (D.e.symm (D.starTip v)).val i = if i = v then 1 else 0 := by
  simp [starTip]

def starRay (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) : H.B.X :=
  D.e ⟨fun i => (1 - t.val) * (if i = v then 1 else 0) + t.val * (D.e.symm x).val i, by
    obtain ⟨y,hy,sub⟩ := h
    apply D.K.face _ (D.e.symm y).property
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (by split <;> norm_num))
        (mul_nonneg t.property.1 (D.K.nonneg _ (D.e.symm x).property i))
    · simp only [Finset.sum_add_distrib,← Finset.mul_sum,D.K.total _ (D.e.symm x).property]
      simp
    · intro i hi
      have ne : i ≠ v := fun eq => (D.in_star_iff y v).mp hy (eq ▸ hi)
      have zero : (D.e.symm x).val i = 0 :=
        by_contra fun n => (D.in_star_iff y i).mp (sub i ((D.in_star_iff x i).mpr n)) hi
      simp [ne,zero]⟩

theorem starRay_coord (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) (i : D.V) :
    (D.e.symm (D.starRay v x h t)).val i =
      (1 - t.val) * (if i = v then 1 else 0) + t.val * (D.e.symm x).val i := by
  simp only [starRay,D.e.symm_apply_apply]

@[simp] theorem starRay_zero (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    D.starRay v x h 0 = D.starTip v := by
  apply D.e.symm.injective
  ext i
  simp [starRay_coord]

@[simp] theorem starRay_one (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    D.starRay v x h 1 = x := by
  apply D.e.symm.injective
  ext i
  simp [starRay_coord]

theorem continuous_starRay (v : D.V) {Y : Type*} [TopologicalSpace Y]
    {x : Y → H.B.X} {t : Y → I} (cx : Continuous x) (ct : Continuous t)
    (h : ∀ y, x y ∈ D.closedStar v) :
    Continuous (fun y => D.starRay v (x y) (h y) (t y)) := by
  unfold starRay
  apply D.e.continuous.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_const.sub ct.subtype_val).mul continuous_const).add
    (ct.subtype_val.mul ((continuous_apply i).comp (D.e.symm.continuous.comp cx).subtype_val))

theorem starRay_continuous (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    Continuous (D.starRay v x h) :=
  D.continuous_starRay v (continuous_const (y := x)) continuous_id (fun _ => h)

variable {m : ℤ}

theorem starRay_projection (cf : Continuous F) (ad : P.Adapted m)
    (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) :
    P.e (H.r.q (D.starRay v x h t)) =
      (1 - t.val) • P.e (H.r.q (D.starTip v)) + t.val • P.e (H.r.q x) := by
  obtain ⟨w,aff⟩ := (D.project_cells cf ad).1
  have proj (a : H.B.X) : P.e (H.r.q a) = ∑ i, (D.e.symm a).val i • w i := by
    simpa only [D.e.apply_symm_apply] using aff (D.e.symm a)
  simp only [proj,starRay_coord,starTip_coord,add_smul,mul_smul,Finset.sum_add_distrib,
    Finset.smul_sum]

theorem closedStar_inj (cf : Continuous F) (ad : P.Adapted m) (v : D.V) :
    InjOn (P.e ∘ H.r.q) (D.closedStar v) := by
  intro x hx y hy eq
  have loc : IsLocallyInjective (P.e ∘ H.r.q) :=
    (H.last.locally_injective H.r).comp_left P.emb.injective
  change P.e (H.r.q x) = P.e (H.r.q y) at eq
  have endpoint := Position.local_unique loc (D.starRay_continuous v x hx)
    (D.starRay_continuous v y hy)
    (by intro t; simp only [comp_apply,D.starRay_projection cf ad,eq]) (by simp)
  simpa only [starRay_one] using endpoint

end
end WeakSakuma.Presentation.Rise.Triangulation
end
