module

public import Tame.Statement
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section
namespace Tame.Curvature
open InnerProductGeometry Real
open scoped NNReal
noncomputable section
abbrev Form := Space →ₗ[ℝ] ℝ

lemma splitAngle {v w r : Space} {a b h : ℝ} (ha : 0≤a) (hb : 0≤b) (hh : 0<h)
    (hr : r≠0) (e : h • r = a • v + b • w) :
    angle v w = angle v r + angle r w := by
  apply angle_eq_angle_add_add_angle_add_of_mem_span hr
  have mem : (⟨h,hh.le⟩ : ℝ≥0) • r ∈ Submodule.span ℝ≥0 {v,w} :=
    Submodule.mem_span_pair.mpr ⟨⟨a,ha⟩,⟨b,hb⟩,e.symm⟩
  let h' : ℝ≥0 := ⟨h,hh.le⟩
  have nz : h' ≠ 0 := fun eq => hh.ne' (congrArg (fun t : ℝ≥0 => (t:ℝ)) eq)
  exact (Submodule.smul_mem_iff (Submodule.span ℝ≥0 {v,w}) nz).mp mem

lemma roundChain {r i j k : Space} {a b c h : ℝ} (a0 : 0<a) (b0 : 0<b)
    (c0 : 0<c) (h0 : 0<h) (rel : h • (-r) = a • i + b • j + c • k)
    (F G : Form) (fi : F i=0) (fj : F j=0) (fk : F k ≠ 0)
    (gi : G i=0) (gj : G j ≠ 0) (iz : i≠0) :
    2*π < angle r i + angle i j + angle j k + angle k r := by
  let m := a • i + b • j
  have fm : F m = 0 := by simp [m,fi,fj]
  have gm : G m ≠ 0 := by simp [m,gi,b0.ne',gj,smul_eq_mul]
  have mz : m ≠ 0 := by intro z; exact gm (by rw [z,map_zero])
  have fr : F r ≠ 0 := by
    intro z
    have e := congrArg F rel
    simp [fi,fj,z,c0.ne',fk,smul_eq_mul] at e
  have rz : r≠0 := by intro z; exact fr (by rw [z,map_zero])
  have split1 := splitAngle a0.le b0.le zero_lt_one mz (by rw [one_smul] : (1:ℝ) • m = a • i + b • j)
  have split2 := splitAngle zero_le_one c0.le h0 (neg_ne_zero.mpr rz)
    (by simpa only [one_smul] using rel : h • (-r) = (1:ℝ) • m + c • k)
  have strict : angle r m < angle r i + angle i m := by
    refine (angle_le_angle_add_angle _ _ _).lt_of_ne ?_
    intro eq
    rcases (angle_eq_angle_add_angle_iff iz).mp eq with pi|mem
    · obtain ⟨_,l,hl,eq⟩ := angle_eq_pi_iff.mp pi
      apply (mul_ne_zero hl.ne fr)
      simpa [eq,smul_eq_mul] using fm
    obtain ⟨l,n,e⟩ := Submodule.mem_span_pair.mp mem
    have f := congrArg F e
    simp only [map_add,NNReal.smul_def,map_smul,smul_eq_mul,fm,fi,mul_zero,add_zero] at f
    have l0 : (l:ℝ)=0 := (mul_eq_zero.mp f).resolve_right fr
    have g := congrArg G e
    simp only [map_add,NNReal.smul_def,map_smul,smul_eq_mul,gi,l0,zero_mul,zero_add] at g
    have n0 : (n:ℝ)=0 := (mul_eq_zero.mp g).resolve_right gm
    apply iz
    simpa [NNReal.smul_def,l0,n0] using e.symm
  have weak := angle_le_angle_add_angle m j k
  rw [angle_neg_right,angle_neg_left,angle_comm m r,angle_comm r k] at split2
  linarith
end
end Tame.Curvature
