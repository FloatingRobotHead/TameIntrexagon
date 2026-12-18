module

public import ArrayContact
public import ArmEndInside
public import SecantCriterion

@[expose] public section

/-!
# Three collinear contacts in a common section component

If both ends of the initial secant belong to one section interval, then
one of the two remaining quadrisecant contacts belongs to it as well.
The two remaining parameters are on opposite arcs, so this is independent
of the cut used to lift the component.
-/
namespace Tame.Ray.Box
open Set
variable {K : Knot} {H I : Set Space}

theorem SectionQuadrisecant.common (sq : SectionQuadrisecant K H I I)
    (closed : IsClosed H) (sec : SectionInterval K H I) : ¬ NoThreeOnLines I := by
  rintro no
  obtain ⟨e,q,f,g,u,v,eq,qf,fg,ge,hu,hv,_,x,y,he,hf,_⟩ := sq
  have eg := eq.trans (qf.trans fg)
  have ne := (knot_distinct K (eq.trans qf) (fg.trans ge)).symm
  have nz := sub_ne_zero.mpr ne
  have avoid (r : ℝ) (hr : 1 < r) : K.curve e + r • (K.curve f - K.curve e) ∉ I := by
    intro mem
    have rp := zero_lt_one.trans hr
    let b := 1/r
    have bp : 0 < b := div_pos one_pos rp
    have bl : b < 1 := (div_lt_one rp).mpr (by simpa using hr)
    have different : K.curve e ≠ K.curve e + r • (K.curve f - K.curve e) :=
      fun same => (smul_ne_zero rp.ne' nz) (add_left_cancel ((add_zero _).trans same).symm)
    apply no _ he _ mem different (1-b) b (sub_pos.mpr bl) bp (sub_add_cancel _ _)
    rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,smul_smul,
      show b*r = 1 from div_mul_cancel₀ 1 rp.ne',one_smul,add_comm,sub_add_cancel]
    exact hf
  have off : K.curve g ∉ I := by rw [y]; exact avoid _ hv
  have mem : K.curve (q+1) ∈ I := by
    apply sec.in_turn closed off (s := e+1) (y := f+1)
      (by rw [K.periodic]; exact he) (by rw [K.periodic]; exact hf)
      ⟨ge,add_lt_add_left eg 1⟩ ⟨by linarith only [ge,eq,qf],add_lt_add_left fg 1⟩
    exact mem_uIcc.mpr (.inl ⟨add_le_add_left eq.le 1,add_le_add_left qf.le 1⟩)
  rw [K.periodic,x] at mem
  exact avoid _ hu mem

end Tame.Ray.Box
