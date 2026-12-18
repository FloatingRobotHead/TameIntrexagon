module

public import Shape

@[expose] public section

/-!
# Two rays with level-dependent model parameters

The model shape and the error at the current station are both evaluated
at the current path level. The annulus seam keeps that level fixed.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem vary_cont (f : Schedule D.τ) {L : Time → PairLevel} (cl : Continuous L) (i : Bool) :
    Continuous (fun x : (Time × FrameBase D.τ) × ℝ =>
      let q := f.q (L x.1.1)
      pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L x.1.1)) i x.1.2 x.2) := by
  have a : Continuous (fun x : FrameBase D.τ => first K x.1) :=
    K.continuous.comp continuous_fst.fst.subtype_val
  have u : Continuous (fun x : FrameBase D.τ => travel K (x.1,offset D.hw D.hs x false)) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add (gap_continuous D.w false))
  have b : Continuous (fun x : FrameBase D.τ => second K x.1) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val)
  have z : Continuous (fun x : FrameBase D.τ => tip K x.1 (offset D.hw D.hs x true)) :=
    K.continuous.comp ((continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val).add
      (gap_continuous D.w true))
  have d : Continuous (fun x : FrameBase D.τ => direction K x.1) :=
    ((b.sub a).norm.inv₀ fun x => norm_ne_zero_iff.mpr (secant_nonzero K D.ht x.1)).smul (b.sub a)
  have ck : Continuous (fun l => leanU (f.q l).κ i) := by
    cases i
    · exact continuous_const.sub f.ck.subtype_val
    · exact f.ck.subtype_val
  have level : Continuous (fun x : (Time × FrameBase D.τ) × ℝ => L x.1.1) :=
    cl.comp continuous_fst.fst
  exact change_cont D.hc D.η (a.comp continuous_fst.snd) (u.comp continuous_fst.snd)
    (b.comp continuous_fst.snd) (z.comp continuous_fst.snd) (d.comp continuous_fst.snd)
    (ck.comp level) continuous_const continuous_snd (f.cp.comp level) (f.cm.comp level)
    ((f.cont i).comp (level.prodMk (continuous_fst.snd.prodMk continuous_snd)))

theorem vary_periodic (f : Schedule D.τ) (L : Time → PairLevel) (i : Bool)
    (u : Time) (d : Icc D.τ (1-D.τ)) (b : Bool → Time) :
    let q := f.q (L u)
    pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L u)) i (topEdge d,b) =
      pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L u)) i (bottom d,b) :=
  pair_periodic K D.hw D.hs _ _ _ _ D.c D.η (f.seam (L u)) i d b

end
end Tame.Ray.Box.ConeTest
