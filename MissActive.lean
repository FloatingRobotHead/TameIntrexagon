module

public import Nominal
public import PathRelation
public import HitDefs

@[expose] public section

/-! Model displacements are chosen over the four physical vertices.
The perturbation has the prescribed bound on the whole station interval,
is seam compatible, and is never applied to the knot. -/
namespace Tame.Ray.Box
open Set Topology Split Model
noncomputable section
variable (K : Knot) {τ w c ν : ℝ}

def pathHit (w c p μ : ℝ) (κ : Time) (i : Bool)
    (E : FrameBase τ → ℝ → Point) (P : Set Space) : Set (FrameBase τ) :=
  {x | ∃ r ∈ Icc 0 (lastStation K),
    evalFrame (vertices K w x) p (nominal c μ κ i (vertices K w x) r + E x r) ∈ K.activeImage P}

theorem pathHit_closed (w : ℝ) (hc : 0 < c) (p μ : ℝ) (κ : Time) (i : Bool)
    {E : FrameBase τ → ℝ → Point} (ce : Continuous E.uncurry) (P : Set Space) :
    IsClosed (pathHit K w c p μ κ i E P) := by
  let J := Icc (0:ℝ) (lastStation K)
  let v := vertices K (τ := τ) w
  let U (z : FrameBase τ × J) :=
    evalFrame (v z.1) p (nominal c μ κ i (v z.1) z.2.val + E z.1 z.2.val)
  have cv : Continuous (fun z : FrameBase τ × J => v z.1) :=
    (vertices_continuous K w).comp continuous_fst
  have cr : Continuous (fun z : FrameBase τ × J => z.2.val) := continuous_snd.subtype_val
  have n := (continuous_nominal hc μ κ i).comp (cv.prodMk cr)
  have e : Continuous (fun z : FrameBase τ × J => E z.1 z.2.val) :=
    ce.comp (continuous_fst.prodMk cr)
  have cq : Continuous (fun z : FrameBase τ × J =>
      nominal c μ κ i (v z.1) z.2.val + E z.1 z.2.val) := n.add e
  have cu : Continuous U := continuous_evalFrame_at p cv cq
  have eq : pathHit K w c p μ κ i E P = Prod.fst '' (U ⁻¹' K.activeImage P) := by
    ext x
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨(x,⟨r,hr⟩),h,rfl⟩
    rintro ⟨⟨x,r⟩,h,rfl⟩
    exact ⟨_,r.property,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ((K.activeImage_compact P).isClosed.preimage cu)

theorem pathHit_possible (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hν : 0 < ν) (hc : 0 < c) (p μ : ℝ) (κ : Time) (i : Bool) :
    MissPossible (τ := τ) K hw hs ν (pathHit K w c p μ κ i) := by
  intro D count small
  let b (v : Frame) (t : Time) := nominal c μ κ i v (t.val * lastStation K)
  have cb : Continuous b.uncurry := by
    have hh := (continuous_nominal hc μ κ i).comp
      (show Continuous (fun z : Frame × Time => (z.1,z.2.val * lastStation K)) from
        continuous_fst.prodMk (continuous_snd.subtype_val.mul continuous_const))
    exact hh
  obtain ⟨e,se,be,off⟩ := miss_paths K ht hw hs p cb hν D count small
  let E (x : FrameBase τ) (r : ℝ) := e x (rescale K r)
  have ce : Continuous E.uncurry := continuous_eval.comp
    ((e.continuous.comp continuous_fst).prodMk ((continuous_rescale K).comp continuous_snd))
  refine ⟨E,ce,?_,fun x r _ => be x _,fun P _ => pathHit_closed K w hc p μ κ i ce P,?_⟩
  · intro d u
    funext r
    unfold E
    rw [se]
  rintro a ha x hx ⟨r,hr,hit⟩
  apply off a ha x hx (rescale K r)
  change evalFrame (vertices K w x) p
    (nominal c μ κ i (vertices K w x) ((rescale K r).val * lastStation K) + E x r) ∈ _
  rw [rescale_spec K hr]
  exact hit

end
end Tame.Ray.Box
