module
public import NormalDir
public import ArrRayInj

/-!
# Every allowed transverse direction occurs on the normalized edge link

Lift a short transverse ray to the arrangement. Compactness of the faces
opposite the edge vertices ensures both edge coordinates stay positive.
Deleting those two coordinates and normalizing then gives a point of the link.
-/

@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Filter Function Frontier
noncomputable section

variable {J : Type} [Fintype J] (A : Arrangement J)

/-- A nonzero coordinate at a point stays positive on all nearby realizations. -/
theorem coord_persists {x : R3} {u : ↥A.K.points} {i : A.V}
    (rep : A.point u.val = x) (nz : u.val i ≠ 0) :
    ∀ᶠ z in 𝓝 x, ∀ y : ↥A.K.points, A.point y.val = z → 0 < y.val i := by
  let B := A.K.points ∩ {v : A.V → ℝ | v i = 0}
  have c : IsCompact B := A.K.compact.inter_right
    (isClosed_eq (continuous_apply i) continuous_const)
  have avoid : x ∈ (A.point '' B)ᶜ := by
    rintro ⟨v,⟨hv,e⟩,p⟩
    have same := A.inj u.property hv (rep.trans p.symm)
    exact nz (by rw [same]; exact e)
  apply Eventually.mono ((c.image A.point_continuous).isClosed.isOpen_compl.mem_nhds avoid)
  intro z hz y hy
  exact lt_of_le_of_ne (A.K.nonneg _ y.property i)
    (fun e => hz ⟨y.val,⟨y.property,e.symm⟩,hy⟩)

variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

/-- Omitting both endpoint masses projects away exactly the edge direction. -/
theorem dir_forget [DecidableEq A.V] (ne : i ≠ w)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w)
    (y : ↥A.K.points) :
    A.dir i q (forget i w y.val) = q (A.point y.val - A.mid i w) := by
  have e : forget w i y.val = forget i w y.val := by
    ext v
    simp only [forget,or_comm]
  have rep := A.restore_point i w (y.val w) (forget w i y.val)
  rw [restore_forget w i _ ne.symm y.val rfl (A.K.total _ y.property),e] at rep
  have va : q (A.vec i w) = 0 := (ker _).mpr ⟨1,(one_smul ℝ _).symm⟩
  have mm : A.mid i w = A.center i + (1/2:ℝ) • A.vec i w := by
    unfold mid vec
    module
  rw [rep,mm,map_sub,map_add,map_add,map_add,map_smul,map_smul,va,smul_zero,
    smul_zero,add_zero,add_sub_cancel_left,dir]

/-- Normalize a nonzero transverse displacement without changing its unit direction. -/
theorem ray_of_displacement (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    {p : A.V → ℝ} (hp : p ∈ cone A.K i w) {s : Plane} (sn : ‖s‖ = 1)
    {t : ℝ} (ht : 0 < t) (eq : A.dir i q p = t • s) :
    ∃ r : ↥(Frontier.normalized A.K i w), A.ray i q r.val = s := by
  have nz : p ≠ 0 := by
    intro bad
    have n := congrArg norm eq
    rw [bad, norm_smul_of_nonneg ht.le,sn,mul_one] at n
    exact ht.ne (by simpa [dir,point] using n)
  have pos : 0 < ∑ j, p j := (coneRadius ne h).pos ⟨p,hp⟩ nz
  let c := (∑ j, p j)⁻¹
  have hc : 0 < c := inv_pos.mpr pos
  have sum : ∑ j, (c • p) j = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  refine ⟨⟨c • p,cone_smul _ hp c hc,sum⟩,?_⟩
  change A.ray i q (c • p) = s
  rw [ray,A.dir_scale,eq,smul_smul c t s,norm_smul_of_nonneg (mul_pos hc ht).le,
    sn,mul_one,inv_smul_smul₀ (mul_pos hc ht).ne']

/-- Surjectivity onto all unit directions in the local transverse cone. -/
theorem ray_onto (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w)
    (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S)
    (midrep : ∃ u : ↥A.K.points, A.point u.val = A.mid i w ∧ showsFace i w 0 u.val)
    {s : Plane} (sn : ‖s‖ = 1) (hs : s ∈ S) :
    ∃ p : ↥(Frontier.normalized A.K i w), A.ray i q p.val = s := by
  classical
  obtain ⟨u,rep,f⟩ := midrep
  have fi : u.val i ≠ 0 := fun a => ((f i).mp a).1 rfl
  have fw : u.val w ≠ 0 := fun a => ((f w).mp a).2.1 rfl
  obtain ⟨v,hv⟩ := onto s
  let g := fun t : ℝ => A.mid i w + t • v
  have tend : Tendsto g (𝓝[>] 0) (𝓝 (A.mid i w)) := by
    have cg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [ContinuousWithinAt,g,zero_smul,add_zero] using
      (cg.continuousWithinAt (x := (0:ℝ)) (s := Ioi (0:ℝ)))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,reg,ci,cw⟩ := (pos.and (tend.eventually (near.and
    ((A.coord_persists rep fi).and (A.coord_persists rep fw))))).exists
  have eq : q (g t - A.mid i w) = t • s := by
    unfold g
    rw [add_sub_cancel_left,map_smul,hv]
  have mem : g t ∈ A.region := reg.mpr (eq.symm ▸ (hom _ _ ht).mpr hs)
  obtain ⟨y,hy,py,_⟩ := A.surj _ mem
  let Y : ↥A.K.points := ⟨y,hy⟩
  refine A.ray_of_displacement ne h (forget_mem i w Y (ci Y py) (cw Y py)) sn ht ?_
  rw [A.dir_forget ne ker Y,show A.point Y.val = g t from py,eq]

end
end WeakSakuma.Arrangement
end
