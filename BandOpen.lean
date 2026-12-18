module
public import BandInterior

/-!
# Interior of an embedded annular strip

In a short interval of the lifted angular parameter and an open interval
of the transverse parameter, the strip is an embedded planar patch.
Its image is therefore open in the complex plane and avoids the disk rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section
variable {b : T × I → StandardDisk}

theorem band_plane_open (eb : IsEmbedding b) :
    IsOpen (Subtype.val '' (b '' {p : T × I | 0 < p.2 ∧ p.2 < 1})) := by
  let h := _root_.Complex.equivRealProdCLM.toHomeomorph
  let U := {p : T × I | 0 < p.2 ∧ p.2 < 1}
  let j : StandardDisk → ℝ × ℝ := h ∘ Subtype.val
  have ej : IsEmbedding j := h.isEmbedding.comp IsEmbedding.subtypeVal
  have op : IsOpen (j '' (b '' U)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨_,⟨⟨s,t⟩,⟨lo,hi⟩,rfl⟩,rfl⟩
    have cov : IsCoveringMap modOne := AddCircle.isCoveringMap_coe (1:ℝ)
    obtain ⟨A,oA,mA,ia⟩ := cov.isLocalHomeomorph.isLocallyInjective 0
    let c := Set.projIcc (0:ℝ) 1 zero_le_one
    have cc : Continuous c := continuous_projIcc
    let f : ℝ × ℝ → T × I := fun x => (s + modOne x.1,c x.2)
    have cf : Continuous f :=
      (continuous_const.add (modOne_cont.comp continuous_fst)).prodMk (cc.comp continuous_snd)
    let R := A ×ˢ Ioo (0:ℝ) 1
    have nh : R ∈ 𝓝 ((0:ℝ),t.val) :=
      (oA.prod isOpen_Ioo).mem_nhds ⟨mA,lo,hi⟩
    have restrict (x : ℝ × ℝ) (hx : x ∈ R) : (f x).2.val = x.2 := by
      change (Set.projIcc (0:ℝ) 1 zero_le_one x.2).val = x.2
      rw [Set.projIcc_of_mem _ (show x.2 ∈ Icc (0:ℝ) 1 from ⟨hx.2.1.le,hx.2.2.le⟩)]
    have same : f (0,t.val) = (s,t) := by
      apply Prod.ext
      · simp [f]
      exact Subtype.ext (restrict _ (mem_of_mem_nhds nh))
    have inj : InjOn (j ∘ b ∘ f) R := by
      intro x hx y hy eq
      have k : f x = f y := eb.injective (ej.injective eq)
      have m : s + modOne x.1 = s + modOne y.1 := congrArg Prod.fst k
      exact Prod.ext (ia hx.1 hy.1 (add_left_cancel m))
        ((restrict _ hx).symm.trans ((congrArg (fun p : T × I => p.2.val) k).trans (restrict _ hy)))
    have around := plane_interior nh
      (ej.continuous.comp (eb.continuous.comp cf)).continuousOn inj
    simp only [comp_apply,same] at around
    apply mem_of_superset around
    rintro _ ⟨x,hx,rfl⟩
    have into : f x ∈ U := by
      change 0 < (f x).2.val ∧ (f x).2.val < 1
      rw [restrict x hx]
      exact hx.2
    exact mem_image_of_mem j (mem_image_of_mem b into)
  have o : IsOpen (h '' (Subtype.val '' (b '' U))) := by
    rw [image_image]
    exact op
  simpa only [preimage_image_eq _ h.injective] using o.preimage h.continuous

theorem band_open (eb : IsEmbedding b) :
    IsOpen (b '' {p : T × I | 0 < p.2 ∧ p.2 < 1}) := by
  simpa only [preimage_image_eq _ Subtype.val_injective] using
    (band_plane_open eb).preimage
      (show Continuous (Subtype.val : StandardDisk → ℂ) from continuous_subtype_val)

theorem band_inside (eb : IsEmbedding b) (s : T) {t : I} (lo : 0 < t) (hi : t < 1)
    (r : T) : b (s,t) ≠ diskBoundary r := by
  intro bad
  let U := b '' {p : T × I | 0 < p.2 ∧ p.2 < 1}
  have sub : Subtype.val '' U ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have m : diskBoundary r ∈ U := ⟨(s,t),⟨lo,hi⟩,bad⟩
  have n := interior_maximal sub (band_plane_open eb) (mem_image_of_mem Subtype.val m)
  rw [interior_closedBall',Metric.mem_ball,dist_zero_right,diskBoundary,diskPoint_norm] at n
  simp at n

end
end WeakSakuma
end
