module

public import ApproxPath
public import AffineAvoid
public import FamilyAvoid
public import RankFrame
public import RearKey

@[expose] public section

namespace Tame.Ray.Box
open Set Topology Metric Model
noncomputable section

abbrev PathSpace := C(Time,Point)
abbrev Frame := Fin 4 → Space

def Clear (p : ℝ) (b : Frame → Time → Point) (A : Set Space) : Set (Frame × PathSpace) :=
  {z | ∀ t : Time, evalFrame z.1 p (b z.1 t + z.2 t) ∉ A}

theorem continuous_evalFrame_at {X : Type*} [TopologicalSpace X]
    (p : ℝ) {v : X → Frame} {q : X → Point} (cv : Continuous v) (cq : Continuous q) :
    Continuous (fun x => evalFrame (v x) p (q x)) :=
  by
    simp_rw [evalFrame_apply,Lift.frameMap_apply]
    fun_prop

set_option maxHeartbeats 700000 in
theorem clear_open (p : ℝ) {b : Frame → Time → Point} (cb : Continuous b.uncurry)
    {A : Set Space} (hc : IsCompact A) : IsOpen (Clear p b A) := by
  let J (z : (Frame × PathSpace) × Time) :=
    evalFrame z.1.1 p (b z.1.1 z.2 + z.1.2 z.2)
  have ev : Continuous (fun z : (Frame × PathSpace) × Time => z.1.2 z.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  have beg : Continuous (fun z : (Frame × PathSpace) × Time => b z.1.1 z.2) :=
    cb.comp (continuous_fst.fst.prodMk continuous_snd)
  have cv : Continuous (fun z : (Frame × PathSpace) × Time => z.1.1) := continuous_fst.fst
  have cq : Continuous (fun z : (Frame × PathSpace) × Time =>
      b z.1.1 z.2 + z.1.2 z.2) := beg.add ev
  have cj : Continuous J := continuous_evalFrame_at p cv cq
  have eq : Clear p b A = (Prod.fst '' (J ⁻¹' A))ᶜ := by
    ext z
    exact ⟨fun h ⟨⟨y,t⟩,hy,e⟩ => by change y = z at e; subst y; exact h t hy,
      fun h t e => h ⟨(z,t),e,rfl⟩⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ (hc.isClosed.preimage cj)).isOpen_compl

theorem clear_dense (p : ℝ) {b : Frame → Time → Point} (cb : Continuous b.uncurry)
    {A : Set Space} (hc : IsCompact A) (hd : IsTotallyDisconnected A)
    (v : Frame) (rank : ∀ P n, ¬ range (evalFrame v p) ⊆ axisLine P n) :
    Dense {g : PathSpace | (v,g) ∈ Clear p b A} := by
  let f : PathSpace := ⟨b v, cb.comp (continuous_const.prodMk continuous_id)⟩
  apply Metric.dense_iff.mpr
  intro g r hr
  obtain ⟨k,near,good⟩ := path_approximation _ (dense_compl_affine _ rank hc hd)
    (fun y s _ ha _ hb => affine_join _ rank isOpen_ball (convex_ball y s) hc hd ha hb)
    (f+g) hr
  refine ⟨k-f,mem_ball.mpr ?_,?_⟩
  · rw [dist_eq_norm,sub_sub,← dist_eq_norm]
    exact near
  intro t
  change evalFrame v p (f t + (k t - f t)) ∉ A
  rw [add_sub_cancel]
  exact good t

variable (K : Knot) {τ w : ℝ}

set_option maxHeartbeats 1200000 in
theorem miss_paths (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (p : ℝ) {b : Frame → Time → Point} (cb : Continuous b.uncurry)
    {ν : ℝ} (hν : 0 < ν)
    (D : Set (Set (FrameBase τ) × Set Space)) (count : D.Countable)
    (small : ∀ a ∈ D, IsCompact a.1 ∧ IsTotallyDisconnected a.1 ∧
      (∀ x ∈ a.1, ¬ CollinearFrame K hw hs x) ∧ a.2 ∈ Support.planes K) :
    ∃ e : C(FrameBase τ,PathSpace),
      (∀ d u, e (topEdge d,u) = e (bottom d,u)) ∧
      (∀ x t, ‖e x t‖ < ν) ∧
      ∀ a ∈ D, ∀ x ∈ a.1, (vertices K w x,e x) ∈ Clear p b (K.activeImage a.2) := by
  let k (x : FrameBase τ) := (vertices K w x,Rear.key K hw hs x)
  have ck : Continuous k := (vertices_continuous K w).prodMk (Rear.key_cont K hw hs)
  let B := range k
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_range ck)
  let π : FrameBase τ → B := rangeFactorization k
  have cπ : Continuous π := ck.subtype_mk _
  letI : Countable D := count.to_subtype
  let I := ↥D × Bool
  let S (j : I) := j.1.val.1 ∩ Rear.half τ j.2
  let P (j : I) := {z : B × PathSpace | (z.1.val.1,z.2) ∈ Clear p b (K.activeImage j.1.val.2)}
  have sc (j : I) : IsCompact (S j) :=
    (small _ j.1.property).1.inter_right (Rear.closedHalf _ _)
  have td (j : I) : IsTotallyDisconnected (π '' S j) := by
    letI : CompactSpace (S j) := isCompact_iff_compactSpace.mp (sc j)
    let f : S j → B := fun x => π x.val
    have hf : Continuous f := cπ.comp continuous_subtype_val
    have inj : Function.Injective f := by
      intro x y eq
      apply Subtype.ext
      exact Rear.recover K hw hs ht j.2 x.property.2 y.property.2
        (fun line => ((small _ j.1.property).2.2.1 _ x.property.1 line).elim)
        (congrArg (fun z : B => z.val.2) eq)
    have im : π '' S j = range f := by
      ext z
      exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨_,x.property,e⟩⟩
    rw [im,(hf.isClosedEmbedding inj).isEmbedding.isTotallyDisconnected_range,
      totallyDisconnectedSpace_subtype_iff]
    exact fun _ sub => (small _ j.1.property).2.1 _ (sub.trans inter_subset_left)
  have op (j : I) : IsOpen (P j) := (clear_open p cb (K.activeImage_compact _)).preimage
    (continuous_fst.subtype_val.fst.prodMk continuous_snd)
  have den (j : I) : ∀ z ∈ π '' S j, Dense {g : PathSpace | (z,g) ∈ P j} := by
    rintro _ ⟨x,hx,rfl⟩
    have h := (small _ j.1.property).2.2
    exact clear_dense p cb (K.activeImage_compact _) (K.activeImage_totallyDisconnected
      (listed_closed h.2)) _ (rank_evalFrame p (h.1 x hx.1))
  have all := dense_families (fun j => π '' S j) P (fun j => (sc j).image cπ) td op den
  obtain ⟨g,near,miss⟩ := Metric.dense_iff.mp all 0 ν hν
  refine ⟨⟨g ∘ π,g.continuous.comp cπ⟩,?_,?_,?_⟩
  · intro d u
    have eq : π (topEdge d,u) = π (bottom d,u) :=
      Subtype.ext (Prod.ext (vertices_seam K w d u) (Rear.key_seam K hw hs d u))
    exact congrArg g eq
  · intro x t
    have bd := (ContinuousMap.dist_lt_iff hν).mp (mem_ball.mp near) (π x)
    have val := (ContinuousMap.dist_lt_iff hν).mp bd t
    change ‖g (π x) t‖ < ν
    simpa only [ContinuousMap.zero_apply,dist_zero_right] using val
  intro a ha x hx
  have half : ∃ i, x ∈ Rear.half τ i := by
    rcases le_total x.1.1.val (1/2) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨i,hi⟩ := half
  exact miss (⟨a,ha⟩,i) (π x) ⟨x,⟨hx,hi⟩,rfl⟩

end
end Tame.Ray.Box
