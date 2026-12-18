module

public import StrongReachDef

@[expose] public section

/-!
# Local choices of physical fields

Blending each new field with the previous one keeps the original
uniform size bound. The cutoffs are independent of the sequence index.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section

/-- Separate one fiber from its complement by a cutoff that is constant
on a neighborhood of each part. -/
private theorem probe_cutoff {X : Set FourPoints} (cx : IsCompact X) {ι : Type*}
    (tag : X → ι) (lc : IsLocallyConstant tag) (a : ι) :
    ∃ f : C(FourPoints, ℝ), (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x : X, tag x = a → ∀ᶠ y in 𝓝 x.val, f y = 1) ∧
      (∀ x : X, tag x ≠ a → ∀ᶠ y in 𝓝 x.val, f y = 0) := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let A := {x : X | tag x = a}
  have c : IsClopen A := lc.isClopen_fiber a
  have ca := (c.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cb := (c.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have disj : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨U, ou, su, du⟩ := normal_exists_closure_subset ca cb.isOpen_compl
    (fun _ h k => disjoint_left.mp disj h k)
  obtain ⟨V, ov, sv, dv⟩ := normal_exists_closure_subset cb
    (isClosed_closure (s := U)).isOpen_compl (fun _ h k => du k h)
  obtain ⟨f, fv, fu, fr⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := V)) (isClosed_closure (s := U))
    (disjoint_left.mpr fun _ h k => dv h k)
  refine ⟨f, fr, ?_, ?_⟩
  · intro x hx
    filter_upwards [ou.mem_nhds (su (mem_image_of_mem _ (show x ∈ A from hx)))]
      with y hy using fu (subset_closure hy)
  · intro x hx
    filter_upwards [ov.mem_nhds (sv (mem_image_of_mem _ (show x ∈ Aᶜ from hx)))]
      with y hy using fv (subset_closure hy)

variable {K : Knot} (D : ConeTest K)

private theorem assemble (tag : D.B → D.Probe) (lc : IsLocallyConstant tag) :
    ∃ F : ℕ → Field, (∀ j i, Continuous (F j i)) ∧
      (∀ j i, ∀ v ∈ observedFrames K, ∀ r ∈ Icc 0 (lastStation K), ‖F j i (v,r)‖ ≤ tolerance j) ∧
      ∀ x : D.B, ∀ᶠ v in 𝓝 x.val, ∀ j i r, F j i (v,r) = (tag x).F j i (v,r) := by
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  have patch (s : Set D.Probe) (hs : s.Finite) :
      ∃ F : ℕ → Field, (∀ j i, Continuous (F j i)) ∧
        (∀ j i, ∀ v ∈ observedFrames K, ∀ r ∈ Icc 0 (lastStation K), ‖F j i (v,r)‖ ≤ tolerance j) ∧
        ∀ x : D.B, tag x ∈ s → ∀ᶠ v in 𝓝 x.val, ∀ j i r, F j i (v,r) = (tag x).F j i (v,r) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨D.blank.F,D.blank.cont,D.blank.bound,fun _ h => h.elim⟩
    | @insert a s ha _ ih =>
      obtain ⟨G,cG,bG,near⟩ := ih
      obtain ⟨f,hf,h1,h0⟩ := probe_cutoff D.bcompact tag lc a
      let F : ℕ → Field := fun j i z => f z.1 • a.F j i z + (1 - f z.1) • G j i z
      refine ⟨F,?_,?_,?_⟩
      · intro j i
        have c := f.continuous.comp (continuous_fst (Y := ℝ))
        exact (c.smul (a.cont j i)).add ((continuous_const.sub c).smul (cG j i))
      · intro j i v hv r hr
        have ha : a.F j i (v,r) ∈ Metric.closedBall (0 : Space) (tolerance j) := by
          rw [Metric.mem_closedBall,dist_zero_right]
          exact a.bound j i v hv r hr
        have hb : G j i (v,r) ∈ Metric.closedBall (0 : Space) (tolerance j) := by
          rw [Metric.mem_closedBall,dist_zero_right]
          exact bG j i v hv r hr
        have h := convex_closedBall (0 : Space) (tolerance j) ha hb (hf v).1
          (sub_nonneg.mpr (hf v).2) (by ring)
        rw [Metric.mem_closedBall,dist_zero_right] at h
        exact h
      · intro x hx
        rcases hx with eq|hx
        · filter_upwards [h1 x eq] with y hy
          simp [F,hy,eq]
        filter_upwards [h0 x (fun e => ha (e ▸ hx)),near x hx] with y hy h
        simp [F,hy,h]
  obtain ⟨F,cF,hF,near⟩ := patch (range tag) lc.range_finite
  exact ⟨F,cF,hF,fun x => near x (mem_range_self x)⟩

private theorem shifted_eq {F G : Field} {z : TestPoint D.τ}
    (hz : z ∈ D.shifted F 1)
    (eq : ∀ i r, F i (vertices K D.w z.1,r) = G i (vertices K D.w z.1,r)) :
    z ∈ D.shifted G 1 := by
  obtain ⟨lev,gap,sep,hr,hs,red,blue,prog⟩ := hz
  unfold moved at red blue
  rw [eq] at red blue
  exact ⟨lev,gap,sep,hr,hs,red,blue,prog⟩

theorem combine_probes (tag : D.B → D.Probe) (lc : IsLocallyConstant tag) :
    ∃ p : D.Probe, ∀ z ∈ p.target, z ∈ (tag (D.base z)).target := by
  obtain ⟨F,cF,bF,near⟩ := D.assemble tag lc
  let C := {z : D.S | z ∈ (tag (D.base z)).target}
  have closed : IsClosed C := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [(tag (D.base x)).closed.isOpen_compl.mem_nhds
      (show x ∉ (tag (D.base x)).target from hx),
      D.base_cont.continuousAt.eventually (lc.eventually_eq (D.base x))] with y hy eq
    change y ∉ (tag (D.base y)).target
    rw [show tag (D.base y) = tag (D.base x) from eq]
    exact hy
  refine ⟨⟨C,closed,F,cF,bF,?_⟩,fun _ h => h⟩
  intro x φ z mono tz hit
  have conv := ((vertices_continuous K D.w).tendsto x.val.1).comp tz.fst_nhds
  obtain ⟨N,late⟩ := eventually_atTop.mp (conv.eventually (near (D.base x)))
  let ψ (j : ℕ) := j + N
  have strict : StrictMono ψ := fun _ _ h => Nat.add_lt_add_right h N
  apply (tag (D.base x)).keep x (φ ∘ ψ) (z ∘ ψ)
    (mono.comp strict) (tz.comp strict.tendsto_atTop)
  intro j
  exact D.shifted_eq (hit (ψ j)) (late _ (Nat.le_add_left N j) (φ (ψ j)))

theorem survives_in (U : Set D.B) (hu : IsClosed U)
    (force : ∀ p : D.Probe, ∃ z ∈ p.target, D.base z ∈ U) :
    ∃ b ∈ U, D.survives b := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  obtain ⟨z₀,_,_⟩ := force D.blank
  letI : Nonempty D.B := ⟨D.base z₀⟩
  let hit (p : D.Probe) := p.target ∩ D.base ⁻¹' U
  have all (tag : D.B → D.Probe) (lc : IsLocallyConstant tag) :
      ∃ z, z ∈ hit (tag (D.base z)) := by
    obtain ⟨p,hp⟩ := D.combine_probes tag lc
    obtain ⟨z,hz,hU⟩ := force p
    exact ⟨z,hp z hz,hU⟩
  obtain ⟨b,hb⟩ := Continuation.universal_component D.base D.base_cont hit
    (fun p => p.closed.inter (hu.preimage D.base_cont)) all
  obtain ⟨z,hz,_,hU⟩ := hb D.blank
  refine ⟨D.base z,hU,?_⟩
  intro p
  obtain ⟨w,hw,target,_⟩ := hb p
  exact ⟨w,connectedComponent_eq hz ▸ hw,target⟩

end
end Tame.Ray.Box.ConeTest
