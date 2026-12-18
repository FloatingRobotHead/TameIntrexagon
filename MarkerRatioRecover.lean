module

public import MarkerRatioLine
public import MarkerRatioCluster
public import LineJoin
public import LateMarker

@[expose] public section

/-! Recover narrow pentagons while fixing both marked parameters. -/
namespace Tame.Triangle
open Set Filter Topology
noncomputable section
variable {K : Knot} {p : Fin 5 → ℝ} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ}
    {d B : ℝ} {M : Space}

def NarrowApprox (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space)
    (p : Fin 5 → ℝ) (i j : Fin 5) (B : ℝ) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ v ∈ U, v i = p i ∧ v j = p j ∧
    (∀ b, H (K.curve (v b)) = d) ∧ NarrowAt (K.curve ∘ v) M B

theorem NarrowAt.strict {P : Fin 5 → Space} (h : NarrowAt P M B) : StrictAt P M :=
  ⟨⟨h.1.choose⟩,h.2⟩

theorem NarrowApprox.nearby (ap : NarrowApprox K H d M p i j B)
    (off : H M ≠ d) (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, (∀ b, H (K.curve (q b)) = d) →
      ∃ v ∈ U, v i = q i ∧ v j = q j ∧
        (∀ b, H (K.curve (v b)) = d) ∧ NarrowAt (K.curve ∘ v) M B := by
  obtain ⟨v,vin,vi,vj,plane,strict⟩ := ap (interior U) (interior_mem_nhds.mpr hu)
  let w := fun q : Fin 5 → ℝ => fun b => if b = i ∨ b = j then q b else v b
  have lim : Tendsto w (𝓝 p) (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun b => ?_
    by_cases h : b = i ∨ b = j
    · have eq : v b = p b := by rcases h with rfl | rfl <;> assumption
      simpa only [w, if_pos h, eq] using (continuous_apply b).tendsto p
    · simp only [w, if_neg h]
      exact tendsto_const_nhds
  have clim : Tendsto (fun q => K.curve ∘ w q) (𝓝 p) (𝓝 (K.curve ∘ v)) :=
    tendsto_pi_nhds.mpr fun b =>
      (K.continuous.tendsto (v b)).comp (tendsto_pi_nhds.mp lim b)
  filter_upwards [lim (mem_interior_iff_mem_nhds.mp vin),
    clim.eventually (strict.open_in_plane off)] with q hq good qp
  have on (b : Fin 5) : H (K.curve (w q b)) = d := by
    unfold w
    split
    · exact qp b
    · exact plane b
  exact ⟨w q,hq,by simp [w],by simp [w],on,good on⟩

end
end Tame.Triangle

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

variable {B₀ : ℝ}

theorem narrow_approx {rev : Bool} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Narrow (K.curve (fiveTimes c.t rev 0)) (K.curve (fiveTimes c.t rev 1)) (K.curve (fiveTimes c.t rev 2)) (K.curve (fiveTimes c.t rev 3)) (K.curve (fiveTimes c.t rev 4)) B₀)
    (ord : Triangle.FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    Triangle.NarrowApprox K H d M (fiveTimes c.t rev) i j B₀ := by
  by_cases exc : c.exception
  case neg =>
    exact fun _ h => ⟨_,mem_of_mem_nhds h,rfl,rfl,c.five_on eqn rev,⟨pen,(c.rank_two (rev:=rev) eqn off ⟨pen.choose⟩ exc).2⟩⟩
  have free := c.free_of_exception exc
  obtain ⟨B⟩ := c.lateral free
  obtain ⟨n,hn,xn⟩ := B.unit_in_plane eqn
  obtain ⟨D,inj⟩ := line_station K c.l
  let p := fiveTimes c.t rev
  have line (b) : B.F (K.curve (p b)) = B.d := by
    unfold p; rw [curve_fiveTimes]; exact B.vanishes _
  have mem (b) : K.curve (p b) ∈ through K c.l :=
    B.exact_on _ (by rw [eqn]; exact c.five_on eqn rev b) (line b)
  have separate {r s : Fin 5} (diff : r ≠ s) : D (K.curve (p r)) ≠ D (K.curve (p s)) :=
    fun e => diff (ord.injective K (inj (mem r) (mem s) e))
  have sep : D (K.curve (p 2) - K.curve (p 0)) ≠ 0 := by
    rw [map_sub]; exact sub_ne_zero.mpr (separate (by decide))
  obtain ⟨k,ki,kj,others⟩ := two_across free (c.five_cover rev) ij hi hj
  apply Triangle.narrow_from_line (k := k) pen (c.five_on eqn rev) line off hn xn sep (separate ij)
  · intro b bk bi bj
    obtain ⟨pl,neg,pos⟩ := B.cross_access (others b bk bi bj)
    rw [eqn] at pl
    exact ⟨pl,neg,pos⟩
  · have nki : K.curve (p k) ≠ K.curve (c.t (modelToCyclic c.i)) :=
      fun h => ki (ord.injective K (h.trans hi.symm))
    have nkj : K.curve (p k) ≠ K.curve (c.t (modelToCyclic c.j)) :=
      fun h => kj (ord.injective K (h.trans hj.symm))
    have acc := B.one_access free _ (curve_fiveTimes K c.t rev k).symm nki nkj
    rw [eqn] at acc
    exact acc

theorem narrow_fixed (ht : c.lateTrim) (o : c.ordered) (rev : Bool)
    (pen : Narrow (K.curve (fiveTimes c.t rev 0)) (K.curve (fiveTimes c.t rev 1)) (K.curve (fiveTimes c.t rev 2)) (K.curve (fiveTimes c.t rev 3)) (K.curve (fiveTimes c.t rev 4)) B₀)
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 (fiveTimes c.t rev)) :
    ∀ᶠ k in atTop, ∃ v ∈ U, c.Keeps rev v (c.actualFive rev k) ∧
      Rebuilt (K := K) E rev v ∧ Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) B₀ := by
  let M := K.curve (c.t 0) + E.n
  have first : E.H (K.curve (c.t 0)) = E.d := by
    have h := c.on_plane 0
    rw [E.plane] at h
    exact h
  have off : E.H M ≠ E.d := by
    simp [M,first,E.normalized]
  have ap := c.narrow_approx E.plane off pen (fiveOrder o rev)
    (c.selected_distinct ht rev) (read_curve K c.t c.collapse rev c.i)
      (read_curve K c.t c.collapse rev c.j)
  have nh := inter_mem hu (c.in_order o rev)
  filter_upwards [(c.actual_conv rev).eventually (ap.nearby off _ nh)] with k fit
  obtain ⟨v,⟨vu,ord⟩,vi,vj,pl,st⟩ := fit (c.actual_plane rev k)
  exact ⟨v,vu,⟨vi,vj⟩,⟨ord,pl,fun _ outside => st.strict.new_marker pl outside⟩,st.1⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
