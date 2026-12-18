module

public import LineJoinAccess
public import PicEqSpan

@[expose] public section

/-!
# Retaining both signed contacts in a genuine pentagon on the knot

For either station order, the model equations, sparsity and the
boundary exclusions supply every hypothesis of the planar recovery
theorem. The extra point M can be any point outside the plane.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem five_cover (rev : Bool) (u : Fin 6) :
    ∃ b, K.curve (fiveTimes c.t rev b) = K.curve (c.t u) := by
  simp_rw [curve_fiveTimes]
  cases rev
  · fin_cases u
    · exact ⟨0,rfl⟩
    · exact ⟨0,congrArg K.curve c.collapse.symm⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  · fin_cases u
    · exact ⟨0,rfl⟩
    · exact ⟨0,congrArg K.curve c.collapse.symm⟩
    · exact ⟨4,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩

theorem five_on {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (eqn : A.P = {x | H x = d})
    (rev : Bool) (b : Fin 5) : H (K.curve (fiveTimes c.t rev b)) = d := by
  rw [curve_fiveTimes]
  have h := c.on_plane (fiveIdx rev b)
  rw [eqn] at h
  exact h

theorem approximable {rev : Bool} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Triangle.Pentagon (K.curve ∘ fiveTimes c.t rev))
    (ord : Triangle.FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    Triangle.Approximable K H d M (fiveTimes c.t rev) i j := by
  by_cases exc : c.exception
  case neg =>
    exact fun _ h => ⟨_,mem_of_mem_nhds h,rfl,rfl,c.five_on eqn rev,c.rank_two eqn off pen exc⟩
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
  apply Triangle.from_line (k := k) pen (c.five_on eqn rev) line off hn xn sep (separate ij)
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

end
end Tame.Ray.Box.ScaleArray.Cluster
