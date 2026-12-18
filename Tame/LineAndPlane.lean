module

public import Tame.Obstruction
public import Tame.LineList

@[expose] public section

/-!
# Simultaneous exclusions for the two gap equations

The first multiplier excludes frames of four active contacts. The second
excludes a prescribed countable set of lines as well as all lines carrying
a nontrivial straight interval. They are allowed to see the same base.
-/
namespace Tame
open Ray Ray.Box Ray.Split Lift Set
noncomputable section

def rearLine (K : Knot) (t : Fin 6 → ℝ) :=
  axisLine (K.curve (t 3)) (K.curve (t 4) - K.curve (t 3))

theorem ordered_rearLine (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (x : FrameBase τ) (a b : Time) :
    through K (wz K hw hs x) = rearLine K (orderedTimes hw hs x a b) :=
  wz_line K hw hs x

theorem common_line {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) (line : OnLine K t) :
    rearLine K t = recordLine K t := by
  have ne := knot_distinct K (ord (show (3:Fin 6) < 4 by decide))
    (by linarith [ord (show (0:Fin 6) < 3 by decide), ord (show (4:Fin 6) < 5 by decide)])
  exact chord_line (A := K.curve (t 0)) (V := K.curve (t 1) - K.curve (t 0))
    (line 3) (line 4) ne

/-- The four frame times cannot all be active for a listed plane
containing the entire configuration. The line through W and Z avoids S
and carries no straight arc of the knot. -/
theorem simultaneous_exclusions (K : Knot) (h : SignedTests K)
    (S : Set (Set Space)) (count : S.Countable) :
    ∃ t : Fin 6 → ℝ, HasFit K t ∧ rearLine K t ∉ S ∧
      (∀ a b : ℝ, a < b → ∃ u ∈ Icc a b, K.curve u ∉ rearLine K t) ∧
      ∀ P ∈ Support.planes K, (∀ i, K.curve (t i) ∈ P) →
        ∃ j, t (frameIndex j) ∈ interior (K.curve ⁻¹' P) := by
  obtain ⟨τ,σ,c,p,μ,κ,ν,H,ht,_,_,_,_,_,_,hv,hH,go⟩ := ordered_family K h
  obtain ⟨w,hw,hw',all⟩ := go H hH le_rfl
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  obtain ⟨C,cc,sc,bc,avoid⟩ := avoid_active_frames K ht hw hw' hH
    (fun P : Support.planes K => P.val) (fun P => listed_closed P.property)
  obtain ⟨D,cd,sd,bd,off⟩ := avoid_list K ht hw hw' hH S count
  let W : Bool → FrameBase τ → ℝ := fun i => if i then D else C
  have cw (i) : Continuous (W i) := by cases i; exact cc; exact cd
  have sw (i) (d : Icc τ (1-τ)) (u : Bool → Time) :
      W i (topEdge d,u) = W i (bottom d,u) := by cases i; exact sc d u; exact sd d u
  have bw (i) (x) : W i x ∈ Icc (3/4 : ℝ) (5/4) := by cases i; exact bc x; exact bd x
  obtain ⟨x,a,b,r,s,g,_,fit⟩ :=
    all (fun _ _ _ => 0) (fun _ => continuous_const) (fun _ _ _ => rfl)
      (fun _ _ _ _ => by simpa only [norm_zero] using hv)
      W cw sw bw (fun _ => H) (fun _ => ⟨le_rfl,le_rfl⟩)
  have good := off x (g true)
  rw [ordered_rearLine K hw hw' x a b] at good
  refine ⟨orderedTimes hw hw' x a b,⟨p,_,_,_,_,fit.fit⟩,good.1,good.2,?_⟩
  intro P hp on
  by_contra! outside
  apply avoid x (g false) ⟨P,hp⟩
  intro j
  rw [← six_frame K hw hw' x a b j]
  change K.curve (orderedTimes hw hw' x a b (frameIndex j)) ∈ K.activeImage P
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hp)]
  exact ⟨on _,outside j⟩

/-- If only countably many geometric lines can support the collinear
case, then a counterexample has a noncollinear configuration with
a planar arc at a frame vertex and no straight arc on the WZ line. -/
theorem planar_obstruction (K : Knot) (h : SignedTests K)
    (no : ¬ HasTrefoilHexagon K) (count : (sixLines K).Countable) :
    ∃ (t : Fin 6 → ℝ) (P : Set Space), HasFit K t ∧ ¬ OnLine K t ∧
      (∀ a b : ℝ, a < b → ∃ u ∈ Icc a b, K.curve u ∉ rearLine K t) ∧
      P ∈ Support.planes K ∧ (∀ i, K.curve (t i) ∈ P) ∧
      ∃ j, t (frameIndex j) ∈ interior (K.curve ⁻¹' P) := by
  obtain ⟨t,⟨p,u,v,X,Y,fit⟩,absent,free,inside⟩ := simultaneous_exclusions K h _ count
  have high : ¬ OnLine K t := by
    intro line
    apply absent
    exact ⟨t,fit.order,fit.width,fit.separated,line,common_line fit.order fit.width line⟩
  obtain ⟨P,hP,inc⟩ := (fit.alternative.resolve_left no).resolve_left high
  exact ⟨t,P,⟨p,u,v,X,Y,fit⟩,high,free,hP,inc,inside P hP inc⟩

end
end Tame
