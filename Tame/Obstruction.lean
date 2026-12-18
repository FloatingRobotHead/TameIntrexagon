module

public import Tame.OrderedFamily
public import Tame.ThinFrames

@[expose] public section

/-!
# An obstruction on the given knot

Without an inscribed trefoil the surviving configurations can be forced
off all frames whose four vertices are active contacts of the same member
of a prescribed countable collection of closed sets. In particular, if
there is no planar subarc, uncountably many different lines carry six
ordered points with separated triples.
-/

namespace Tame
open Ray Ray.Box Ray.Split Lift Set
noncomputable section

def HasFit (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∃ (p u v : ℝ) (X Y : Model.Point), Fit K t p u v X Y

/-- Neither a plane nor a rank for the six points is supplied. -/
theorem fits_avoiding (K : Knot) (h : SignedTests K)
    {ι : Type*} [Countable ι] (P : ι → Set Space) (closed : ∀ i, IsClosed (P i)) :
    ∃ t : Fin 6 → ℝ, HasFit K t ∧
      ∀ i, ¬ ∀ j, K.curve (t (frameIndex j)) ∈ K.activeImage (P i) := by
  obtain ⟨τ,σ,c,p,μ,κ,ν,H,ht,_,_,_,_,_,_,hv,hH,go⟩ := ordered_family K h
  obtain ⟨w,hw,hw',all⟩ := go H hH le_rfl
  obtain ⟨C,cc,sc,bc,avoid⟩ := avoid_active_frames K ht hw hw' hH P closed
  obtain ⟨x,a,b,r,s,g,_,fit⟩ :=
    all (fun _ _ _ => 0) (fun _ => continuous_const) (fun _ _ _ => rfl)
      (fun _ _ _ _ => by simpa only [norm_zero] using hv)
      (fun _ => C) (fun _ => cc) (fun _ => sc) (fun _ => bc)
      (fun _ => H) (fun _ => ⟨le_rfl,le_rfl⟩)
  refine ⟨orderedTimes hw hw' x a b,⟨p,_,_,_,_,fit.fit⟩,?_⟩
  intro i hits
  apply avoid x (g false) i
  intro j
  rw [← six_frame K hw hw' x a b j]
  exact hits j

def recordLine (K : Knot) (t : Fin 6 → ℝ) :=
  axisLine (K.curve (t 0)) (K.curve (t 1) - K.curve (t 0))

/-- The set counts geometric lines, without counting different parameter
tuples on one line separately. -/
def sixLines (K : Knot) : Set (Set Space) :=
  {L | ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5 < t 0 + 1 ∧
    SeparatedTriples K (K.curve ∘ t) ∧ OnLine K t ∧ L = recordLine K t}

theorem sixLines_closed {K : Knot} {L : Set Space} (h : L ∈ sixLines K) : IsClosed L := by
  obtain ⟨t,_,_,_,_,rfl⟩ := h
  exact axisLine_closed _ _

theorem listed_closed {K : Knot} {L : Set Space} (h : L ∈ Support.planes K) : IsClosed L := by
  obtain ⟨H,a,t,n,rfl,_⟩ := h
  exact isClosed_eq H.continuous continuous_const

/-- A simultaneous obstruction. The choice of the six points is made
after prescribing the list of lines. If the six lie in a listed plane
or on a prescribed line, at least one frame parameter is interior to
the inverse image of that same set. -/
theorem interior_or_new_line (K : Knot) (h : SignedTests K)
    (no : ¬ HasTrefoilHexagon K) (S : Set (Set Space)) (count : S.Countable)
    (cl : ∀ P ∈ S, IsClosed P) :
    ∃ t : Fin 6 → ℝ, HasFit K t ∧
      (OnLine K t ∨ ∃ P ∈ Support.planes K, ∀ i, K.curve (t i) ∈ P) ∧
      ∀ P ∈ S ∪ Support.planes K, (∀ i, K.curve (t i) ∈ P) →
        ∃ j, t (frameIndex j) ∈ interior (K.curve ⁻¹' P) := by
  let L := S ∪ Support.planes K
  letI : Countable L := (count.union (Support.countable_planes K)).to_subtype
  have closed (P : L) : IsClosed P.val :=
    P.property.elim (cl _) listed_closed
  obtain ⟨t,⟨p,u,v,X,Y,fit⟩,avoid⟩ := fits_avoiding K h (fun P : L => P.val) closed
  refine ⟨t,⟨p,u,v,X,Y,fit⟩,fit.alternative.resolve_left no,?_⟩
  intro P hp inside
  by_contra! outside
  apply avoid ⟨P,hp⟩
  intro j
  change K.curve _ ∈ K.activeImage P
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (closed ⟨P,hp⟩)]
  exact ⟨inside _,outside j⟩

/-- No nonempty parameter interval is contained in a proper affine subspace. -/
def NoPlanarArc (K : Knot) : Prop :=
  ∀ (A : Space) (M : Submodule ℝ Space), M ≠ ⊤ →
    interior (K.curve ⁻¹' {x | x - A ∈ M}) = ∅

theorem no_arc_plane {K : Knot} (thin : NoPlanarArc K)
    {P : Set Space} (hp : P ∈ Support.planes K) :
    interior (K.curve ⁻¹' P) = ∅ := by
  obtain ⟨H,a,t,n,rfl,hn,_,eq,_⟩ := hp
  have proper : LinearMap.ker H.toLinearMap ≠ ⊤ := by
    intro full
    have hz : n ∈ LinearMap.ker H.toLinearMap := by
      rw [full]
      exact Submodule.mem_top
    exact one_ne_zero (hn.symm.trans hz)
  have same : {x | H x = a} = {x | x - K.curve (t 0) ∈ LinearMap.ker H.toLinearMap} := by
    ext x
    change H x = a ↔ H (x - K.curve (t 0)) = 0
    rw [map_sub,eq,sub_eq_zero]
  rw [same]
  exact thin _ _ proper

theorem no_arc_line {K : Knot} (thin : NoPlanarArc K) (t : Fin 6 → ℝ)
    (ord : StrictMono t) (width : t 5 < t 0 + 1) :
    interior (K.curve ⁻¹' recordLine K t) = ∅ := by
  let n := K.curve (t 1) - K.curve (t 0)
  have ne : n ≠ 0 := sub_ne_zero.mpr
    (knot_distinct K (ord (show (0:Fin 6) < 1 by decide))
      ((ord (show (1:Fin 6) < 5 by decide)).trans width)).symm
  apply thin (K.curve (t 0)) (Submodule.span ℝ {n})
  intro full
  have dim := finrank_span_singleton (K := ℝ) ne
  rw [full] at dim
  norm_num [Space,finrank_euclideanSpace] at dim

theorem uncountably_many_sixLines (K : Knot) (h : SignedTests K)
    (thin : NoPlanarArc K) (no : ¬ HasTrefoilHexagon K) :
    ¬ (sixLines K).Countable := by
  intro count
  obtain ⟨t,⟨p,u,v,X,Y,fit⟩,alt,inside⟩ :=
    interior_or_new_line K h no (sixLines K) count (fun _ => sixLines_closed)
  rcases alt with line|⟨P,hP,mem⟩
  · have listed : recordLine K t ∈ sixLines K :=
      ⟨t,fit.order,fit.width,fit.separated,line,rfl⟩
    obtain ⟨j,hj⟩ := inside _ (Or.inl listed) line
    rw [no_arc_line thin t fit.order fit.width] at hj
    exact hj
  obtain ⟨j,hj⟩ := inside _ (Or.inr hP) mem
  rw [no_arc_plane thin hP] at hj
  exact hj

theorem intrexagon_of_countable_sixLines (K : Knot) (h : SignedTests K)
    (thin : NoPlanarArc K) (count : (sixLines K).Countable) : HasTrefoilHexagon K :=
  by_contra fun no => uncountably_many_sixLines K h thin no count

end
end Tame
