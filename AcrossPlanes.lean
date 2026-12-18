module

public import FixedBase
public import Tame.Continuation

@[expose] public section

/-! In a compact connected family of four-point projections, either a
frame is collinear or the whole family is carried by one listed plane.
The two extra hits need no continuous choice. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

private theorem listed_is_plane {K : Knot} {P : Set Space} (hp : P ∈ Support.planes K) :
    IsPlane P := by
  obtain ⟨H,d,s,n,rfl,hn,_⟩ := hp
  refine ⟨H.toLinearMap,d,?_,rfl⟩
  intro h
  have h' : H.toLinearMap n = 1 := hn
  simp [h] at h'

theorem across_planes {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {C : Set (Time × (Fin 4 → Space))} (hc : IsCompact C) (conn : IsConnected C)
    (no : ¬ HasTrefoilHexagon K)
    (fits : ∀ z ∈ C, ∃ (x : FrameBase τ) (a b : Time),
      vertices K w x = z.2 ∧ HasFit K (orderedTimes hw hs x a b)) :
    (∃ z ∈ C, ∃ x : FrameBase τ, vertices K w x = z.2 ∧ CollinearFrame K hw hs x) ∨
    ∃ P ∈ Support.planes K, ∀ z ∈ C, ∀ j, z.2 j ∈ P := by
  apply or_iff_not_imp_left.mpr
  intro off
  have noncol (z : C) (x : FrameBase τ) (e : vertices K w x = z.val.2) :
      ¬ CollinearFrame K hw hs x := fun h => off ⟨_,z.property,x,e,h⟩
  have listed (z : C) : ∃ P : Support.planes K, ∀ j, z.val.2 j ∈ P.val := by
    obtain ⟨x,a,b,e,p,u,v,X,Y,fit⟩ := fits _ z.property
    have nl : ¬ OnLine K (orderedTimes hw hs x a b) := by
      intro line
      apply noncol z x e
      intro j
      rw [ordered_rearLine K hw hs x a b,common_line fit.order fit.width line,
        ← six_frame K hw hs x a b j]
      exact line _
    obtain ⟨P,hp,on⟩ := (fit.alternative.resolve_left no).resolve_left nl
    refine ⟨⟨P,hp⟩,?_⟩
    intro j
    rw [← e,← six_frame K hw hs x a b j]
    exact on _
  choose f on using listed
  have closed (P : Support.planes K) : IsClosed {z : C | f z = P} := by
    have eq : {z : C | f z = P} = {z : C | ∀ j, z.val.2 j ∈ P.val} := by
      ext z
      simp only [mem_setOf_eq]
      constructor
      · intro h
        rw [← h]
        exact on z
      intro g
      obtain ⟨x,a,b,e,_⟩ := fits _ z.property
      have h := on z
      obtain ⟨H,d,hn,he⟩ := listed_is_plane (f z).property
      obtain ⟨G,c,gn,ge⟩ := listed_is_plane P.property
      rw [← e,he] at h
      rw [← e,ge] at g
      apply Subtype.ext
      rw [he,ge]
      exact frame_unique (noncol z x e) H G d c hn gn h g
    rw [eq,setOf_forall]
    exact isClosed_iInter fun j => (listed_closed P.property).preimage
      ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp conn
  obtain ⟨z,hz⟩ := conn.nonempty
  let base : C := ⟨z,hz⟩
  refine ⟨(f base).val,(f base).property,?_⟩
  intro y hy
  have eq : f base = f ⟨y,hy⟩ := Continuation.constant_of_countable_closed_fibers
    f closed isCompact_univ isConnected_univ (mem_univ _) (mem_univ _)
  rw [eq]
  exact on ⟨y,hy⟩

end
end Tame.Ray.Box

