module
public import VertexFrame
public import FrameMotion
public import FrameInterpolate

/-!
# A continuous transverse field on the ordered double locus

Both incident segments use the same frame at each vertex. The affine
interpolant on each segment remains tangent to the source and positive
against both ordered normals.
-/
@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    (D : Decomposition K v W Z)

private theorem endpoint_frame (inj : u.Coherent K) (x : Coords V) :
    ∃ F : Coords V, ∀ i, x = D.a i ∨ x = D.b i → Frame u v i.val.1 i.val.2 x F := by
  by_cases endp : ∃ i, x = D.a i ∨ x = D.b i
  · obtain ⟨j,k,ne,inc⟩ := D.degree x endp
    have next (i) (e : x = D.a i ∨ x = D.b i) :
        ∃ y, x ∈ facePair K v i.val.1 i.val.2 ∧
          y ∈ facePair K v i.val.1 i.val.2 ∧ x ≠ y := by
      rcases e with rfl|rfl
      · exact ⟨_,D.left i,D.right i,D.ne i⟩
      · exact ⟨_,D.right i,D.left i,(D.ne i).symm⟩
    obtain ⟨_,a,b,c⟩ := next j ((inc j).mpr (.inl rfl))
    obtain ⟨_,d,e,f⟩ := next k ((inc k).mpr (.inr rfl))
    obtain ⟨ok,s,t,_⟩ := D.data.info j
    obtain ⟨ok',s',t',_⟩ := D.data.info k
    obtain ⟨F,hj,hk⟩ := vertex_frame inj D.data.generic ok ok' s t s' t'
      (fun eq => ne (Subtype.ext eq)) a b d e c f
    refine ⟨F,fun i hi => ?_⟩
    rcases (inc i).mp hi with rfl|rfl
    · exact hj
    · exact hk
  exact ⟨0,fun i hi => (endp ⟨i,hi⟩).elim⟩

theorem field_exists (inj : u.Coherent K) : ∃ G, D.Field u G := by
  classical
  choose F hF using D.endpoint_frame inj
  obtain ⟨G,cont,ends,lin⟩ := interpolate_field D.a D.b D.cover D.ne D.meet F
  refine ⟨G,cont,?_,lin⟩
  rintro i _ ⟨s,t,hs,ht,st,rfl⟩
  rw [lin i s t hs ht st,(ends i).1,(ends i).2]
  exact (hF (D.a i) i (.inl rfl)).mix (hF (D.b i) i (.inr rfl))
    (D.left i) (D.right i) hs ht st

end
end WeakSakuma.Position.Decomposition
end
