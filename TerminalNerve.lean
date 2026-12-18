module
public import Triangulate
public import JoinedSkeleton

/-!
# The actual two-skeleton at the top of the tower

The cells are the pairwise, triple and quadruple intersections of
distinct open vertex stars. Each set of vertices occurs once. The
absence of connected double covers yields exactness on this skeleton.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Topology Tower Radial Terminal
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

structure Numbering where
  sk : Skeleton
  v : Fin sk.v ≃ D.V
  edge : Fin sk.e ≃ Overlap D.star 2
  face : Fin sk.f ≃ Overlap D.star 3
  nerve : sk.Nerve (D.star ∘ v)
  triangles : sk.Triangles
  distinct : sk.Distinct
  endpoints : ∀ a i, i ∈ (edge a).val ↔ i = v (sk.left a) ∨ i = v (sk.right a)
  sides : ∀ a t, a ∈ sk.sidesOf t ↔ (edge a).val ⊆ (face t).val

theorem numbering : Nonempty D.Numbering := by
  obtain ⟨S,v,h,t,d,E,T,ends,sides⟩ := cover_skeleton D.star D.star_nonempty
  exact ⟨⟨S,v,E,T,h,t,d,ends,sides⟩⟩

variable {D}
namespace Numbering
variable (N : D.Numbering)

theorem exactness : N.sk.AllExact := N.nerve.exact_of_equiv N.v D.star_exact

theorem cover (x : H.B.X) : ∃ v, x ∈ D.star (N.v v) := by
  obtain ⟨i,h⟩ := D.K.star_exists D.e x
  exact ⟨N.v.symm i,by rw [N.v.apply_symm_apply]; exact h⟩

theorem joined : N.sk.VertexJoined := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : ConnectedSpace H.B.X := H.last.connected H.cg
  exact N.nerve.joined (fun i => D.K.star_open D.e (N.v i)) N.cover

theorem cycles :
    LinearMap.ker N.sk.d₀.dualMap = LinearMap.range N.sk.d₁.dualMap :=
  N.sk.edge_cycles N.triangles N.exactness

def stars (M : Level) (eq : M.sk = N.sk) : StarData H.B.X M := by
  have data : ∃ U : Fin M.sk.v → Set H.B.X, (∀ i, IsOpen (U i)) ∧
      (∀ i, IsPreconnected (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ M.sk.Nerve U := by
    rw [eq]
    exact ⟨D.star ∘ N.v,fun i => D.K.star_open D.e _,fun i => D.K.star_preconnected D.e _,
      N.cover,N.nerve⟩
  exact ⟨data.choose,data.choose_spec.1,data.choose_spec.2.1,data.choose_spec.2.2.1,
    data.choose_spec.2.2.2⟩

theorem cut_counts (M : Level) (eq : M.sk = N.sk)
    {d : M.DoubleMesh} (links : d.VertexLinks) : SphericalBoundary M := by
  have h : M.sk.AllExact := eq.symm ▸ N.exactness
  exact fun b => ⟨M.boundary_chi links.geometry h b,terminal_cut M links.geometry h b⟩

end Numbering
end
end WeakSakuma.Presentation.Rise.Triangulation
end
