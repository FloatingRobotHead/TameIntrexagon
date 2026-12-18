module
public import SheetLift
public import FlatTests
public import Saturate
public import RegularDisk

/-!
# Triangulating locally injective disks with a finite plane cover

Separate sheets by finitely many affine graph coordinates. The graph
image is a compact union of sign faces, and a chain of sign faces in
any one of its planes has at most three terms. The first projection
takes this triangulation to the given disk map in three-space.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function
noncomputable section

private theorem flat_disk_of_regular {J : Type} [Fintype J] {f : StandardDisk → R3}
    {g : StandardDisk → J → ℝ} (ed : IsEmbedding (fun x => (f x,g x)))
    {P L : Set (AffineSubspace ℝ (R3 × (J → ℝ)))} (fp : P.Finite) (fl : L.Finite)
    (dp : ∀ a ∈ P, Module.finrank ℝ a.direction ≤ 2)
    (cp : ∀ x ∈ range (fun x => (f x,g x)), ∃ a ∈ P, x ∈ a)
    (dense : range (fun x => (f x,g x)) ⊆ closure
      {x ∈ range (fun x => (f x,g x)) | ∃ p, PlaneRegular P L x p})
    (op : ∀ x ∈ range (fun x => (f x,g x)), ∀ p,
      PlaneRegular P L x p → range (fun x => (f x,g x)) ∈ 𝓝[↑p] x) :
    Nonempty (TriangleMap f) := by
  let d (x : StandardDisk) := (f x,g x)
  have cm : IsCompact (range d) := isCompact_range ed.continuous
  obtain ⟨I,inst,test,tests⟩ := flat_tests fp fl
  let A : FiniteCells (R3 × (J → ℝ)) I :=
    ⟨test,range d,cm,saturated_of_regular cm.isClosed dense op tests⟩
  letI : Fintype A.V := A.vertices
  let u : ↥A.K.points ≃ₜ ↥(range d) :=
    A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr A.realize_range)
  let e := ed.toHomeomorph.trans u.symm
  have eq (x) : A.point (e x).val = d x := congrArg Subtype.val (u.apply_symm_apply (ed.toHomeomorph x))
  refine ⟨⟨A.V,A.K,A.flat_dim dp cp (fun a ha => tests a (.inl ha)),e,fun i => (A.center i).1,?_⟩⟩
  intro x
  let π := LinearMap.fst ℝ R3 (J → ℝ)
  have h : f x = π (A.point (e x).val) := congrArg π (eq x).symm
  rw [h,FiniteCells.point,map_sum]
  simp only [map_smul]
  rfl

/-- A continuous locally injective disk lying in finitely many planes,
with boundary in finitely many lines, admits a triangulation on which
the original map is affine face by face. -/
theorem flat_disk {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (planes : FlatCover (range f) 2) (lines : FlatCover (range (f ∘ diskBoundary)) 1) :
    Nonempty (TriangleMap f) := by
  obtain ⟨J,inst,g,ed,⟨P,fp,dp,cp⟩,⟨L,fl,dl,cl⟩⟩ := lift_flat cf loc planes lines
  obtain ⟨dense,op⟩ := disk_regular ed fp fl dp dl cp cl
  exact flat_disk_of_regular ed fp fl dp cp dense op

end
end WeakSakuma.Position
end
