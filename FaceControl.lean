module
public import WholePair

/-!
# Control on the closed triangles around a collision

Every face containing an interior collision has movable vertices when
the protected collar is respected. Two faces above a double point cannot
share a vertex. If they did, uniqueness of lifts, starting at that vertex,
would identify the two source points.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section
variable {V X : Type} [Fintype V] {K : Tower.Complex V} {S T : Finset V}

def coeffs (x : V → ℝ) : Finset V := Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem coeffs_mem {x : V → ℝ} {i : V} : i ∈ coeffs x ↔ x i ≠ 0 := by
  simp [coeffs]

def facetsAt (K : Tower.Complex V) (x : V → ℝ) :=
  {S : Finset V | S.card = 3 ∧ coeffs x ⊆ S ∧ present K S}

theorem core_of_coeffs {x : V → ℝ} (h : x ∈ K.points) (sub : coeffs x ⊆ S) :
    x ∈ K.core S :=
  ⟨h,fun _ hi => by_contra (fun n => hi (sub (coeffs_mem.mpr n)))⟩

def unitVertex (i : V) : V → ℝ := fun j => if j = i then 1 else 0

theorem unit_core (s : present K S) {i : V} (hi : i ∈ S) : unitVertex i ∈ K.core S := by
  obtain ⟨z,hz,supp⟩ := s
  have off {j : V} (h : j ∉ S) : unitVertex i j = 0 :=
    if_neg fun (e : j = i) => h (e.symm ▸ hi)
  refine ⟨K.face _ hz _ ?_ ?_ (fun j hj => off fun h => supp j h hj),fun _ h => off h⟩
  · intro j
    unfold unitVertex
    split <;> norm_num
  · simp [unitVertex]

theorem face_near (s : present K S) (x : ↥K.points) (hx : x.val ∈ K.core S)
    {i : V} (hi : i ∈ S) {U : Set ↥K.points} (near : U ∈ 𝓝 x) :
    ∃ y ∈ U, y.val i ≠ 0 := by
  obtain ⟨O,hO,op,mem⟩ := mem_nhds_iff.mp near
  obtain ⟨B,bo,eq⟩ := isOpen_induced_iff.mp op
  rw [← eq] at hO mem
  have cl : x.val ∈ closure (openSegment ℝ x.val (unitVertex i)) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨_,hb,a,b,ha,hb',hab,rfl⟩ := (mem_closure_iff.mp cl) B bo mem
  have cy := core_convex s hx (unit_core s hi) ha.le hb'.le hab
  refine ⟨⟨_,cy.1⟩,hO hb,?_⟩
  change (a • x.val + b • unitVertex i) i ≠ 0
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unitVertex,if_true,mul_one]
  exact (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (K.nonneg _ x.property i)) hb').ne'

variable [TopologicalSpace X] [T2Space X]

omit [TopologicalSpace X] [T2Space X] in
theorem disjoint_faces (e : StandardDisk ≃ₜ ↥K.points) {g : StandardDisk → X} {q : X → R3}
    (v : V → R3) (loc : IsLocallyInjective (q ∘ g))
    (linear : ∀ z, q (g z) = affine v (e z))
    (s : present K S) (t : present K T)
    {z w : StandardDisk} (ne : z ≠ w) (eq : g z = g w)
    (hs : (e z).val ∈ K.core S) (ht : (e w).val ∈ K.core T) : Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  let A := facePair K v S T
  letI : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp
    (facePair_convex v s t).isPreconnected
  let a : ↥A → ↥K.points := fun p => ⟨p.val.1,p.property.1.1⟩
  let b : ↥A → ↥K.points := fun p => ⟨p.val.2,p.property.2.1.1⟩
  have ca : Continuous a := continuous_subtype_val.fst.subtype_mk _
  have cb : Continuous b := continuous_subtype_val.snd.subtype_mk _
  have same : (q ∘ g) ∘ (e.symm ∘ a) = (q ∘ g) ∘ (e.symm ∘ b) := by
    funext p
    simp only [comp_apply,linear,e.apply_symm_apply]
    exact p.property.2.2
  let d : ↥A := ⟨(unitVertex i,unitVertex i),unit_core s hi,unit_core t hj,rfl⟩
  have lifts := (T2Space.isSeparatedMap (q ∘ g)).eq_of_comp_eq loc
    (e.symm.continuous.comp ca) (e.symm.continuous.comp cb) same d rfl
  let p : ↥A := ⟨((e z).val,(e w).val),hs,ht,
    (linear z).symm.trans ((congrArg q eq).trans (linear w))⟩
  have h : e.symm (e z) = e.symm (e w) := congrFun lifts p
  exact ne (by simpa using h)

variable {p : ConnectedCover X} {a : WeakSakuma.T → X} {U : Set X}
  {q : X → R3} {D E : Upstairs p a U} (M : Mesh q D)

def Mesh.Protected (E : Upstairs p a U) : Prop :=
  ∀ z w : StandardDisk, M.b ≤ ‖z.val‖ → E.shadow z = E.shadow w → z = w

omit [T2Space X] in
theorem Mesh.movable (z : StandardDisk) (hz : ‖z.val‖ < M.b)
    {S : Finset M.V} (h : S ∈ facetsAt M.K (M.coord z).val) : (↑S : Set M.V) ⊆ M.W := by
  have op : IsOpen {x : ↥M.K.points | ‖(M.coord.symm x).val‖ < M.b} :=
    isOpen_lt M.coord.symm.continuous.subtype_val.norm continuous_const
  have mem : ‖(M.coord.symm (M.coord z)).val‖ < M.b := by simpa
  intro i hi
  obtain ⟨y,hy,hv⟩ := face_near h.2.2 (M.coord z)
    (core_of_coeffs (M.coord z).property h.2.1) hi (op.mem_nhds mem)
  exact M.free _ hy _ (by rwa [M.coord.apply_symm_apply])

end
end WeakSakuma.Position
end
