module

public import HitField
public import ReflectBound
public import ConeExtension

@[expose] public section

/-!
# Continuous bounded physical displacements

A function on the frame parameters that agrees at the two copies of
the seam descends to the actual four vertices. Include the station in
the quotient, so the resulting function is jointly continuous. The
image of this compact domain is closed, and a radial retraction after
extension preserves the bound on the entire ambient space.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem identify {x y : FrameBase D.τ}
    (eq : vertices K D.w x = vertices K D.w y) (u : x.1.1.val = y.1.1.val) :
    x = y := by
  rcases le_total x.1.1.val (1/2) with h|h
  · exact Rear.vertices_inj_half K D.ht D.hw D.hs true (x₁ := x) (x₂ := y) h (u.symm.trans_le h) eq
  exact Rear.vertices_inj_half K D.ht D.hw D.hs false (x₁ := x) (x₂ := y) h (h.trans_eq u) eq

theorem eq_of_seam {Y : Type} (f : FrameBase D.τ → Y)
    (seam : ∀ d u, f (topEdge d,u) = f (bottom d,u))
    {x y : FrameBase D.τ} (eq : vertices K D.w x = vertices K D.w y) : f x = f y := by
  have edge {p q : FrameBase D.τ} (ev : vertices K D.w p = vertices K D.w q)
      (le : q.1.1.val + 1 ≤ p.1.1.val) : f p = f q := by
    have first : p.1.1.val = 1 := by linarith only [le,q.1.1.property.1,p.1.1.property.2]
    have last : q.1.1.val = 0 := by linarith only [le,q.1.1.property.1,p.1.1.property.2]
    have et : p = (topEdge p.1.2,p.2) := Prod.ext (Prod.ext (Subtype.ext first) rfl) rfl
    have eb : (bottom p.1.2,p.2) = q := D.identify ((vertices_seam K D.w p.1.2 p.2).symm.trans
      ((congrArg (vertices K D.w) et.symm).trans ev)) last.symm
    exact (congrArg f et).trans ((seam _ _).trans (congrArg f eb))
  rcases lt_or_ge x.1.1.val (y.1.1.val + 1) with h|h
  · rcases lt_or_ge y.1.1.val (x.1.1.val + 1) with r|r
    · exact congrArg f (D.identify eq
        (Rear.within K id strictMono_id (fun _ => rfl) h r (congrFun eq 0)))
    exact (edge eq.symm r).symm
  exact edge eq h

private theorem extend_on_image {X : Type} [TopologicalSpace X] [CompactSpace X]
    (p : X → FourPoints × ℝ) (cp : Continuous p) (f : X → Space) (cf : Continuous f)
    (same : ∀ x y, p x = p y → f x = f y) :
    ∃ g : FourPoints × ℝ → Space, Continuous g ∧ ∀ x, g (p x) = f x := by
  let π : C(X,range p) := ⟨rangeFactorization p,cp.rangeFactorization⟩
  let F : C(X,Space) := ⟨f,cf⟩
  have quot : IsQuotientMap π :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective π.continuous
  have fact : Function.FactorsThrough F π := fun x y h => same x y (congrArg Subtype.val h)
  letI : TietzeExtension.{0,0} Space :=
    .of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  obtain ⟨g,hg⟩ := (quot.lift F fact).exists_extension'
    (isCompact_range cp).isClosed.isClosedEmbedding_subtypeVal
  exact ⟨g,g.continuous,fun x => (congrFun hg (π x)).trans
    (DFunLike.congr_fun (quot.lift_comp F fact) x)⟩

private theorem extend_bounded {X : Type} [TopologicalSpace X] [CompactSpace X]
    (p : X → FourPoints × ℝ) (cp : Continuous p) (f : X → Space) (cf : Continuous f)
    (same : ∀ x y, p x = p y → f x = f y)
    {ε : ℝ} (he : 0 < ε) (bound : ∀ x, ‖f x‖ ≤ ε) :
    ∃ g : FourPoints × ℝ → Space, Continuous g ∧ (∀ z, ‖g z‖ ≤ ε) ∧ ∀ x, g (p x) = f x := by
  obtain ⟨g,cg,eq⟩ := extend_on_image p cp f cf same
  have pos (z) : 0 < max ε ‖g z‖ := he.trans_le (le_max_left _ _)
  refine ⟨fun z => (ε / max ε ‖g z‖) • g z,
    (continuous_const.div (continuous_const.max cg.norm) (fun z => (pos z).ne')).smul cg,?_,?_⟩
  · intro z
    rw [norm_smul_of_nonneg (div_pos he (pos z)).le,div_mul_eq_mul_div,div_le_iff₀ (pos z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) he.le
  intro x
  dsimp only
  rw [eq,max_eq_left (bound x),div_self he.ne',one_smul]

theorem physicalField (F : Bool → FrameBase D.τ → ℝ → Space)
    (seam : ∀ i d u, F i (topEdge d,u) = F i (bottom d,u))
    (cont : ∀ i, Continuous (F i).uncurry)
    {ε : ℝ} (he : 0 < ε)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖F i x s‖ ≤ ε) :
    ∃ G : Field, (∀ i, Continuous (G i)) ∧ (∀ i z, ‖G i z‖ ≤ ε) ∧
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = F i x s := by
  let p : FrameBase D.τ × Station K → FourPoints × ℝ :=
    fun x => (vertices K D.w x.1,x.2.val)
  have cp : Continuous p :=
    ((vertices_continuous K D.w).comp continuous_fst).prodMk continuous_snd.subtype_val
  let f (i : Bool) (x : FrameBase D.τ × Station K) := F i x.1 x.2.val
  have cs : Continuous (fun x : FrameBase D.τ × Station K => (x.1, x.2.val)) :=
    continuous_fst.prodMk continuous_snd.subtype_val
  have cf (i) : Continuous (f i) :=
    (cont i).comp cs
  have same (i x y) (eq : p x = p y) : f i x = f i y := by
    have v : vertices K D.w x.1 = vertices K D.w y.1 := congrArg Prod.fst eq
    have s : x.2.val = y.2.val := congrArg Prod.snd eq
    unfold f
    rw [s,D.eq_of_seam _ (seam i) v]
  choose G cg small eq using fun i => extend_bounded p cp (f i) (cf i) (same i) he
    (fun x => bound i x.1 _ x.2.property)
  exact ⟨G,cg,small,fun i x s hs => eq i (x,⟨s,hs⟩)⟩

theorem shiftField
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (n : Space) {r : Corrections} (cr : ∀ i, Continuous (r i))
    {ε : ℝ} (he : 0 < ε)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame n r i x s‖ ≤ ε) :
    ∃ G : Field, (∀ i, Continuous (G i)) ∧ (∀ i z, ‖G i z‖ ≤ ε) ∧
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = D.shiftFrame n r i x s := by
  exact D.physicalField _ (D.shiftFrame_seam n r seam) (D.shiftFrame_cont n cr) he bound

end
end Tame.Ray.Box.ConeTest
