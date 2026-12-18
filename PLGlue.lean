module
public import PLFace
public import PLArc

/-!
# Pasting piecewise linear faces along an arc

Place each copy on a half of the same square, identifying their
bottom edges. The two inverse coordinate maps agree after folding
the second coordinate with an absolute value. Thus the pasted map
still selects from finitely many affine formulas.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function HalfSquare Metric
noncomputable section

private def unfoldHalf (x : Plane) : Plane := (x.1,2 * |x.2| - 1)

private theorem unfoldHalf_eq (b : Bool) (x : Box) : unfoldHalf (half b x).val = x.val := by
  obtain ⟨l,_⟩ := abs_le.mp (bounds.mp x.property).2
  have hn : 0 ≤ (1 + x.val.2) / 2 := by linarith
  have sg : |HalfSquare.sign b| = 1 := by cases b <;> simp [HalfSquare.sign]
  apply Prod.ext
  · rfl
  change 2 * |HalfSquare.sign b * ((1 + x.val.2) / 2)| - 1 = x.val.2
  rw [abs_mul,sg,one_mul,abs_of_nonneg hn]
  ring

private theorem unfoldHalf_slab : MapsTo unfoldHalf slab slab := by
  intro x hx
  have m : x ∈ closedBall (0 : Plane) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact hx
  obtain ⟨b,p,hp⟩ := half_cover ⟨x,m⟩
  have eq := unfoldHalf_eq b p
  rw [hp] at eq
  change ‖unfoldHalf x‖ ≤ 1
  rw [show unfoldHalf x = p.val from eq]
  simpa only [mem_closedBall,dist_zero_right] using p.property

theorem BoxForm.paste {u v f : Box → R3} (bu : BoxForm u) (bv : BoxForm v)
    (lo : ∀ p, f (half true p) = u p) (hi : ∀ p, f (half false p) = v p) :
    BoxForm f := by
  classical
  obtain ⟨a,fa,ea⟩ := bu
  obtain ⟨b,fb,eb⟩ := bv
  have fst : FiniteAffine slab (fun x => (unfoldHalf x).1) := FiniteAffine.fst _
  have snd : FiniteAffine slab (fun x => (unfoldHalf x).2) :=
    ((FiniteAffine.snd _).abs.smul 2).sub (FiniteAffine.const _ 1)
  let d (x : Plane) := if h : x ∈ closedBall (0 : Plane) 1 then f ⟨x,h⟩ else 0
  have eq (x : Box) : d x.val = f x := dif_pos x.property
  have cases' (x : Plane) (hx : x ∈ slab) :
      d x = (a ∘ unfoldHalf) x ∨ d x = (b ∘ unfoldHalf) x := by
    have m : x ∈ closedBall (0 : Plane) 1 := by
      rw [mem_closedBall,dist_zero_right]
      exact hx
    change d (⟨x,m⟩ : Box).val = (a ∘ unfoldHalf) (⟨x,m⟩ : Box).val ∨
      d (⟨x,m⟩ : Box).val = (b ∘ unfoldHalf) (⟨x,m⟩ : Box).val
    obtain ⟨j,p,hp⟩ := half_cover ⟨x,m⟩
    rw [← hp,eq,comp_apply,comp_apply,unfoldHalf_eq]
    cases j
    · exact .inr ((hi p).trans (eb p).symm)
    exact .inl ((lo p).trans (ea p).symm)
  have ca := form_comp fa unfoldHalf_slab fst snd
  have cb := form_comp fb unfoldHalf_slab fst snd
  have sel (π : R3 → ℝ) (x : Plane) (hx : x ∈ slab) :
      π (d x) = π ((a ∘ unfoldHalf) x) ∨ π (d x) = π ((b ∘ unfoldHalf) x) :=
    (cases' x hx).imp (congrArg π) (congrArg π)
  exact ⟨d,⟨ca.1.either cb.1 (sel Prod.fst),
    ca.2.1.either cb.2.1 (sel (fun w => w.2.1)),
    ca.2.2.either cb.2.2 (sel (fun w => w.2.2))⟩,eq⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] {q : X → R3}
    {U B V D R : Set X}

omit [TopologicalSpace X] [T2Space X] in
private theorem rim_image {f : Box → X} :
    range (f ∘ edge) = f '' {p : Box | ‖p.val‖ = 1} := by
  rw [range_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨r,rfl⟩
    simpa only [mem_sphere,dist_zero_right,mem_setOf,edge] using r.property
  exact fun h => ⟨⟨p.val,by rw [mem_sphere,dist_zero_right]; exact h⟩,rfl⟩

theorem PLFace.glue_arc (h : PLFace q U B) (k : PLFace q V D)
    (inj : InjOn q (U ∪ V)) (d : ArcData U B V D R) (pl : SideForm (q ∘ d.arc)) :
    PLFace q (U ∪ V) R := by
  obtain ⟨u,eu,ru,bu,pu,au⟩ := PLFace.align h (inj.mono subset_union_left) d.emb
    (fun _ m => (d.shared m).1) pl
  obtain ⟨v,ev,rv,bv,pv,av⟩ := PLFace.align k (inj.mono subset_union_right) d.emb
    (fun _ m => (d.shared m).2) pl
  have seam (x) : u (edge (bottom x)) = v (edge (bottom x)) := (au x).trans (av x).symm
  have cross (p r) (e : u p = v r) : ∃ x, p = edge (bottom x) ∧ r = edge (bottom x) := by
    have mem : u p ∈ U ∩ V := ⟨ru ▸ mem_range_self p,by rw [e,← rv]; exact mem_range_self r⟩
    rw [d.meet] at mem
    obtain ⟨x,hx⟩ := mem
    exact ⟨x,eu.injective ((au x).trans hx).symm,
      ev.injective (e.symm.trans ((av x).trans hx).symm)⟩
  obtain ⟨f,ef,lo,hi⟩ := HalfSquare.paste u v eu.continuous ev.continuous eu.injective
    ev.injective seam cross
  refine ⟨f,ef,?_,?_,pu.paste pv (fun p => congrArg q (lo p)) (fun p => congrArg q (hi p))⟩
  · rw [← ru,← rv]
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨b,w,rfl⟩ := half_cover p
      cases b
      · exact .inr ⟨w,(hi w).symm⟩
      exact .inl ⟨w,(lo w).symm⟩
    rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact ⟨_,lo p⟩
    exact ⟨_,hi p⟩
  have ee : IsEmbedding edge := by
    have c : Continuous edge := continuous_subtype_val.subtype_mk _
    exact (c.isClosedEmbedding (fun x y e => Subtype.ext (congrArg (fun y : Box => y.val) e))).isEmbedding
  have result : R = (u ∘ edge) '' outer ∪ (v ∘ edge) '' outer := by
    rw [outer_image (eu.isEmbedding.comp ee),outer_image (ev.isEmbedding.comp ee),bu,bv,
      show (u ∘ edge) ∘ bottom = d.arc from funext au,
      show (v ∘ edge) ∘ bottom = d.arc from funext av]
    exact d.result.trans union_diff_distrib
  rw [rim_image,result]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,w,rfl⟩ := half_cover p
    obtain ⟨r,hr,rfl⟩ := (on_outer b w).mp hp
    cases b
    · exact .inr ⟨r,hr,(hi _).symm⟩
    exact .inl ⟨r,hr,(lo _).symm⟩
  rintro (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)
  · exact ⟨_,(on_outer true _).mpr ⟨r,hr,rfl⟩,lo _⟩
  exact ⟨_,(on_outer false _).mpr ⟨r,hr,rfl⟩,hi _⟩

end
end WeakSakuma.Terminal
end
