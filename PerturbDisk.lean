module
public import AffineOpen
public import RelativeLift
public import Reduction

/-!
# Relative general position upstairs

Move only vertices whose whole stars lie in the chosen compact set.
The Euclidean perturbation lifts through local charts, remains an
embedding, and can be required to lie in any compact-open neighborhood.
At a double point the two supporting faces have no common vertex.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower StarGraph
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} [TopologicalSpace X] [T2Space X]

theorem perturb_embedding {q : X → R3} (cq : Continuous q) (loc : IsLocallyInjective q)
    {U : Set X} (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (f : C(↥K.points,X)) (inj : Injective f) (p : V → R3) (aff : ∀ x, q (f x) = affine p x)
    {B : Set ↥K.points} (compact : IsCompact B) (inside : MapsTo f B U)
    {W : Set V} (fixed : ∀ x : ↥K.points, x ∉ B → ∀ i ∈ W, x.val i = 0)
    {N : Set C(↥K.points,X)} (on' : IsOpen N) (mem : f ∈ N) :
    ∃ g ∈ N, IsClosedEmbedding g ∧ EqOn g f Bᶜ ∧ MapsTo g B U ∧
      ∃ r : V → R3, EqOn r p Wᶜ ∧ Generic W r ∧ ∀ x, q (g x) = affine r x := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨S,os,ms,emb⟩ := stable loc inj
  obtain ⟨L,ol,ml,lift⟩ := Perturb.relative_lift cq home op f compact inside
    (on'.inter os) (show f ∈ N ∩ S from ⟨mem,ms⟩)
  have eq : (⟨q ∘ f,cq.comp f.continuous⟩ : C(↥K.points,R3)) = realization K p :=
    ContinuousMap.ext aff
  rw [eq] at ml
  obtain ⟨r,gen,mr,same,fix⟩ := general_near W p ol ml
  obtain ⟨g,⟨mg,sg⟩,proj,hg,hb⟩ := lift _ mr
    (fun x hx => (fix x (fixed x hx)).trans (aff x).symm)
  have gg : ∀ x, q (g x) = affine r x := congrFun proj
  exact ⟨g,mg,emb g sg r gg,hg,hb,r,same,gen,gg⟩

theorem no_common_vertex {q : X → R3} (loc : IsLocallyInjective q)
    {g : ↥K.points → X} (cg : Continuous g) (ig : Injective g)
    {r : V → R3} (aff : ∀ x, q (g x) = affine r x)
    {x y : ↥K.points} (ne : x ≠ y) (eq : q (g x) = q (g y)) :
    (x,y) ∈ separated K := by
  classical
  intro i
  by_contra! bad
  let u : V → ℝ := fun j => if i = j then 1 else 0
  have sub (w : ↥K.points) (h : w.val i ≠ 0) (j) (hj : w.val j = 0) : u j = 0 :=
    if_neg (fun e : i = j => h (e.symm ▸ hj))
  let z : ↥K.points := ⟨u,K.face _ x.property _ (fun j => by unfold u; split <;> norm_num)
    (by simp [u]) (sub x bad.1)⟩
  have cx : Continuous (fun t => g (line x z (sub x bad.1) t)) :=
    cg.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => sub x bad.1))
  have cy : Continuous (fun t => g (line y z (sub y bad.2) t)) :=
    cg.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => sub y bad.2))
  have same : affine r x = affine r y := (aff _).symm.trans (eq.trans (aff _))
  let flip : I → I := fun t => ⟨1-t.val,sub_nonneg.mpr t.property.2,
    sub_le_self _ t.property.1⟩
  have c : Continuous flip := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have h0 : flip 0 = 1 := Subtype.ext (by simp [flip])
  have h1 : flip 1 = 0 := Subtype.ext (by simp [flip])
  have res := local_unique loc (cx.comp c) (cy.comp c)
    (by intro t; simp only [comp_apply,aff,affine_line,same])
    (by simp only [comp_apply,h0,line_one])
  exact ne (ig (by simpa only [comp_apply,h1,line_zero] using res))

section Cover
variable {p : ConnectedCover X} {a : T → X} {U : Set X}
  {D : Upstairs p a U}

omit [T2Space X] in
/-- A closed collar with no double points stays clear under small changes
of the lifted map. The deck translation keeps the diagonal out of the
closed collision test. -/
theorem clear_near (two : p.Two) (D : Upstairs p a U)
    {b : ℝ} (clear : ∀ z w : StandardDisk, b ≤ ‖z.val‖ → D.shadow z = D.shadow w → z = w) :
    ∃ N : Set C(StandardDisk,p.E), IsOpen N ∧ (⟨D.d,D.emb.continuous⟩ : C(StandardDisk,p.E)) ∈ N ∧
      ∀ g ∈ N, Injective g → ∀ z w : StandardDisk, b ≤ ‖z.val‖ →
        p.q (g z) = p.q (g w) → z = w := by
  obtain ⟨τ,_,free,proj⟩ := double_deck p.cov (other_lift two)
  let S := {s : StandardDisk × StandardDisk | b ≤ ‖s.1.val‖}
  have hs : IsCompact S := (isClosed_le continuous_const continuous_fst.subtype_val.norm).isCompact
  let left := fun x : C(StandardDisk,p.E) × StandardDisk × StandardDisk => τ (x.1 x.2.1)
  let right := fun x : C(StandardDisk,p.E) × StandardDisk × StandardDisk => x.1 x.2.2
  have op : IsOpen {x | left x ≠ right x} :=
    isOpen_ne_fun (τ.continuous.comp (continuous_eval.comp
      (continuous_fst.prodMk continuous_snd.fst)))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd))
  let d : C(StandardDisk,p.E) := ⟨D.d,D.emb.continuous⟩
  have sub : ({d} : Set C(StandardDisk,p.E)) ×ˢ S ⊆ {x | left x ≠ right x} := by
    rintro ⟨g,z,w⟩ ⟨hg,h⟩ e
    change g = d at hg
    subst g
    change τ (D.d z) = D.d w at e
    have zz := clear z w h ((proj _ _).mpr (.inr e))
    exact free _ (e.trans (congrArg D.d zz.symm))
  obtain ⟨N,_,on',_,m,n,h⟩ := generalized_tube_lemma isCompact_singleton hs op sub
  refine ⟨N,on',m rfl,fun g mg ig z w hz eq => ?_⟩
  exact ig (((proj _ _).mp eq).resolve_right (h (show (g,z,w) ∈ _ from ⟨mg,n hz⟩)))

end Cover
end
end WeakSakuma.Position
end
