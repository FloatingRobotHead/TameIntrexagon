module

public import Tame.TorusBase
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Recovering ambient knot type from one diagram

Adapted from Trefoil/DiagramLift, InscribedTrefoilWithHole and
StandardTorusDiagramLift of the Fixed_Return project. Scale each vertical
fiber by a positive number, then translate it. Tietze extension allows
both changes to depend continuously on the projected point.
-/
namespace Tame.Diagram
open Set Topology
private theorem continuous_planar : Continuous planar := by unfold planar; fun_prop

private theorem vertical_motion (L B : C(Plane,ℝ)) (S : Set Space) :
    AmbientIsotopic S ((fun x => liftPoint (planar x) (Real.exp (L (planar x))*x 2+B (planar x))) '' S) := by
  let F (t : Time) (x : Space) := liftPoint (planar x)
    (Real.exp (t.val*L (planar x))*x 2+t.val*B (planar x))
  let G (t : Time) (x : Space) := liftPoint (planar x)
    ((x 2-t.val*B (planar x))/Real.exp (t.val*L (planar x)))
  have ch : Continuous (fun z : Time × Space => planar z.2) := continuous_planar.comp continuous_snd
  have cf : Continuous (fun z : Time × Space => F z.1 z.2) := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k
    fin_cases k <;> simp <;> fun_prop
  have cg : Continuous (fun z : Time × Space => G z.1 z.2) := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k
    fin_cases k <;> simp <;> fun_prop (disch := intro; positivity)
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := F t
    invFun := G t
    left_inv := fun x => by
      ext i; fin_cases i <;> simp [F,G,liftPoint,planar,Real.exp_ne_zero]
    right_inv := fun x => by
      ext i; fin_cases i <;> simp [F,G,liftPoint,planar]
      field_simp [Real.exp_ne_zero]; ring
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,cg,?_,?_⟩
  · intro x; change F _ x = x; ext i; fin_cases i <;> simp [F,planar,liftPoint]
  · apply congrArg (fun f : Space → Space => f '' S)
    funext x; change F _ x = _; simp [F]

theorem lift_same_diagram {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : C(X,Plane)) (h k : C(X,ℝ)) (sites : Finset Plane)
    (unique : ∀ u v, p u = p v → p u ∉ sites → u = v)
    (cross : ∀ b : (sites : Set Plane), ∃ i j, h i<h j ∧ k i<k j ∧
      ∀ u, p u=b.val → u=i ∨ u=j) :
    AmbientIsotopic (range (fun u => liftPoint (p u) (h u)))
      (range (fun u => liftPoint (p u) (k u))) := by
  classical
  choose lo hi oh ok covers using cross
  let ratio (b : (sites : Set Plane)) := (k (hi b)-k (lo b))/(h (hi b)-h (lo b))
  have pos (b) : 0 < ratio b := div_pos (sub_pos.mpr (ok b)) (sub_pos.mpr (oh b))
  let ell : C((sites : Set Plane),ℝ) := ⟨fun b => Real.log (ratio b),continuous_of_discreteTopology⟩
  obtain ⟨L,hL⟩ := ell.exists_restrict_eq sites.finite_toSet.isClosed
  have scale (b : (sites : Set Plane)) : Real.exp (L b.val) = ratio b := by
    have e := DFunLike.congr_fun hL b
    change L b.val = Real.log (ratio b) at e
    rw [e,Real.exp_log (pos b)]
  let residual : C(X,ℝ) := ⟨fun u => k u-Real.exp (L (p u))*h u,by fun_prop⟩
  let pr : C(X,range p) := ⟨Set.rangeFactorization p,p.continuous.subtype_mk _⟩
  have fact : Function.FactorsThrough residual pr := by
    intro u v eq
    have same : p u=p v := congrArg Subtype.val eq
    by_cases inSites : p u ∈ sites
    · let b : (sites : Set Plane) := ⟨p u,inSites⟩
      have uval : p u = b.val := rfl
      have vval : p v = b.val := same.symm
      have e : k (hi b)-k (lo b) = ratio b*(h (hi b)-h (lo b)) := by
        simp [ratio,(sub_pos.mpr (oh b)).ne']
      change k u-Real.exp (L (p u))*h u=k v-Real.exp (L (p v))*h v
      rw [uval,vval,scale b]
      rcases covers b u uval with U|U <;> rcases covers b v vval with V|V <;> rw [U,V] <;> linarith
    · exact congrArg _ (unique u v same inSites)
  have quot : IsQuotientMap pr := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩) pr.continuous
  let res := quot.lift residual fact
  obtain ⟨B,hB⟩ := res.exists_restrict_eq (isCompact_range p.continuous).isClosed
  have values (u : X) : B (p u) = residual u := by
    exact (DFunLike.congr_fun hB (pr u)).trans (DFunLike.congr_fun (quot.lift_comp residual fact) u)
  have iso := vertical_motion L B (range (fun u => liftPoint (p u) (h u)))
  rw [← range_comp] at iso
  convert iso using 1
  apply congrArg range
  funext u
  simp [liftPoint,planar,values,residual]

end Tame.Diagram

namespace Tame.OneHole
open Set Diagram Real
noncomputable section

private noncomputable def doubleSites (m : Bool) : Set Plane :=
  {p | ∃ x y : torusTrefoil m, planar x.val=p ∧ planar y.val=p ∧ x≠y}

private theorem sites_finite (m : Bool) : (doubleSites m).Finite := by
  classical
  apply (toFinite ({torusScreen (π/6),torusScreen (π/2),torusScreen (5*π/6)} : Set Plane)).subset
  rintro p ⟨x,y,hx,hy,ne⟩
  obtain ⟨s,hs,es⟩ := ref_param x
  obtain ⟨t,ht,et⟩ := ref_param y
  have a : torusScreen s=p := (congrArg planar es).trans hx
  have b : torusScreen t=p := (congrArg planar et).trans hy
  have test {u v : ℝ} (hu : 0≤u) (hv : v<2*π) (ord : u<v)
      (e : torusScreen u=torusScreen v) (hp : torusScreen u=p) :
      p ∈ ({torusScreen (π/6),torusScreen (π/2),torusScreen (5*π/6)}:Set Plane) := by
    rcases ((torus_double_points hu hv ord).mp e).2 with rfl|rfl|rfl <;> simp [←hp]
  rcases lt_trichotomy s t with h|rfl|h
  · exact test hs.1 ht.2 h (a.trans b.symm) a
  · exact (ne (Subtype.ext (es.symm.trans et))).elim
  · exact test ht.1 hs.2 h (b.trans a.symm) b

private theorem radius_at_double {m : Bool} {p : Plane} (hp : p∈doubleSites m) :
    p.1^2+p.2^2=4 := by
  obtain ⟨x,y,hx,hy,ne⟩ := hp
  obtain ⟨s,hs,es⟩ := ref_param x
  obtain ⟨t,ht,et⟩ := ref_param y
  have a : torusScreen s=p := (congrArg planar es).trans hx
  have b : torusScreen t=p := (congrArg planar et).trans hy
  have f (u : ℝ) : (torusScreen u).1^2+(torusScreen u).2^2=(radius u)^2 := by
    simp [torusScreen,mul_pow,←mul_add,cos_sq_add_sin_sq]
  have test {u v : ℝ} (hu : 0≤u) (hv : v<2*π) (ord : u<v)
      (e : torusScreen u=torusScreen v) (h : torusScreen u=p) : p.1^2+p.2^2=4 := by
    rw [←h,f]
    rcases ((torus_double_points hu hv ord).mp e).2 with rfl|rfl|rfl <;>
      norm_num [radius,show 3*(π/6)=π/2 by ring,show 3*(π/2)=π/2+π by ring,
        show 3*(5*π/6)=π/2+2*π by ring,cos_add_pi,cos_add_two_pi]
  rcases lt_trichotomy s t with h|rfl|h
  · exact test hs.1 ht.2 h (a.trans b.symm) a
  · exact (ne (Subtype.ext (es.symm.trans et))).elim
  · exact test ht.1 hs.2 h (b.trans a.symm) b

private theorem double_height {m : Bool} {p : Plane} (hp : p∈doubleSites m)
    (x : torusTrefoil m) (hx : planar x.val=p) : x.val 2 = -1 ∨ x.val 2 = 1 := by
  obtain ⟨t,ht,eq⟩ := ref_param x
  have e : torusScreen t=p := (congrArg planar eq).trans hx
  have r := radius_at_double hp
  rw [←e] at r
  have tr : (radius t)^2=4 := by
    simpa [torusScreen,mul_pow,←mul_add,cos_sq_add_sin_sq] using r
  have pos : 0<radius t := by dsimp [radius]; linarith [neg_one_le_cos (3*t)]
  have zero : cos (3*t)=0 := by dsimp [radius] at tr pos; nlinarith
  have sq := sin_sq_add_cos_sq (3*t)
  rw [zero] at sq
  have z : sin (3*t) = -1 ∨ sin (3*t)=1 := by
    apply or_iff_not_imp_left.mpr; intro n; rcases lt_or_gt_of_ne n with h|h <;> nlinarith [sq]
  rw [←eq]
  cases m <;> rcases z with h|h <;> simp [refPoint,liftPoint,torusHeight,h]

private theorem xyz {x y : Space} (p : planar x=planar y) (h : x 2=y 2) : x=y := by
  ext i; fin_cases i
  · exact congrArg Prod.fst p
  · exact congrArg Prod.snd p
  · exact h

theorem isotopic_of_torus_height (m : Bool) (h : C(torusTrefoil m,ℝ))
    (order : ∀ x y : torusTrefoil m, planar x.val=planar y.val →
        x.val 2 < y.val 2 → h x < h y) :
    AmbientIsotopic (range (fun x : torusTrefoil m => liftPoint (planar x.val) (h x))) (torusTrefoil m) := by
  classical
  let X := torusTrefoil m
  let p : C(X,Plane) := ⟨fun x => planar x.val, ((show Continuous planar by unfold planar; fun_prop).comp continuous_subtype_val)⟩
  let z : C(X,ℝ) := ⟨fun x => x.val 2, (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.comp continuous_subtype_val⟩
  let sites := (sites_finite m).toFinset
  have unique (x y : X) (eq : p x=p y) (off : p x∉sites) : x=y := by
    by_contra ne
    exact off ((sites_finite m).mem_toFinset.mpr ⟨x,y,rfl,eq.symm,ne⟩)
  have cross (b : (sites:Set Plane)) : ∃ i j, h i < h j ∧ z i<z j ∧ ∀ u, p u=b.val → u=i ∨ u=j := by
    have bad := (sites_finite m).mem_toFinset.mp b.property
    obtain ⟨x,y,hx,hy,ne⟩ := bad
    have different : x.val 2 ≠ y.val 2 := fun e => ne (Subtype.ext (xyz (hx.trans hy.symm) e))
    have build (i j : X) (hi : p i=b.val) (hj : p j=b.val) (less : i.val 2<j.val 2) :
        ∃ i j, h i < h j ∧ z i<z j ∧ ∀ u, p u=b.val → u=i ∨ u=j := by
      have hb := (sites_finite m).mem_toFinset.mp b.property
      have zi := double_height hb i hi
      have zj := double_height hb j hj
      have low : i.val 2 = -1 := by rcases zi with e|e <;> rcases zj with g|g <;> linarith
      have high : j.val 2 = 1 := by rcases zi with e|e <;> rcases zj with g|g <;> linarith
      refine ⟨i,j,order i j (hi.trans hj.symm) less,less,?_⟩
      intro u hu
      rcases double_height hb u hu with e|e
      · exact Or.inl (Subtype.ext (xyz (hu.trans hi.symm) (e.trans low.symm)))
      · exact Or.inr (Subtype.ext (xyz (hu.trans hj.symm) (e.trans high.symm)))
    rcases lt_or_gt_of_ne different with h|h
    · exact build x y hx hy h
    · exact build y x hy hx h
  have ref : range (fun x : X => liftPoint (p x) (z x)) = torusTrefoil m := by
    have e (x : X) : liftPoint (p x) (z x)=x.val := by ext i; fin_cases i <;> rfl
    ext y; constructor
    · rintro ⟨x,rfl⟩
      change liftPoint (p x) (z x) ∈ torusTrefoil m
      rw [e x]
      exact x.property
    · intro hy; exact ⟨⟨y,hy⟩,e _⟩
  change AmbientIsotopic (range (fun x : X => liftPoint (p x) (h x))) (torusTrefoil m)
  have fin := lift_same_diagram p h z sites unique cross
  rw [ref] at fin
  exact fin

end
end Tame.OneHole
