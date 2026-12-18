module
public import RawChart
public import PatchLift
public import TubeEmbedding
public import LocalTube

/-!
# Lifting two transverse strips

Only local injectivity along the central circle is tested in Euclidean
coordinates. The product in three-space can intersect itself away from
each of those local tests, even along the central circle. Upstairs the
compact center is simple, so the lifted chart embeds after shrinking.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
  {γ η : T → StandardDisk} {U : Set X}

structure ProjectedGerm (q : X → R3) (f : StandardDisk → X) (γ η : T → StandardDisk) where
  A : T × I → StandardDisk
  B : T × I → StandardDisk
  ca : Continuous A
  cb : Continuous B
  start : ∀ s, A (s,halfLevel) = γ s
  other : range (fun s => B (s,halfLevel)) = range η
  seam : ∀ s, f (B (s,halfLevel)) = f (γ s)
  k : T × I × I → R3
  ck : Continuous k
  hor : ∀ s u, k (s,u,halfLevel) = q (f (A (s,u)))
  vert : ∀ s v, k (s,halfLevel,v) = q (f (B (s,v)))
  loc : ∀ s, ∃ V ∈ 𝓝 (s,halfLevel,halfLevel), InjOn k V

theorem ProjectedGerm.patch (G : ProjectedGerm q f γ η)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (emb : IsEmbedding (f ∘ γ)) (sub : range (f ∘ γ) ⊆ U) :
    Nonempty (CrossingPatch f γ η) := by
  obtain ⟨a,ea,ah,la⟩ := loc_tube G.loc
  let k : T × I × I → R3 := fun p => G.k (p.1,a p.2.1,a p.2.2)
  have ck : Continuous k := G.ck.comp
    (continuous_fst.prodMk ((ea.continuous.comp continuous_snd.fst).prodMk
      (ea.continuous.comp continuous_snd.snd)))
  have eq (s) : k (s,halfLevel,halfLevel) = q ((f ∘ γ) s) := by
    simp only [k,ah,G.hor,G.start,comp_apply]
  obtain ⟨r,j,er,rh,cj,jh,proj⟩ := lift_tube home op emb.continuous
    (fun s => sub (mem_range_self s)) ck eq
  let R : T × I × I → T × I × I := Prod.map id (Prod.map r r)
  have eR : IsEmbedding R := IsEmbedding.id.prodMap (er.prodMap er)
  have lj : IsLocallyInjective j := by
    intro z
    obtain ⟨V,hV,hz,iv⟩ := la (R z)
    refine ⟨R ⁻¹' V,hV.preimage eR.continuous,hz,?_⟩
    intro x hx y hy hxy
    have e : k (R x) = k (R y) :=
      (proj x.1 x.2.1 x.2.2).symm.trans ((congrArg q hxy).trans (proj y.1 y.2.1 y.2.2))
    exact eR.injective (iv hx hy e)
  obtain ⟨b,eb,bh,ej⟩ := embed_tube cj lj (by
    intro s t h
    simp only [jh] at h
    exact emb.injective h)
  let J : T × I × I → X := fun p => j (p.1,b p.2.1,b p.2.2)
  let w := a ∘ r ∘ b
  have cw : Continuous w := ea.continuous.comp (er.continuous.comp eb.continuous)
  have wh : w halfLevel = halfLevel := by simp only [w,comp_apply,ah,rh,bh]
  let A := G.A ∘ Prod.map (id : T → T) w
  let B := G.B ∘ Prod.map (id : T → T) w
  have ca : Continuous A := G.ca.comp (continuous_id.prodMap cw)
  have cb : Continuous B := G.cb.comp (continuous_id.prodMap cw)
  have start (s) : A (s,halfLevel) = γ s := by
    change G.A (s,w halfLevel) = γ s
    rw [wh,G.start]
  have other (s) : B (s,halfLevel) = G.B (s,halfLevel) := by
    change G.B (s,w halfLevel) = _
    rw [wh]
  have mid (s) : J (s,halfLevel,halfLevel) = f (γ s) := by
    simp only [J,bh,jh,comp_apply]
  have hor (s u) : J (s,u,halfLevel) = f (A (s,u)) := by
    have eqn : q ∘ (fun t => J (s,t,halfLevel)) = q ∘ (fun t => f (A (s,t))) := by
      funext t
      simp only [comp_apply,J,bh,proj,k,rh,ah,G.hor]
      rfl
    exact congrFun ((T2Space.isSeparatedMap q).eq_of_comp_eq loc
      (ej.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (cf.comp (ca.comp (continuous_const.prodMk continuous_id))) eqn halfLevel
      (by change J (s,halfLevel,halfLevel) = f (A (s,halfLevel)); rw [mid,start])) u
  have vert (s v) : J (s,halfLevel,v) = f (B (s,v)) := by
    have eqn : q ∘ (fun t => J (s,halfLevel,t)) = q ∘ (fun t => f (B (s,t))) := by
      funext t
      simp only [comp_apply,J,bh,proj,k,rh,ah,G.vert]
      rfl
    exact congrFun ((T2Space.isSeparatedMap q).eq_of_comp_eq loc
      (ej.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (cf.comp (cb.comp (continuous_const.prodMk continuous_id))) eqn halfLevel
      (by change J (s,halfLevel,halfLevel) = f (B (s,halfLevel)); rw [mid,other,G.seam])) v
  refine ⟨⟨A,B,?_,?_,congrArg range (funext start),
    (congrArg range (funext other)).trans G.other,J,ej,hor,vert⟩⟩
  · apply (ca.isClosedEmbedding ?_).isEmbedding
    rintro ⟨s,u⟩ ⟨t,v⟩ h
    have d := ej.injective ((hor s u).trans ((congrArg f h).trans (hor t v).symm))
    exact congrArg (fun p : T × I × I => (p.1,p.2.1)) d
  · apply (cb.isClosedEmbedding ?_).isEmbedding
    rintro ⟨s,u⟩ ⟨t,v⟩ h
    have d := ej.injective ((vert s u).trans ((congrArg f h).trans (vert t v).symm))
    exact congrArg (fun p : T × I × I => (p.1,p.2.2)) d

end
end WeakSakuma
end
