module

public import CommonRestriction
public import ReflectLocal
public import ReflectBound

@[expose] public section

/-!
# Exact vanishing for directed corrections

The corrections need only vanish on the common interval. At inactive
frame points, a whole parameter neighborhood lies in the same interval.
The corrected heights are therefore supported on the at most two
active indices of the original record.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Displacement
noncomputable section
variable {K : Knot} {P I : Set Space} {t : ℝ}
    (D : ConeTest K) {x : D.S}

private theorem flat_inside (hi : SectionInterval K P I) (hp : IsClosed P)
    (mem : K.curve t ∈ I) (off : K.curve t ∉ K.activeImage P) :
    ∀ᶠ s in 𝓝 t, K.curve s ∈ I := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp] at off
  have flat : t ∈ interior (K.curve ⁻¹' P) :=
    by_contra fun o => off ⟨hi.on_plane mem,o⟩
  obtain ⟨a,b,h,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp flat)
  obtain ⟨u,_,_,repr,_⟩ := hi
  have part : IsPreconnected (K.curve '' Ioo a b) :=
    isPreconnected_Ioo.image _ K.continuous.continuousOn
  have inside : K.curve '' Ioo a b ⊆ range K.curve ∩ P := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨mem_range_self _,sub hv⟩
  rw [repr] at mem
  rw [repr,connectedComponentIn_eq mem]
  filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
  exact part.subset_connectedComponentIn (mem_image_of_mem _ h) inside (mem_image_of_mem _ hs)

theorem inactive_zero (E : PlaneEquation P) (sec : SectionInterval K P I)
    (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) :
    ∀ᶠ z in 𝓝 x.val, ∀ i, K.curve (D.time x.val i) ∉ K.activeImage P →
      ∀ r : Space → ℝ, (∀ y ∈ I, r y = 0) → D.heights E (fun _ => r) z i = 0 := by
  have hp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  rw [eventually_all]
  intro i
  by_cases act : K.curve (D.time x.val i) ∈ K.activeImage P
  · exact .of_forall (fun _ out => (out act).elim)
  have hit (e : i = 0 ∨ i = 5) :
      ∀ᶠ z in 𝓝 x.val, ∀ r : Space → ℝ, D.heights E (fun _ => r) z i = 0 := by
    rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp] at act
    have flat : D.time x.val i ∈ interior (K.curve ⁻¹' P) :=
      by_contra fun o => act ⟨on _,o⟩
    filter_upwards [((D.time_cont i).tendsto _).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp flat))] with z hz r
    change K.curve (D.time z i) ∈ P at hz
    rw [E.plane] at hz
    have eq : E.H (K.curve (D.time z i)) = E.d := hz
    rcases e with rfl|rfl <;> simp [heights,eq,addHeight]
  by_cases atHit : i = 0 ∨ i = 5
  · exact (hit atHit).mono fun z hz _ r _ => hz r
  have inI : K.curve (D.time x.val i) ∈ I := by
    fin_cases i
    · exact (atHit (by decide)).elim
    · exact inside 1
    · exact inside 3
    · exact inside 2
    · exact inside 0
    exact (atHit (by decide)).elim
  filter_upwards [((D.time_cont i).tendsto _).eventually (flat_inside sec hp inI act)]
    with z hz _ r hr
  have p := sec.on_plane hz
  rw [E.plane] at p
  have eq : E.H (K.curve (D.time z i)) = E.d := p
  have zero := hr _ hz
  rw [heights,eq,sub_self,zero_add]
  fin_cases i <;> first | rfl | exact zero

theorem no_new_near (E : PlaneEquation P) (sec : SectionInterval K P I)
    (reg : D.Regular) (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, ∀ r : Space → ℝ, (∀ y ∈ I, r y = 0) →
      D.AdjustedHits E.n (fun _ => r) (fun _ _ => 0) 1 z →
      ∀ i, D.heights E (fun _ => r) z i = 0 := by
  have real := reg.real _ x.property
  obtain ⟨i,j,ne,cov⟩ := cone_two_active E.plane on sp modelToCyclic modelToCyclic_injective
  have indep := (det_tendsto (D.cols_cont_at real i).tendsto
    (D.cols_cont_at real j).tendsto).eventually_ne (D.cols_independent real i j ne)
  filter_upwards [D.adjusted_mix E real (reg.interior _ x.property),indep,
    D.inactive_zero E sec inside on] with z mixz ind vanish r hr hit
  have zero : mix (D.cols z) (D.heights E (fun _ => r) z) = 0 := by
    simpa only [div_one,target,map_zero,zero_div,Prod.mk_zero_zero] using
      mixz _ _ 1 one_pos hit
  refine vanishing_pair ne ind ?_ zero
  intro l nz
  have active : K.curve (D.time x.val l) ∈ K.activeImage P :=
    by_contra fun off => nz (vanish l off r hr)
  have plane : P = {y | E.H y - E.d = 0} := by simp only [E.plane,sub_eq_zero]
  have mem : E.H (K.curve (D.time x.val l)) - E.d = 0 := by
    have hl : K.curve (D.time x.val l) ∈ P := on _
    rwa [plane] at hl
  rw [plane,K.curve_mem_activeImage_zero_iff (h := fun y => E.H y - E.d) mem] at active
  exact cov _ active

end
end Tame.Ray.Box.ConeTest
