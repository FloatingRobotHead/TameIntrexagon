module

public import MovingMarkerScale

@[expose] public section

/-!
# Recovering a strict pentagon with the third free position prescribed

The reference point witnessing strictness can be changed to the marker
after choosing the assisted position. In particular no bound on the
marker's distance from the plane is needed.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Realization Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other} (B : c.Lateral)
  {p : Fin 5 → ℝ} {i j k : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}

theorem Lateral.pinned (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Pentagon (K.curve ∘ p)) (ord : FiveOrder p)
    (plane : ∀ b, H (K.curve (p b)) = d) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ s in 𝓝 (p k), K.curve s ∈ A.P → B.F (K.curve s) ≠ B.d →
    ∃ v ∈ U, v i = p i ∧ v j = p j ∧ v k = s ∧
      (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M := by
  obtain ⟨n,hn,xn⟩ := B.unit_in_plane eqn
  obtain ⟨D,inj⟩ := line_station K c.l
  have on (b) : K.curve (p b) ∈ A.P := by rw [eqn]; exact plane b
  have mem (b) := B.exact_on _ (on b) (line b)
  have separate {r s : Fin 5} (diff : r ≠ s) : D (K.curve (p r)) ≠ D (K.curve (p s)) :=
    fun e => diff (ord.injective K (inj (mem r) (mem s) e))
  have sep : D (K.curve (p 2) - K.curve (p 0)) ≠ 0 := by
    rw [map_sub]; exact sub_ne_zero.mpr (separate (by decide))
  obtain ⟨mk⟩ := pen
  obtain ⟨h,w,hi,hj,eq2,eq3,lift⟩ := lift_marker (K.curve ∘ p) mk D n
    (i := i) (j := j) (separate ij)
  let Q := fun b => K.curve (p b) + h b • n
  have strict : StrictAt Q M := ⟨lift,lateral_span (P := K.curve ∘ p) (h := h)
    (X := B.F) (L := D) plane line off hn xn sep eq2 eq3⟩
  let V := {P : Fin 5 → Space | (∀ b, H (P b)=d) → StrictAt P M}
  have hv : V ∈ 𝓝 Q := strict.open_in_plane off
  filter_upwards [B.pinned_scale h n hi hj ki kj on line ac U V hu hv] with s pick ins nz
  obtain ⟨r,v,pr,vu,vi,vj,vk,pv,res⟩ := pick ins nz
  have orig (b) : H (K.curve (v b)) = d := by
    have h := pv b
    rw [eqn] at h
    exact h
  have scaled (b) : H (scale B.F B.d n r⁻¹ (K.curve (v b))) = d := by
    change H (K.curve (v b) + _ • n) = d
    simp [hn,orig]
  exact ⟨v,vu,vi,vj,vk,orig,StrictAt.undo (P := K.curve ∘ v)
    (X := B.F) (a := B.d) (res scaled) orig off hn xn pr⟩

theorem Lateral.access_closure (free : c.freeLine) {t : ℝ}
    (h : t ∈ closure (interior (K.curve ⁻¹' A.P))) :
    ∃ᶠ s in 𝓝 t, K.curve s ∈ A.P ∧ B.F (K.curve s) ≠ B.d := by
  apply lateral_access h
  intro U op ne bad
  obtain ⟨u,hu⟩ := ne
  obtain ⟨x,y,⟨lt,lt'⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hu)
  obtain ⟨v,uv,vy⟩ := exists_between lt'
  apply free.1.2.good
  apply rational_of_arc K c.l uv
  intro s hs
  have m := bad (sub ⟨lt.trans_le hs.1,hs.2.trans_lt vy⟩)
  exact B.exact_on _ m.1 m.2

/-- A request at the free position can be met inside any open window
about the requested parameter, however thin the window might be. -/
theorem Lateral.request (free : c.freeLine) (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Pentagon (K.curve ∘ p)) (ord : FiveOrder p)
    (plane : ∀ b, H (K.curve (p b)) = d) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝 (p k), t ∈ closure (interior (K.curve ⁻¹' A.P)) →
    ∀ W ∈ 𝓝 t, ∃ v ∈ U, v i = p i ∧ v j = p j ∧ v k ∈ W ∧
      (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M := by
  have ev := B.pinned eqn off pen ord plane line ij ki kj ac U hu
  filter_upwards [eventually_eventually_nhds.mpr ev] with t et touch W hw
  obtain ⟨s,⟨ins,nz⟩,ready,sw⟩ :=
    ((B.access_closure free touch).and_eventually (et.and (eventually_mem_set.mpr hw))).exists
  obtain ⟨v,vu,vi,vj,vk,pl,strict⟩ := ready ins nz
  exact ⟨v,vu,vi,vj,vk.symm ▸ sw,pl,strict⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
