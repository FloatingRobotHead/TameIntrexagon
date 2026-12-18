module

public import SignTable
public import ArmEndDef
public import MarkerEndpoint

@[expose] public section

/-!
# The impossible opposite request in nearer-first order

If a positive departure is available at the final end of an arm,
the positive-then-negative signed pair forces a trefoil. The case
where the nearer hit reaches the section endpoint uses the contact
splitting argument. The cases with no nearer hit in the pair use a
marker anywhere on the open arm.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {J : Set Space} {rev : Bool}
    {p : Fin 5 → ℝ}

theorem exclude_paired {i j : Fin 5} {M : Space}
    (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
    (ap : Approximable K H d M p i j) (m : ℝ) (loc : m ∈ uIoo (p 0) (p 2))
    (pos : d < H (K.curve m)) (pair : ∀ v : Fin 5 → ℝ, v i = p i → v j = p j →
      Paired (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4)) : False := by
  obtain ⟨v,_,vi,vj,plane,_⟩ := ap univ univ_mem
  have pi := plane i
  have pj := plane j
  rw [vi] at pi
  rw [vj] at pj
  have bound := (arm_restriction no).both (s := fun _ => p) ord ap tendsto_const_nhds
    (Eventually.of_forall fun _ => pi) (Eventually.of_forall fun _ => pj)
    (Eventually.of_forall (f := atTop) (fun _ => pair)).frequently
  exact pos.not_ge (bound _ (Ioo_subset_Icc_self loc))

theorem sign_table_exclude {i j : Fin 6}
    (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) (nw : ¬ (i = 2 ∧ j = 3))
    (si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < Model.orient i * (H (K.curve x) - d))
    (sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < -Model.orient j * (H (K.curve x) - d))
    (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
    (ap : ∀ M, H M ≠ d → Approximable K H d M p (slot i) (slot j))
    (start : i = 1 → ∃ x ∈ uIoo (p 0) (p 2), H (K.curve x) < d)
    (ending : ArmEnd K H d J rev)
    (turn : if rev then p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1
      else p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1)
    (first : K.curve (p 0) ∉ J) (last : K.curve (p 2) ∈ J) : False := by
  obtain ⟨⟨m,loc,pos⟩,near⟩ := ending _ _ _ turn first last
  rcases sign_table (h := fun x => H (K.curve x)) (p := p) (d := d) ij na nw si sj with
    ⟨rfl,neg,partner⟩ | pair | ⟨eq,pair⟩
  · rcases near neg with ⟨y,hy,py⟩ | ⟨plus,far⟩
    · refine no ((ap _ py.ne').test (b := false) (ord.marked hy) py ?_)
      intro v vi vj
      exact Or.inl ⟨by rw [show v 1 = p 1 from vi]; exact neg,partner v vj⟩
    · exact no (Approximable.split_test (b := false) (j := slot j)
        (ap _ pos.ne') ord plus far partner)
  · exact exclude_paired no ord (ap _ pos.ne') m loc pos pair
  · obtain ⟨x,hx,neg⟩ := start eq
    have flip : Approximable K (-H) (-d) (K.curve x) p (slot i) (slot j) := by
      intro U hu
      obtain ⟨v,hv,vi,vj,plane,strict⟩ := ap _ neg.ne U hu
      exact ⟨v,hv,vi,vj,fun b => congrArg Neg.neg (plane b),strict⟩
    exact exclude_paired no ord flip x hx (neg_lt_neg neg) pair

end Tame.Ray.Box
