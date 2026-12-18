module

public import Tame.GridDegree
public import Tame.CubeMesh
public import Tame.AvoidLevels

@[expose] public section

/-!
# Crossing a square while avoiding a totally disconnected compact set

The first color marks the points reachable from the lower left in the
complement.  It is locally constant away from the forbidden set.  The
second color uses a continuous height whose middle level misses that set.
The walls on all four sides force a cell where both colors vary.
-/
namespace Tame
open Set Filter Topology
noncomputable section

private theorem two_walls (g : Bool → (Bool → Time) → ZMod 2)
    (wall : ∀ i x, (x i = 0 → g i x = 1) ∧ (x i = 1 → g i x = 0))
    (loc : ∀ x : Bool → Time, ∃ i, ∀ᶠ y in 𝓝 x, g i y = g i x) : False := by
  obtain ⟨N,t,ht,hn,cell⟩ := Grid.mesh g loc
  let f (i : Bool) (p : Grid.Pt Bool) := g i (t ∘ p)
  let l := [false,true]
  have all (i : Bool) : i ∈ l := by cases i <;> simp [l]
  have walls : Grid.Walls N f l := by
    intro i _ p
    exact ⟨fun h => (wall i _).1 ((congrArg t h).trans ht),
      fun h => (wall i _).2 ((congrArg t h).trans hn)⟩
  have deg := Grid.degree_one (show l.Nodup by decide) walls
  have zero : Grid.total N l.toFinset (Grid.vol f l l.toFinset) = 0 := by
    rw [← Grid.total_zero N l.toFinset]
    apply Grid.total_congr
    intro p
    obtain ⟨i,hi⟩ := cell p
    apply Grid.vol_zero f _ _ _ (all i)
    intro q h _
    exact hi q fun j => h j (List.mem_toFinset.mpr (all j))
  exact one_ne_zero (deg.symm.trans zero)

private theorem vertical_side (A : Set (Time × Time)) (a : Time)
    (side : ∀ t, (a,t) ∉ A) (t : Time) : JoinedIn Aᶜ (a,0) (a,t) := by
  let u (s : Time) := Icc.convexComb (0:Time) t s
  have cu : Continuous u := by unfold u Icc.convexComb; fun_prop
  have h : JoinedIn univ (0:Time) t :=
    ⟨⟨⟨u,cu⟩,by simp [u],by simp [u]⟩,fun _ => mem_univ _⟩
  apply (h.map (show Continuous (fun s : Time => (a,s)) from
    continuous_const.prodMk continuous_id).continuousOn).mono
  rintro _ ⟨s,_,rfl⟩
  exact side s

theorem square_crossing (A : Set (Time × Time)) (hc : IsCompact A)
    (hd : IsTotallyDisconnected A)
    (sides : ∀ t : Time, ((0:Time),t) ∉ A ∧ ((1:Time),t) ∉ A) :
    JoinedIn Aᶜ ((0:Time),(0:Time)) ((1:Time),(0:Time)) := by
  classical
  by_contra no
  obtain ⟨f,bound,avoid⟩ := avoid_levels (fun z : Time × Time => z.2.val)
    continuous_snd.subtype_val (show (0:ℝ) < 1/2 by norm_num)
    (fun _ : Unit => A) (fun _ => hc) (fun _ => hd)
  let v (x : Bool → Time) := (x false,x true)
  have cv : Continuous v := (continuous_apply false).prodMk (continuous_apply true)
  let height (x : Bool → Time) := (x true).val * f (v x)
  have ch : Continuous height :=
    (continuous_apply true).subtype_val.mul (f.continuous.comp cv)
  let reached (x : Bool → Time) := JoinedIn Aᶜ ((0:Time),(0:Time)) (v x)
  let g (i : Bool) (x : Bool → Time) : ZMod 2 :=
    if i then (if height x < 1/2 then 1 else 0) else (if reached x then 1 else 0)
  apply two_walls g
  · intro i x
    cases i
    · have left (e : x false = 0) : reached x := by
        change JoinedIn _ _ (x false,x true)
        rw [e]
        exact vertical_side A 0 (fun t => (sides t).1) _
      have right (e : x false = 1) : ¬ reached x := by
        intro h
        change JoinedIn _ _ (x false,x true) at h
        rw [e] at h
        exact no (h.trans (vertical_side A 1 (fun t => (sides t).2) _).symm)
      exact ⟨fun h => if_pos (left h),fun h => if_neg (right h)⟩
    · constructor
      · intro e
        simp only [g,if_true]
        apply if_pos
        change (x true).val * f (v x) < 1/2
        rw [e]
        norm_num
      intro e
      simp only [g,if_true]
      apply if_neg
      change ¬ (x true).val * f (v x) < 1/2
      rw [e,Set.Icc.coe_one,one_mul]
      linarith [(bound (v x)).1]
  intro x
  by_cases h : v x ∈ A
  · refine ⟨true,?_⟩
    have ne : height x ≠ 1/2 := avoid () (v x) h
    rcases lt_or_gt_of_ne ne with l|l
    · filter_upwards [ch.continuousAt.eventually (eventually_lt_nhds l)] with y hy
      simp only [g,if_true,if_pos hy,if_pos l]
    filter_upwards [ch.continuousAt.eventually (eventually_gt_nhds l)] with y hy
    simp only [g,if_true,if_neg (not_lt.mpr hy.le),if_neg (not_lt.mpr l.le)]
  refine ⟨false,?_⟩
  have op : IsOpen (v ⁻¹' Aᶜ) := hc.isClosed.isOpen_compl.preimage cv
  filter_upwards [Grid.local_join op (show x ∈ v ⁻¹' Aᶜ from h)] with y hy
  have both : JoinedIn Aᶜ (v x) (v y) := (hy.map cv.continuousOn).mono (image_preimage_subset _ _)
  have iff : reached y ↔ reached x :=
    ⟨fun p => p.trans both.symm,fun p => p.trans both⟩
  simp [g,iff]

end
end Tame
