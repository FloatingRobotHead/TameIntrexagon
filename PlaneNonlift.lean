module

public import PlaneObserver
public import SeparatorLift
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Independent winding classes on a compact plane separator

Extend a proposed real lift from K by Tietze. In the component containing
one marked point subtract the other angular term from this extension modulo
one, and keep the first angular term everywhere else. The branches agree on
the frontier. This produces a map of the whole plane to the circle. Its
global lift forces zero winding on the outer circle of the first point.
-/
namespace Tame
open Set WeakSakuma PhaseEdges PlaneObserver
noncomputable section
local notation "P" => ℝ × ℝ
local notation "𝕋" => AddCircle (1 : ℝ)

private theorem vanishing_winding (w : P → 𝕋) (cw : Continuous w)
    (u : 𝕋 → P) (cu : Continuous u) (m : ℤ) (e : ∀ t, w (u t) = m • t) : m = 0 := by
  obtain ⟨g,cg,hg⟩ := real_lift w cw
  let d (s : ℝ) := g (u (modOne s)) - m * s
  have cd : Continuous d :=
    (cg.comp (cu.comp modOne_cont)).sub (continuous_const.mul continuous_id)
  have hd (s : ℝ) : (d s : 𝕋) = 0 := by
    unfold d
    rw [AddCircle.coe_sub]
    change modOne _ - modOne _ = 0
    rw [hg,e,modOne_zmul,sub_self]
  have eq := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp cd
    (fun s t => (hd s).trans (hd t).symm) 0 1
  have one : modOne 1 = 0 := AddCircle.coe_period _
  simp only [d,modOne_zero,one,mul_one,mul_zero,sub_zero] at eq
  exact_mod_cast (show (m : ℝ) = 0 by linarith)

variable {K : Set P} {a b : P}

private theorem detect (hc : IsCompact K) (ha : a ∉ K) (ex : Exterior K a)
    (v : P → 𝕋) (cv : ContinuousOn v (closure (pathComponentIn Kᶜ a)))
    (m : ℤ) (g : C(K,ℝ)) (eg : ∀ x : K, (g x : 𝕋) = m • angle a x + v x) :
    m = 0 := by
  classical
  let R := pathComponentIn Kᶜ a
  have op : IsOpen R := hc.isClosed.isOpen_compl.pathComponentIn _
  have inside : a ∈ R := mem_pathComponentIn_self ha
  have outside : a ∉ closure Rᶜ := by
    rw [op.isClosed_compl.closure_eq]
    exact not_not.mpr inside
  have bd : frontier R ⊆ K := by
    simpa only [compl_compl] using frontier_reached hc.isClosed.isOpen_compl a
  obtain ⟨G,eG⟩ := g.exists_restrict_eq hc.isClosed
  let w (x : P) := if x ∈ R then modOne (G x) - v x else m • angle a x
  have cw : Continuous w := by
    refine continuous_if ?_ ((modOne_cont.comp G.continuous).continuousOn.sub cv)
      ((angle_cont a outside).const_smul m)
    intro x hx
    let y : K := ⟨x,bd hx⟩
    have e : G x = g y := DFunLike.congr_fun eG y
    rw [e]
    exact sub_eq_iff_eq_add.mpr (eg y)
  obtain ⟨u,cu,hu⟩ := ex
  refine vanishing_winding w cw u cu m fun t => ?_
  have out : u t ∉ R := (hu t).2
  unfold w
  rw [if_neg out,(hu t).1]

private def wind (a : P) (ha : a ∉ K) : C(K,𝕋) :=
  ⟨fun x => angle a x,continuousOn_iff_continuous_domRestrict.mp (angle_cont a ha)⟩

theorem plane_nonlift (hc : IsCompact K) (ha : a ∉ K) (hb : b ∉ K)
    (sep : ¬JoinedIn Kᶜ a b) :
    ∃ f : C(K,𝕋), ¬∃ g : C(K,ℝ), ∀ x, (g x : 𝕋) = f x := by
  obtain ⟨q,hq⟩ := outer_circles hc ((finite_singleton b).insert a).isCompact
  have pick : ∃ c ∉ K, Exterior K c := by
    by_cases p : JoinedIn Kᶜ a q
    · exact ⟨b,hb,hq b (by simp) (fun h => sep (p.trans h.symm))⟩
    exact ⟨a,ha,hq a (by simp) p⟩
  obtain ⟨c,hcK,ex⟩ := pick
  refine ⟨wind c hcK,?_⟩
  rintro ⟨g,hg⟩
  apply one_ne_zero (α := ℤ)
  refine detect hc hcK ex (fun _ => 0) continuousOn_const 1 g ?_
  intro x
  rw [one_smul,add_zero]
  exact hg x

private theorem other_angle_cont (hc : IsCompact K) (hb : b ∉ K)
    (sep : ¬JoinedIn Kᶜ a b) :
    ContinuousOn (angle b) (closure (pathComponentIn Kᶜ a)) := by
  apply PlaneObserver.angle_cont
  intro h
  have mem : b ∈ frontier (pathComponentIn Kᶜ a) :=
    ⟨h,fun m => sep (show b ∈ pathComponentIn Kᶜ a from interior_subset m)⟩
  exact (frontier_reached hc.isClosed.isOpen_compl a mem) hb

/-- Three distinct complementary path components give two independent
circle-valued functions modulo real lifts. -/
theorem plane_independent (hc : IsCompact K) {c : P} (ha : a ∉ K)
    (hb : b ∉ K) (hc' : c ∉ K)
    (ab : ¬JoinedIn Kᶜ a b) (ac : ¬JoinedIn Kᶜ a c) (bc : ¬JoinedIn Kᶜ b c) :
    ∃ f g : C(K,𝕋), ∀ m n : ℤ,
      (∃ h : C(K,ℝ), ∀ x, (h x : 𝕋) = m • f x + n • g x) → m = 0 ∧ n = 0 := by
  obtain ⟨q,hq⟩ := outer_circles hc (((finite_singleton c).insert b).insert a).isCompact
  have pick : ∃ x ∉ K, ∃ y ∉ K, Exterior K x ∧ Exterior K y ∧ ¬JoinedIn Kᶜ x y := by
    by_cases p : JoinedIn Kᶜ a q
    · exact ⟨b,hb,c,hc',hq b (by simp) (fun h => ab (p.trans h.symm)),
        hq c (by simp) (fun h => ac (p.trans h.symm)),bc⟩
    by_cases s : JoinedIn Kᶜ b q
    · exact ⟨a,ha,c,hc',hq a (by simp) p,hq c (by simp) (fun h => bc (s.trans h.symm)),ac⟩
    exact ⟨a,ha,b,hb,hq a (by simp) p,hq b (by simp) s,ab⟩
  obtain ⟨x,hx,y,hy,ex,ey,cut⟩ := pick
  refine ⟨wind x hx,wind y hy,fun m n => ?_⟩
  rintro ⟨h,eh⟩
  refine ⟨detect hc hx ex _ ((other_angle_cont hc hy cut).const_smul n) m h eh,?_⟩
  refine detect hc hy ey _
    ((other_angle_cont hc hx (fun j => cut j.symm)).const_smul m) n h ?_
  intro z
  exact (eh z).trans (add_comm _ _)

end
end Tame
