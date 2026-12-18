module

public import MixedRequest
public import Seamed
public import VertexHalf

@[expose] public section

/-!
# Evaluating a continuous function at an actual hit

The four spatial vertices determine the frame up to the two representatives
of the seam. Periodicity identifies the perturbed rays there. The quotient
map from all recorded frames times the station interval therefore carries
a continuous evaluation map. Its values at the counted stations are the
points of the original curve, in both traversal directions.
-/
namespace Tame.Ray.Box
open Set Split Topology
noncomputable section
variable {K : Knot}

namespace ConeTest
variable (D : ConeTest K)

private theorem same_frame {x y : FrameBase D.τ}
    (eq : vertices K D.w x = vertices K D.w y) (u : x.1.1.val = y.1.1.val) :
    x = y := by
  rcases le_total x.1.1.val (1/2) with h|h
  · exact Rear.vertices_inj_half K D.ht D.hw D.hs true (x₁ := x) (x₂ := y) h (u.symm.trans_le h) eq
  exact Rear.vertices_inj_half K D.ht D.hw D.hs false (x₁ := x) (x₂ := y) h (h.trans_eq u) eq

def rayAt (i : Bool) (x : FrameBase D.τ) :=
  pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x

theorem rayAt_vertices (i : Bool)
    (seam : ∀ j d u, D.E j (topEdge d,u) = D.E j (bottom d,u))
    {x y : FrameBase D.τ} (eq : vertices K D.w x = vertices K D.w y) :
    D.rayAt i x = D.rayAt i y := by
  have edge {p q : FrameBase D.τ} (ev : vertices K D.w p = vertices K D.w q)
      (le : q.1.1.val + 1 ≤ p.1.1.val) : D.rayAt i p = D.rayAt i q := by
    have first : p.1.1.val = 1 := by linarith [q.1.1.property.1,p.1.1.property.2]
    have last : q.1.1.val = 0 := by linarith [q.1.1.property.1,p.1.1.property.2]
    let t : FrameBase D.τ := (topEdge p.1.2,p.2)
    let b : FrameBase D.τ := (bottom p.1.2,p.2)
    have et : p = t := Prod.ext (Prod.ext (Subtype.ext first) rfl) rfl
    have eb : b = q := D.same_frame ((vertices_seam K D.w p.1.2 p.2).symm.trans
      ((congrArg (vertices K D.w) et.symm).trans ev)) last.symm
    exact (congrArg (D.rayAt i) et).trans
      ((pair_periodic K D.hw D.hs D.p D.μ D.κ D.E D.c D.η seam i p.1.2 p.2).trans
        (congrArg (D.rayAt i) eb))
  rcases lt_or_ge x.1.1.val (y.1.1.val + 1) with h|h
  · rcases lt_or_ge y.1.1.val (x.1.1.val + 1) with r|r
    · exact congrArg (D.rayAt i) (D.same_frame eq
        (Rear.within K id strictMono_id (fun _ => rfl) h r (congrFun eq 0)))
    exact (edge eq.symm r).symm
  exact edge eq h

private theorem rayAt_eq (z : D.S) (i : Bool) :
    D.rayAt i z.val.1 (D.stationOf i z).val =
      K.curve (timesOf D.hw D.hs z.val (if i then 5 else 2)) := by
  cases i
  · exact z.property.2.2.2.2.2.1
  exact z.property.2.2.2.2.2.2.1

private theorem through_station {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [CompactSpace X] [CompactSpace T] [T2Space Y] [T2Space T]
    (p : X → Y) (cp : Continuous p) (surj : Function.Surjective p)
    (F : X × T → Space) (cf : Continuous F)
    (same : ∀ x y, p x = p y → ∀ t, F (x,t) = F (y,t)) :
    ∃ h : Y × T → Space, Continuous h ∧ ∀ x t, h (p x,t) = F (x,t) := by
  let π : C(X × T, Y × T) := ⟨fun x => (p x.1,x.2),
    (cp.comp continuous_fst).prodMk continuous_snd⟩
  have onto : Function.Surjective π := by
    rintro ⟨y,t⟩
    obtain ⟨x,rfl⟩ := surj y
    exact ⟨(x,t),rfl⟩
  have quot : IsQuotientMap π := IsQuotientMap.of_surjective_continuous onto π.continuous
  let g : C(X × T, Space) := ⟨F,cf⟩
  have fact : Function.FactorsThrough g π := by
    rintro ⟨x,s⟩ ⟨y,t⟩ e
    have eq : (p x,s) = (p y,t) := e
    obtain ⟨v,rfl⟩ := Prod.mk.inj eq
    exact same x y v s
  exact ⟨quot.lift g fact,(quot.lift g fact).continuous,fun x t =>
    DFunLike.congr_fun (quot.lift_comp g fact) (x,t)⟩

private theorem onto_base : Function.Surjective D.base := by
  intro v
  obtain ⟨x,hx,ex⟩ := v.property
  obtain ⟨z,hz,ez⟩ := hx
  exact ⟨⟨z,hz⟩,Subtype.ext ((congrArg (vertices K D.w) ez).trans ex)⟩

def recordedRay (i : Bool) : D.S × Station K → Space :=
  (pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i).uncurry ∘
    (fun q => (q.1.val.1,q.2.val))

private theorem recorded_cont (i : Bool) : Continuous (D.recordedRay i) := by
  unfold recordedRay
  have cf : Continuous (fun q : D.S × Station K => (q.1.val.1,q.2.val)) :=
    continuous_fst.subtype_val.fst.prodMk continuous_snd.subtype_val
  exact (pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce i).comp cf

private theorem recorded_same (i : Bool)
    (seam : ∀ j d u, D.E j (topEdge d,u) = D.E j (bottom d,u))
    (z w : D.S) (v : D.base z = D.base w) (s : Station K) :
    D.recordedRay i (z,s) = D.recordedRay i (w,s) :=
  congrFun (D.rayAt_vertices i seam (x := z.val.1) (y := w.val.1)
    (congrArg Subtype.val v)) s.val

theorem continuous_hit (i : Bool)
    (seam : ∀ j d u, D.E j (topEdge d,u) = D.E j (bottom d,u)) :
    ∃ h : D.B × Station K → Space, Continuous h ∧
      ∀ z : D.S, h (D.base z,D.stationOf i z) =
        K.curve (timesOf D.hw D.hs z.val (if i then 5 else 2)) := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  obtain ⟨h,ch,eq⟩ := through_station D.base D.base_cont D.onto_base
    (D.recordedRay i) (D.recorded_cont i) (D.recorded_same i seam)
  exact ⟨h,ch,fun z => (eq z (D.stationOf i z)).trans (D.rayAt_eq z i)⟩

end ConeTest

namespace ScaleArray
open ConeTest
variable {L : Set (Set Space)}

theorem field_on_hits (A : ScaleArray K L) (m n k : ℕ) (mixed : Bool)
    (seam : ∀ i d u, (A.test m n k).E i (topEdge d,u) = (A.test m n k).E i (bottom d,u))
    (f : Space → ℝ) (cf : Continuous f) :
    ∃ g : ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ, Continuous g ∧
      ∀ (z : (A.test m n k).S)
        (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))),
        g (⟨(A.test m n k).base z,inside⟩,(A.test m n k).stationOf mixed z) =
          f (K.curve (A.clock6 z (if mixed then 5 else 2))) := by
  obtain ⟨h,ch,eq⟩ := (A.test m n k).continuous_hit mixed seam
  exact ⟨fun q => f (h (q.1.val,q.2)),cf.comp
    (ch.comp (continuous_fst.subtype_val.prodMk continuous_snd)),fun z _ => congrArg f (eq z)⟩

end ScaleArray
end
end Tame.Ray.Box
