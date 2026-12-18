module

public import SectionInterior
public import SectionCoord
public import SectionSigns
public import SectionOrder
public import SectionSide
public import NonPlanar

@[expose] public section

/-!
# A supporting plane needs two different nontrivial section components

When the four frame points belong to one component, cut the parameter
circle at a point off the plane. The two anchor coordinates have a fixed
order on the connected component of frames. Each possible order excludes
one of the two displacement tests.
-/
namespace Tame.Ray.Box
open Set Split
noncomputable section

variable {K : Knot} {P : Set Space}

theorem SectionInterval.part {S : Set Space} (h : SectionInterval K P S) :
    IsPreconnected S ∧ S ⊆ range K.curve ∩ P := by
  obtain ⟨x,hx,_,eq,_⟩ := h
  rw [eq]
  exact ⟨isPreconnected_connectedComponentIn,connectedComponentIn_subset _ _⟩

theorem one_section_impossible (D : ConeTest K) (reg : D.Regular)
    {E : PlaneEquation P} {b : D.B} (op : D.Opposite b E) (univ : D.Universal b P E)
    {S : Set Space} (conn : IsPreconnected S) (sub : S ⊆ range K.curve ∩ P)
    (mem : ∀ v ∈ connectedComponent b, ∀ i, v.val i ∈ S)
    {x : ℝ} (hp : IsPlane P) (off : K.curve x ∉ P)
    {a : ℝ} (ha : a ≠ 0) (side : ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d)) : False := by
  obtain ⟨f,cf,coords⟩ := section_order hp off
  let t (z : D.S) := timesOf D.hw D.hs z.val
  let r (z : D.S) (i : Fin 6) := f (K.curve (t z i))
  let diff (v : D.B) := f (v.val 0) - f (v.val 2)
  have cont (i : Fin 4) : ContinuousOn (fun v : D.B => f (v.val i)) (connectedComponent b) :=
    cf.comp ((continuous_apply i).comp continuous_subtype_val).continuousOn
      (fun v hv => sub (mem v hv i))
  have cd : ContinuousOn diff (connectedComponent b) := (cont 0).sub (cont 2)
  have fit (z : D.S) := (reg.real z.val z.property).fit
  have on (z : D.S) (hz : D.base z ∈ connectedComponent b) (i : Fin 6) :
      K.curve (t z i) ∈ P := (univ.1 z hz).1 i
  have diff_eq (z : D.S) : diff (D.base z) = r z 0 - r z 3 := rfl
  have ne (v : D.B) (hv : v ∈ connectedComponent b) : diff v ≠ 0 := by
    obtain ⟨v,⟨y,⟨z,hz,rfl⟩,rfl⟩⟩ := v
    let q : D.S := ⟨z,hz⟩
    change D.base q ∈ connectedComponent b at hv
    change diff (D.base q) ≠ 0
    rw [diff_eq,sub_ne_zero]
    intro eq
    have e : K.curve (t q 0) = K.curve (t q 3) :=
      ((coords _ (on q hv 0)).2.2.1).symm.trans
        ((congrArg K.curve eq).trans (coords _ (on q hv 3)).2.2.1)
    exact knot_distinct K ((fit q).order (by decide : (0:Fin 6)<3))
      (((fit q).order (by decide : (3:Fin 6)<5)).trans (fit q).width) e
  have inside (z : D.S) (hz : D.base z ∈ connectedComponent b)
      {i j k : Fin 6} (li : K.curve (t z i) ∈ S) (lk : K.curve (t z k) ∈ S)
      (lo : r z i < r z j) (hi : r z j < r z k) : K.curve (t z j) ∉ K.activeImage P :=
    part_interior conn sub cf coords li (on z hz _) lk lo hi
  have mem0 (z : D.S) (hz : D.base z ∈ connectedComponent b) :
      K.curve (t z 0) ∈ S := mem _ hz 0
  have mem1 (z : D.S) (hz : D.base z ∈ connectedComponent b) :
      K.curve (t z 1) ∈ S := mem _ hz 1
  have mem3 (z : D.S) (hz : D.base z ∈ connectedComponent b) :
      K.curve (t z 3) ∈ S := mem _ hz 2
  obtain ⟨z,hz,i,_,hi,_,ai,_⟩ := one_sided_early side D op ha
  have plus : 0 ≤ diff (D.base z) := by
    rw [diff_eq,sub_nonneg]
    by_contra! bad
    obtain ⟨h₁,h₂,h₃⟩ := (section_coord_order coords (on z hz) (fit z).order (fit z).width).1 bad
    rcases hi with rfl | rfl
    · exact inside z hz (mem0 z hz) (mem3 z hz) (h₁.trans h₂) h₃ ai
    exact inside z hz (mem0 z hz) (mem3 z hz) h₁ (h₂.trans h₃) ai
  obtain ⟨w,hw,k,l,hk,hl,ak,al⟩ := one_sided_late side D op ha
  have minus : diff (D.base w) ≤ 0 := by
    rw [diff_eq,sub_nonpos]
    by_contra! bad
    obtain ⟨g₁,g₂,g₃,extra⟩ := (section_coord_order coords (on w hw) (fit w).order (fit w).width).2 bad
    rcases hk with rfl|rfl
    · exact inside w hw (mem3 w hw) (mem0 w hw) g₁ (g₂.trans g₃) ak
    rcases hl with rfl|rfl
    · rcases extra with h|h
      · exact inside w hw (mem3 w hw) (mem1 w hw) bad h al
      exact inside w hw (mem1 w hw) (mem0 w hw) h bad ak
    exact inside w hw (mem3 w hw) (mem0 w hw) (g₁.trans g₂) g₃ al
  obtain ⟨v,hv,eq⟩ := isPreconnected_connectedComponent.intermediate_value hw hz cd ⟨minus,plus⟩
  exact ne v hv eq

def OneSided (K : Knot) (P : Set Space) : Prop :=
  ∃ (E : PlaneEquation P) (a : ℝ), a ≠ 0 ∧ ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d)

namespace ScaleArray
variable {L : Set (Set Space)} (A : ScaleArray K L)

theorem separate_sections (hits : UniformManyHits K) (support : OneSided K A.P) : A.I ≠ A.J := by
  intro eq
  obtain ⟨E,a,ha,side⟩ := support
  have hp := A.pin.span.1
  have out : ∃ x, K.curve x ∉ A.P := by
    by_contra! sub
    exact hits.not_planar hp (by rintro _ ⟨x,rfl⟩; exact sub x)
  obtain ⟨x,hx⟩ := out
  apply one_section_impossible (A.R 0) (A.control.marked 0).reg (A.both 0 E)
    (A.pin.universal 0 E) A.pin.left.part.1 A.pin.left.part.2 _ hp hx ha side
  intro v hv i
  obtain ⟨f,g,h,k⟩ := A.pin.ends 0 v hv
  rw [← eq] at h k
  fin_cases i
  · exact f
  · exact g
  · exact h
  exact k

theorem disconnected_section (hits : UniformManyHits K) :
    ¬ IsPreconnected (range K.curve ∩ A.P) := by
  intro conn
  obtain ⟨E⟩ := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  have out : ∃ x, K.curve x ∉ A.P := by
    by_contra! sub
    exact hits.not_planar A.pin.span.1 (by rintro _ ⟨x,rfl⟩; exact sub x)
  obtain ⟨x,hx⟩ := out
  obtain ⟨a,ha,side⟩ := section_side E conn x hx
  apply one_section_impossible (A.R 0) (A.control.marked 0).reg (A.both 0 E)
    (A.pin.universal 0 E) conn (Set.Subset.refl _) _ A.pin.span.1 hx ha side
  intro v hv i
  obtain ⟨f,g,h,k⟩ := A.pin.ends 0 v hv
  fin_cases i
  · exact A.pin.left.part.2 f
  · exact A.pin.left.part.2 g
  · exact A.pin.right.part.2 h
  exact A.pin.right.part.2 k

end ScaleArray
end
end Tame.Ray.Box
