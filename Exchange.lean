module

public import Winding

/-!
# Exchanging the caps at two disjoint source circles

The rectangle in each transverse section is the unit square. The two old
sheets crossed at its center. The retained sides end at the left and bottom
midpoints. Join these to the top and right midpoints, respectively. The
two new strips have disjoint images. The cap parametrizations can be arbitrary.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem disk_cases (x : StandardDisk) :
    (∃ s, diskBoundary s = x) ∨ ‖x.val‖ < 1 := by
  obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective x
  by_cases e : t = 0
  · exact .inl ⟨s,by rw [e]; rfl⟩
  right
  rw [diskPoint_norm]
  exact sub_lt_self _ (t.property.1.lt_of_ne (fun h => e (Subtype.ext h.symm)))

/-- A closed remainder after deleting two disjoint open subdisks. -/
structure TwoHoles where
  A : Set StandardDisk
  closed : IsClosed A
  l : StandardDisk → StandardDisk
  r : StandardDisk → StandardDisk
  left : IsEmbedding l
  right : IsEmbedding r
  apart : Disjoint (range l) (range r)
  cover : ∀ x, x ∈ A ∨ x ∈ range l ∨ x ∈ range r
  leftRim : ∀ z, l z ∈ A ↔ ∃ s, diskBoundary s = z
  rightRim : ∀ z, r z ∈ A ↔ ∃ s, diskBoundary s = z
  outer : ∀ s, diskBoundary s ∈ A

namespace TwoHoles
variable (K : TwoHoles)

/-- Glue onto the original domain, using compactness for continuity. -/
theorem insert_caps {f g h : StandardDisk → X}
    (cf : Continuous f) (inj : InjOn f K.A)
    (eg : IsEmbedding g) (eh : IsEmbedding h)
    (bg : ∀ s, g (diskBoundary s) = f (K.l (diskBoundary s)))
    (bh : ∀ s, h (diskBoundary s) = f (K.r (diskBoundary s)))
    (dg : ∀ z : StandardDisk, ‖z.val‖ < 1 → g z ∉ f '' K.A)
    (dh : ∀ z : StandardDisk, ‖z.val‖ < 1 → h z ∉ f '' K.A)
    (dis : Disjoint (range g) (range h)) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ EqOn d f K.A ∧
      (∀ z, d (K.l z) = g z) ∧ (∀ z, d (K.r z) = h z) ∧
      range d = f '' K.A ∪ range g ∪ range h := by
  let k := extend K.r h f
  let d := extend K.l g k
  have L (z) : d (K.l z) = g z := K.left.injective.extend_apply _ _ _
  have R (z) : d (K.r z) = h z := by
    have ne : K.r z ∉ range K.l :=
      fun hm => Set.disjoint_left.mp K.apart hm (mem_range_self z)
    exact (extend_apply' _ _ _ ne).trans (K.right.injective.extend_apply _ _ _)
  have keep : EqOn d f K.A := by
    intro x hx
    by_cases e : x ∈ range K.l
    · obtain ⟨z,rfl⟩ := e
      obtain ⟨s,rfl⟩ := (K.leftRim z).mp hx
      exact (L _).trans (bg _)
    by_cases w : x ∈ range K.r
    · obtain ⟨z,rfl⟩ := w
      obtain ⟨s,rfl⟩ := (K.rightRim z).mp hx
      exact (R _).trans (bh _)
    exact (extend_apply' _ _ _ e).trans (extend_apply' _ _ _ w)
  have cont : Continuous d := by
    apply continuous_iff_isClosed.mpr
    intro V cl
    have eq : d ⁻¹' V = (K.A ∩ f ⁻¹' V) ∪ K.l '' (g ⁻¹' V) ∪ K.r '' (h ⁻¹' V) := by
      ext x
      constructor
      · intro hx
        change d x ∈ V at hx
        rcases K.cover x with a|⟨z,rfl⟩|⟨z,rfl⟩
        · exact .inl (.inl ⟨a,by rw [mem_preimage,← keep a]; exact hx⟩)
        · exact .inl (.inr ⟨z,by rw [mem_preimage,← L]; exact hx,rfl⟩)
        exact .inr ⟨z,by rw [mem_preimage,← R]; exact hx,rfl⟩
      rintro ((⟨a,ha⟩|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)
      · rw [mem_preimage,keep a]; exact ha
      · rw [mem_preimage,L]; exact hz
      rw [mem_preimage,R]; exact hz
    rw [eq]
    exact ((K.closed.inter (cl.preimage cf)).union
      (K.left.continuous.isClosedMap _ (cl.preimage eg.continuous))).union
      (K.right.continuous.isClosedMap _ (cl.preimage eh.continuous))
  have unique {x y} (a : x ∈ K.A) (e : d x = d y) : x = y := by
    rw [keep a] at e
    rcases K.cover y with b|⟨z,rfl⟩|⟨z,rfl⟩
    · exact inj a b (e.trans (keep b))
    · rcases disk_cases z with ⟨s,rfl⟩|hz
      · exact inj a ((K.leftRim _).mpr ⟨s,rfl⟩) (e.trans ((L _).trans (bg _)))
      exact (dg _ hz ⟨_,a,e.trans (L _)⟩).elim
    rcases disk_cases z with ⟨s,rfl⟩|hz
    · exact inj a ((K.rightRim _).mpr ⟨s,rfl⟩) (e.trans ((R _).trans (bh _)))
    exact (dh _ hz ⟨_,a,e.trans (R _)⟩).elim
  have one : Injective d := by
    intro x y e
    rcases K.cover x with a|⟨z,rfl⟩|⟨z,rfl⟩
    · exact unique a e
    · rcases K.cover y with b|⟨w,rfl⟩|⟨w,rfl⟩
      · exact (unique b e.symm).symm
      · rw [L,L] at e
        exact congrArg K.l (eg.injective e)
      rw [L,R] at e
      exact (Set.disjoint_left.mp dis (mem_range_self z) ⟨w,e.symm⟩).elim
    rcases K.cover y with b|⟨w,rfl⟩|⟨w,rfl⟩
    · exact (unique b e.symm).symm
    · rw [R,L] at e
      exact (Set.disjoint_left.mp dis (mem_range_self w) ⟨z,e⟩).elim
    rw [R,R] at e
    exact congrArg K.r (eh.injective e)
  refine ⟨d,cont.isClosedEmbedding one,keep,L,R,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rcases K.cover x with a|⟨z,rfl⟩|⟨z,rfl⟩
    · exact .inl (.inl ⟨x,a,(keep a).symm⟩)
    · exact .inl (.inr ⟨z,(L _).symm⟩)
    exact .inr ⟨z,(R _).symm⟩
  rintro ((⟨x,a,rfl⟩|⟨z,rfl⟩)|⟨z,rfl⟩)
  · exact ⟨x,keep a⟩
  · exact ⟨_,L z⟩
  exact ⟨_,R z⟩

end TwoHoles
end
end WeakSakuma
end
