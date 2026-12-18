module
public import SweepFrame
public import Trap

/-!
# Clearance of the moving part of a sweep

The lower front is never allowed to touch the top right corner.
Once it reaches the last cell of positive right-hand height the
remaining fan is swept from the top. This keeps both moving arcs
disjoint from the retained polygon except at the prescribed ends.
-/
@[expose] public section
namespace WeakSakuma.Sweep
open Set
noncomputable section

variable {l r w b t u v : ℝ} {x y p : Plane} {d : Plane → R3}

structure Box (d : Plane → R3) (l r w b t : ℝ) : Prop where
  pl : PolyhedralMap d
  inj : InjOn d slab
  lo : -1 ≤ l
  lr : l < r
  rw : r < w
  hi : w ≤ 1
  bot : -1 ≤ b
  bt : b < t
  top : t ≤ 1

namespace Box
variable (B : Box d l r w b t)
include B

theorem room (a : l ≤ p.1) (c : p.1 ≤ w) (h : b ≤ p.2) (k : p.2 ≤ t) : p ∈ slab := by
  rw [slab,mem_setOf_eq,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_le,abs_le]
  exact ⟨⟨B.lo.trans a,c.trans B.hi⟩,B.bot.trans h,k.trans B.top⟩

theorem cell_subset (a : b ≤ x.1) (c : b ≤ x.2) (e : x.1 ≤ y.1)
    (f : x.2 ≤ y.2) (g : y.1 ≤ t) (h : y.2 ≤ t) : trap l r x y ⊆ slab := by
  intro z hz
  obtain ⟨m,n,o,q,_⟩ := trap_bounds B.lr a c e f g h hz
  exact B.room m (n.trans B.rw.le) o q

def Good (d : Plane → R3) (K : Set Plane) := K ⊆ slab ∧ Polygonal (d '' K)

omit B in
theorem Good.union {s u : Set Plane} (m : Good d s) (n : Good d u) : Good d (s ∪ u) :=
  ⟨union_subset m.1 n.1,by rw [image_union]; exact m.2.union n.2⟩

theorem seg (a : x ∈ slab) (c : y ∈ slab) : Good d (segment ℝ x y) :=
  ⟨(PolyhedralOn.square.convex convex_univ).segment_subset a c,B.pl.segment a c⟩

theorem vertical {a : ℝ} (la : l ≤ a) (aw : a ≤ w)
    (bu : b ≤ u) (uv : u ≤ v) (vt : v ≤ t) : Good d (vert a u v) := by
  rw [← seg_vert _ uv]
  exact B.seg (B.room la aw (bu.trans uv) vt) (B.room la aw bu (uv.trans vt))

theorem horizontal {a : ℝ} (ab : b ≤ a) (at' : a ≤ t) : Good d (horiz a r w) := by
  rw [← seg_horiz _ B.rw.le]
  exact B.seg (B.room B.lr.le B.rw.le ab at')
    (B.room (B.lr.trans B.rw).le le_rfl ab at')

theorem border : Good d (frame r w b t) :=
  ((B.horizontal le_rfl B.bt.le).union (B.horizontal B.bt.le le_rfl)).union
    (B.vertical (B.lr.trans B.rw).le le_rfl le_rfl B.bt.le le_rfl)

theorem across (a : b ≤ x.1) (c : x.1 ≤ t) (e : b ≤ x.2) (f : x.2 ≤ t) :
    Good d (seam l r x) :=
  B.seg (B.room le_rfl (B.lr.trans B.rw).le a c) (B.room B.lr.le B.rw.le e f)

theorem last_good (a : b ≤ x.2) (c : x.2 ≤ t) : Good d (lastRest r w b t x) :=
  B.border.union (B.vertical B.lr.le B.rw.le le_rfl a c)

theorem lower_good (a : b ≤ x.2) (c : x.2 ≤ t) (e : b ≤ y.1) (f : y.1 ≤ t) :
    Good d (lowerRest l r w b t x y) :=
  ((B.last_good a c).union
    (B.vertical le_rfl (B.lr.trans B.rw).le e f le_rfl)).union
      (B.across B.bt.le le_rfl B.bt.le le_rfl)

theorem top_good (a : b ≤ x.1) (c : x.1 ≤ u) (e : u ≤ t)
    (f : b ≤ x.2) (g : x.2 ≤ t) : Good d (topRest l r w b t x u) :=
  ((B.last_good f g).union
    (B.vertical le_rfl (B.lr.trans B.rw).le a c e)).union
      (B.across a (c.trans e) f g)

theorem reflect_mem {s : Set Plane} (h : Good d s) (m : p ∈ slab) (z : d p ∈ d '' s) :
    p ∈ s := by
  obtain ⟨q,hq,e⟩ := z
  exact B.inj (h.1 hq) m e ▸ hq

theorem frame_hit (fp : p ∈ frame r w b t) (pr : p.1 ≤ r) :
    p.1 = r ∧ (p.2 = b ∨ p.2 = t) := by
  simp only [frame,horiz,vert,mem_union,mem_setOf_eq] at fp
  have := B.rw
  grind

theorem lower_clear (a : b ≤ x.1) (c : b ≤ x.2) (e : x.1 ≤ y.1)
    (f : x.2 ≤ y.2) (g : y.1 ≤ t) (h : y.2 < t)
    (m : p ∈ trap l r x y) (z : p ∈ lowerRest l r w b t x y) :
    p = (l,y.1) ∨ p = (r,x.2) := by
  obtain ⟨lp,pr,_,pt,L,R,top⟩ := trap_bounds B.lr a c e f g h.le m
  rcases z with ((z|z)|z)|z
  · obtain ⟨j,k⟩ := B.frame_hit z pr
    exact .inr (Prod.ext j (by have := R j; grind))
  · exact .inr (Prod.ext z.1 (le_antisymm z.2.2 (R z.1).1))
  · exact .inl (Prod.ext z.1 (le_antisymm (L z.1).2 z.2.1))
  rw [seam_const B.lr.le] at z
  have j := top h z.1
  exact .inl (Prod.ext j (le_antisymm (L j).2 (g.trans_eq z.1.symm)))

theorem top_clear (a : b ≤ x.1) (e : x.1 ≤ u)
    (f : x.2 < t) (g : u ≤ v) (h : v ≤ t)
    (m : p ∈ trap l r (u,t) (v,t)) (z : p ∈ topRest l r w b t x u) :
    p = (l,u) ∨ p = (r,t) := by
  obtain ⟨lp,pr,_,pt,L,R,_⟩ :=
    trap_bounds (x:=(u,t)) (y:=(v,t)) B.lr (a.trans e) B.bt.le g le_rfl h le_rfl m
  rcases z with ((z|z)|z)|z
  · obtain ⟨j,_⟩ := B.frame_hit z pr
    exact .inr (Prod.ext j (le_antisymm pt (R j).1))
  · exact .inr (Prod.ext z.1 (le_antisymm pt (R z.1).1))
  · exact .inl (Prod.ext z.1 (le_antisymm z.2.2 (L z.1).1))
  exact .inl (trap_above B.lr e f g m z)

theorem last_clear (a : b ≤ x.1) (c : b ≤ x.2) (e : x.1 ≤ u)
    (f : x.2 ≤ t) (g : u ≤ t)
    (m : p ∈ trap l r x (u,t)) (z : p ∈ lastRest r w b t x) :
    p = (r,t) ∨ p = (r,x.2) := by
  obtain ⟨_,pr,_,_,_,R,_⟩ := trap_bounds B.lr a c e f g le_rfl m
  rcases z with z|z
  · obtain ⟨j,k⟩ := B.frame_hit z pr
    rcases k with k|k
    · exact .inr (Prod.ext j (le_antisymm (k.trans_le c) (R j).1))
    exact .inl (Prod.ext j k)
  exact .inr (Prod.ext z.1 (le_antisymm z.2.2 (R z.1).1))

end Box
end
end WeakSakuma.Sweep
end
