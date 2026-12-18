module
public import SweepClear
public import Collapse

/-!
# Ambient moves in the three parts of a strip
-/
@[expose] public section
namespace WeakSakuma.Sweep.Box
open Set
noncomputable section

variable {l r w b t u v : ℝ} {x y : Plane} {d : Plane → R3}
  (B : Box d l r w b t)
include B

theorem bottom_move (step : CellStep d l r b t x y) (h : y.2 < t) :
    AmbientIsotopic (d '' track l r w b t x t) (d '' track l r w b t y t) := by
  obtain ⟨a,c,e,f,g,ht,aff⟩ := step
  have sub := B.cell_subset a c e f g ht
  have good := B.lower_good (x := x) (y := y) c (f.trans ht) (a.trans e) g
  rw [lower_old (r:=r) e g,lower_new (l:=l) (x:=x) (y:=y) c f,image_union d (lowerRest l r w b t x y),image_union d (lowerRest l r w b t x y)]
  exact cell_slide B.lr e f good.2 (B.inj.mono sub) aff
    (fun _ m z => B.lower_clear a c e f g h m (B.reflect_mem good (sub m) z))

theorem upper_move (a : b ≤ x.1) (c : b ≤ x.2) (e : x.1 ≤ u)
    (f : x.2 < t) (step : CellStep d l r b t (u,t) (v,t)) :
    AmbientIsotopic (d '' track l r w b t x v) (d '' track l r w b t x u) := by
  obtain ⟨h,i,j,k,m,n,aff⟩ := step
  have sub := B.cell_subset (x:=(u,t)) (y:=(v,t)) h i j k m n
  have good := B.top_good a e (le_trans j m) c f.le
  rw [upper_old e j,upper_new,image_union d (topRest l r w b t x u),image_union d (topRest l r w b t x u)]
  exact cell_top B.lr j good.2 (B.inj.mono sub) aff
    (fun _ q z => B.top_clear a e f j m q (B.reflect_mem good (sub q) z))

theorem last_move (step : CellStep d l r b t x (u,t)) (lt : x.2 < t) :
    AmbientIsotopic (d '' track l r w b t x u) (d '' rectRim r w b t) := by
  obtain ⟨a,c,e,f,g,h,aff⟩ := step
  have sub := B.cell_subset (y:=(u,t)) a c e f g h
  have good := B.last_good (x:=x) c lt.le
  rw [last_old e,← finish (x:=x) B.rw.le c lt.le,image_union d (lastRest r w b t x),image_union d (lastRest r w b t x)]
  exact cell_collapse B.lr e lt good.2 (B.inj.mono sub) aff
    (fun _ q z => B.last_clear a c e lt.le g q (B.reflect_mem good (sub q) z))

end
end WeakSakuma.Sweep.Box
end
