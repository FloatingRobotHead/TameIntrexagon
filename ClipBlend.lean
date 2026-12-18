module
public import FrameTube
@[expose] public section
namespace WeakSakuma.Position
noncomputable section

def cut (t u : ℝ) := max (-t) (min u t)

def blend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t u : ℝ) (a b : E) :=
  (u - cut t u) • a + cut t u • b

def joinMap (δ : ℝ) (C D A B P Q : R3) (t u v : ℝ) :=
  (1-t) • C + t • D + δ • blend t u A B + δ • blend t v P Q

end
end WeakSakuma.Position
end
