module

public import Torus.Gauge
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-! The compact gauge algebra of row (vi), with the sum metric. -/
noncomputable section
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.VI

abbrev GroupAlg := WithLp 2 (Gauge 4 true × Gauge 3 false)

def bracket : GroupAlg →ₗ[ℝ] GroupAlg →ₗ[ℝ] GroupAlg :=
  LinearMap.mk₂ ℝ (fun a b => WithLp.toLp 2
    (gaugeBr 4 true a.fst b.fst, gaugeBr 3 false a.snd b.snd))
    (by intros; simp; rfl)
    (by intros; simp; rfl)
    (by intros; simp; rfl)
    (by intros; simp; rfl)

@[simp] theorem bracket_fst (a b : GroupAlg) :
    (bracket a b).fst = gaugeBr 4 true a.fst b.fst := rfl

@[simp] theorem bracket_snd (a b : GroupAlg) :
    (bracket a b).snd = gaugeBr 3 false a.snd b.snd := rfl

end Torus.VI
