module

public import Torus.Polynomial

@[expose] public section

/-! A real orthonormal basis gives a useful redundant set of holomorphic
coordinates. Taking the real and imaginary parts and summing the two
basis expansions recovers twice the original vector. -/
noncomputable section
open Module
open scoped RealInnerProductSpace
namespace Torus.Action

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (A : Action G V) {σ : Type} [Fintype σ]

def evaluate (v : σ → V) (z : σ → ℂ) : V :=
  ∑ i, ((z i).re • v i + (z i).im • A.R 0 (v i))

structure Presentation (A : Action G V) (σ : Type) [Fintype σ] where
  c : A.Coordinates σ
  v : σ → V
  left_inv : ∀ x, A.evaluate v (c.point x) = x

theorem Presentation.injective (P : A.Presentation σ) : Function.Injective P.c.point :=
  Function.LeftInverse.injective P.left_inv

variable [FiniteDimensional ℝ V]

def basisCoordinates (e : OrthonormalBasis σ ℝ V) : A.Coordinates σ where
  coord i := Complex.ofRealCLM.comp (innerSL ℝ (e i)) -
    Complex.I • (Complex.ofRealCLM.comp
      ((innerSL ℝ (e i)).comp (A.R 0).toContinuousLinearMap))
  complex := by
    intro i x
    change (↑⟪e i,A.R 0 x⟫ : ℂ) - Complex.I * ↑⟪e i,A.R 0 (A.R 0 x)⟫ =
      Complex.I * (↑⟪e i,x⟫ - Complex.I * ↑⟪e i,A.R 0 x⟫)
    rw [A.square,inner_neg_right,Complex.ofReal_neg,mul_sub,← mul_assoc,Complex.I_mul_I]
    ring

theorem basisCoordinates_point (e : OrthonormalBasis σ ℝ V) (x : V) (i : σ) :
    (A.basisCoordinates e).point x i = ↑⟪e i,x⟫ - Complex.I * ↑⟪e i,A.R 0 x⟫ := rfl

def basisPresentation (e : OrthonormalBasis σ ℝ V) : A.Presentation σ where
  c := A.basisCoordinates e
  v i := (2:ℝ)⁻¹ • e i
  left_inv := by
    intro x
    simp only [evaluate,basisCoordinates_point,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,
      mul_zero,sub_zero,Complex.sub_im,Complex.mul_im,one_mul,zero_add,zero_sub,
      Finset.sum_add_distrib]
    have h (y : V) : ∑ i, ⟪e i,y⟫ • (2:ℝ)⁻¹ • e i = (2:ℝ)⁻¹ • y := by
      simp_rw [smul_comm _ (2:ℝ)⁻¹]
      rw [← Finset.smul_sum,e.sum_repr']
    simp only [neg_smul,← map_smul,← map_sum,Finset.sum_neg_distrib,h]
    simp only [map_neg,map_smul,A.square,smul_neg,neg_neg]
    rw [← add_smul]
    norm_num

def presentation : A.Presentation (Fin (finrank ℝ V)) :=
  A.basisPresentation (stdOrthonormalBasis ℝ V)

end Torus.Action
