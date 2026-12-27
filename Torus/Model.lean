module

public import Torus.Quaternionic
public import Torus.Cartan
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! The compact quaternionic representation of theory (vi). We use I to
split the three real equations into the real and complex moment maps. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.VI
set_option maxHeartbeats 1200000

def rot : Matter →ₗ[ℝ] Matter := Complex.I • (LinearMap.id : Matter →ₗ[ℝ] Matter)

theorem rot_apply (x : Matter) : rot x = Complex.I • x := rfl

theorem rot_skew (x y : Matter) : ⟪rot x,y⟫ = -⟪x,rot y⟫ := by
  rw [rot_apply,rot_apply,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ x,
    inner_smul_left x y Complex.I,inner_smul_right x y Complex.I,Complex.conj_I,neg_mul,map_neg]

theorem rot_rot (x : Matter) : rot (rot x) = -x := by
  rw [rot_apply,rot_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem J_rot (x : Matter) : J (rot x) = -rot (J x) := by
  rw [rot_apply,rot_apply,J_anti,Complex.conj_I,neg_smul]

theorem rot_act (a : GroupAlg) (x : Matter) : act a (rot x) = rot (act a x) := by
  apply matter_ext <;> intros <;>
    simp [rot_apply,onTwo,onThree,mul_add,Finset.mul_sum,mul_left_comm _ Complex.I]

def R : Fin 3 → Matter →ₗ[ℝ] Matter := ![rot, J, rot.comp J]

theorem R_skew (i : Fin 3) (x y : Matter) : ⟪R i x,y⟫ = -⟪x,R i y⟫ := by
  fin_cases i
  · exact rot_skew _ _
  · exact J_skew _ _
  · change ⟪rot (J x),y⟫ = -⟪x,rot (J y)⟫
    rw [rot_skew,J_skew,J_rot,inner_neg_right,neg_neg]

theorem R_square (i : Fin 3) (x : Matter) : R i (R i x) = -x := by
  fin_cases i <;> simp [R,J_rot,rot_rot,J_sq]

theorem R_anti (i j : Fin 3) (h : i ≠ j) (x : Matter) :
    R i (R j x) = -R j (R i x) := by
  fin_cases i <;> fin_cases j <;> simp_all [R,J_rot,rot_rot,J_sq]

theorem R_comm (a : GroupAlg) (i : Fin 3) (x : Matter) :
    act a (R i x) = R i (act a x) := by
  fin_cases i <;> simp [R,J_act,rot_act]

def model : Action GroupAlg Matter where
  br := bracket
  ρ := rho
  R := R
  alt := bracket_alt
  inv := bracket_inv
  rep := act_rep
  skew := act_skew
  comm := R_comm
  skewR := R_skew
  square := R_square
  anti := R_anti
  ij := fun _ => rfl

/-- Real moment map tested against all compact generators. -/
def DTerms (x : Matter) : Prop := ∀ a : GroupAlg, (inner ℂ x (act a x)).im = 0

private theorem inner_rot (x y : Matter) : ⟪rot x,y⟫ = (inner ℂ x y).im := by
  rw [real_inner_eq_re_inner ℂ,rot_apply,inner_smul_left x y Complex.I,Complex.conj_I,neg_mul]
  change (-(Complex.I * inner ℂ x y)).re = _
  simp

theorem zero_iff (x : Matter) : model.ZeroMoment x ↔
    DTerms x ∧ ∀ a : GroupAlg, inner ℂ (J x) (act a x) = 0 := by
  constructor
  · intro h
    constructor
    · intro a; rw [← inner_rot]; exact h 0 a
    · intro a
      apply Complex.ext
      · have e : ⟪J x,act a x⟫ = 0 := h 1 a
        exact e
      · rw [← inner_rot]; exact h 2 a
  · rintro ⟨hd,hf⟩ i a
    change ⟪R i x,act a x⟫ = 0
    fin_cases i
    · exact (inner_rot _ _).trans (hd a)
    · change (inner ℂ (J x) (act a x)).re = 0
      rw [hf]; rfl
    · change ⟪rot (J x),act a x⟫ = 0
      rw [inner_rot,hf]; rfl

end Torus.VI
