module

public import Torus.Second.Base

@[expose] public section

/-! The two gauge factors act by commutators and by the doublet action,
respectively. Hermitian conjugation on the adjoint combines with the
invariant alternating form on the doublet to give the second complex
structure. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.Second

set_option maxHeartbeats 900000

def X (z : Matter) : M 3 := z.fst.val
def Y (z : Matter) : M 3 := z.snd.val

@[simp] theorem X_trace (z : Matter) : (X z).trace = 0 := z.fst.property
@[simp] theorem Y_trace (z : Matter) : (Y z).trace = 0 := z.snd.property
@[simp] theorem X_add (z w : Matter) : X (z+w) = X z + X w := rfl
@[simp] theorem Y_add (z w : Matter) : Y (z+w) = Y z + Y w := rfl
@[simp] theorem X_sub (z w : Matter) : X (z-w) = X z - X w := rfl
@[simp] theorem Y_sub (z w : Matter) : Y (z-w) = Y z - Y w := rfl
@[simp] theorem X_neg (z : Matter) : X (-z) = -X z := rfl
@[simp] theorem Y_neg (z : Matter) : Y (-z) = -Y z := rfl
@[simp] theorem X_smul (r : ℝ) (z : Matter) : X (r • z) = r • X z := rfl
@[simp] theorem Y_smul (r : ℝ) (z : Matter) : Y (r • z) = r • Y z := rfl

theorem matter_ext {a b : Matter} (h : X a = X b) (k : Y a = Y b) : a = b :=
  (WithLp.linearEquiv 2 ℝ (sl 3 × sl 3)).injective
    (Prod.ext (Subtype.ext h) (Subtype.ext k))

def mk (x y : M 3) (h : x.trace = 0) (k : y.trace = 0) : Matter :=
  WithLp.toLp 2 (⟨x,h⟩,⟨y,k⟩)

theorem inner_apply (z w : Matter) : ⟪z,w⟫ = ⟪X z,X w⟫ + ⟪Y z,Y w⟫ := rfl

def part (a : Gauge) (z : Matter) (i : Fin 2) :=
  a.snd.val i 0 • X z + a.snd.val i 1 • Y z

def act (a : Gauge) (z : Matter) : Matter :=
  mk (ad a.fst.val (X z) + part a z 0) (ad a.fst.val (Y z) + part a z 1)
    (by simp [part]) (by simp [part])

@[simp] theorem X_act (a : Gauge) (z : Matter) :
    X (act a z) = ad a.fst.val (X z) + part a z 0 := rfl

@[simp] theorem Y_act (a : Gauge) (z : Matter) :
    Y (act a z) = ad a.fst.val (Y z) + part a z 1 := rfl

def rho : Gauge →ₗ[ℝ] Matter →ₗ[ℝ] Matter :=
  LinearMap.mk₂ ℝ act
    (by intros; apply matter_ext <;> simp [ad,part,add_smul,add_mul,mul_add] <;> abel)
    (by intros; apply matter_ext <;> simp [ad,part,smul_sub,smul_add,-Complex.real_smul,smul_assoc])
    (by intros; apply matter_ext <;> simp [ad_add,part,smul_add] <;> abel)
    (by intro r a z; apply matter_ext <;>
      simp [ad,part,smul_sub,smul_add,smul_comm _ r])

private theorem mixed (a b : Gauge) (z : Matter) (i : Fin 2) :
    part a (act b z) i = ad b.fst.val (part a z i) +
      (a.snd.val * b.snd.val) i 0 • X z + (a.snd.val * b.snd.val) i 1 • Y z := by
  simp only [part,X_act,Y_act,ad_add,ad_smul,Matrix.mul_apply,Fin.sum_univ_two,
    add_smul,smul_add,smul_smul]
  abel

theorem act_rep (a b : Gauge) (z : Matter) :
    act (bracket a b) z = act a (act b z) - act b (act a z) := by
  have hp (i : Fin 2) : part (bracket a b) z i =
      ((a.snd.val * b.snd.val) i 0 - (b.snd.val * a.snd.val) i 0) • X z +
      ((a.snd.val * b.snd.val) i 1 - (b.snd.val * a.snd.val) i 1) • Y z := rfl
  apply matter_ext <;>
    simp only [X_sub,Y_sub,X_act,Y_act,mixed,hp,sub_smul,bracket_fst,comm_val,
      ad_jac,ad_add] <;> abel

private theorem cshift (c : ℂ) (x y : M 3) : ⟪c • x,y⟫ = ⟪x,conj c • y⟫ := by
  change ((c • x)*yᴴ).trace.re = (x*(conj c • y)ᴴ).trace.re
  simp

theorem entry (a : su 2) (i j : Fin 2) : conj (a.val i j) = -a.val j i :=
  congrArg (fun m : M 2 => m j i) a.property.1

theorem act_skew (a : Gauge) (z w : Matter) : ⟪act a z,w⟫ = -⟪z,act a w⟫ := by
  simp only [inner_apply,X_act,Y_act,part,inner_add_left,inner_add_right,ad_skew,cshift,
    entry,neg_smul,inner_neg_right]
  ring

def rot : Matter →ₗ[ℝ] Matter where
  toFun z := mk (Complex.I • X z) (Complex.I • Y z) (by simp) (by simp)
  map_add' := by intros; apply matter_ext <;> simp [mk,X,Y,smul_add]
  map_smul' := by intro r z; apply matter_ext <;> simp [mk,X,Y,smul_comm _ r]

def J : Matter →ₗ[ℝ] Matter where
  toFun z := mk (Y z)ᴴ (-(X z)ᴴ) (by simp) (by simp)
  map_add' := by intros; apply matter_ext <;> simp [mk,X,Y,add_comm]
  map_smul' := by intros; apply matter_ext <;> simp [mk,X,Y]

@[simp] theorem X_rot (z : Matter) : X (rot z) = Complex.I • X z := rfl
@[simp] theorem Y_rot (z : Matter) : Y (rot z) = Complex.I • Y z := rfl
@[simp] theorem X_J (z : Matter) : X (J z) = (Y z)ᴴ := rfl
@[simp] theorem Y_J (z : Matter) : Y (J z) = -(X z)ᴴ := rfl

theorem rot_skew (z w : Matter) : ⟪rot z,w⟫ = -⟪z,rot w⟫ := by
  simp only [inner_apply,X_rot,Y_rot,cshift,Complex.conj_I,neg_smul,inner_neg_right,neg_add]

private theorem star_shift (x y : M 3) : ⟪xᴴ,y⟫ = ⟪x,yᴴ⟫ := by
  change (xᴴ * yᴴ).trace.re = (x * (yᴴ)ᴴ).trace.re
  rw [← conjTranspose_mul,trace_conjTranspose,Complex.star_def, Complex.conj_re,
    trace_mul_comm,conjTranspose_conjTranspose]

theorem J_skew (z w : Matter) : ⟪J z,w⟫ = -⟪z,J w⟫ := by
  simp only [inner_apply,X_J,Y_J,inner_neg_left,inner_neg_right,star_shift]
  ring

theorem J_rot (z : Matter) : J (rot z) = -rot (J z) := by
  apply matter_ext <;> simp

theorem rot_rot (z : Matter) : rot (rot z) = -z := by
  apply matter_ext <;> simp [smul_smul]

theorem J_J (z : Matter) : J (J z) = -z := by
  apply matter_ext <;> simp

theorem act_rot (a : Gauge) (z : Matter) : act a (rot z) = rot (act a z) := by
  apply matter_ext <;> simp [part,ad_smul,smul_add,smul_comm _ Complex.I]

theorem act_J (a : Gauge) (z : Matter) : act a (J z) = J (act a z) := by
  have h : a.snd.val 1 1 = -a.snd.val 0 0 := by
    have e := a.snd.property.2
    rw [trace,Fin.sum_univ_two] at e
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
  apply matter_ext <;>
    simp only [X_act,Y_act,X_J,Y_J,part,conjTranspose_add,conjTranspose_smul,
      Complex.star_def,entry,h,smul_neg,neg_smul,neg_neg,← ad_star] <;>
    simp [ad,entry] <;> abel

def R : Fin 3 → Matter →ₗ[ℝ] Matter := ![rot,J,rot.comp J]

theorem R_skew (i : Fin 3) (x y : Matter) : ⟪R i x,y⟫ = -⟪x,R i y⟫ := by
  fin_cases i
  · exact rot_skew _ _
  · exact J_skew _ _
  · change ⟪rot (J x),y⟫ = -⟪x,rot (J y)⟫
    rw [rot_skew,J_skew,J_rot,inner_neg_right,neg_neg]

theorem R_square (i : Fin 3) (x : Matter) : R i (R i x) = -x := by
  fin_cases i <;> simp [R,J_rot,rot_rot,J_J]

theorem R_anti (i j : Fin 3) (h : i ≠ j) (x : Matter) :
    R i (R j x) = -R j (R i x) := by
  fin_cases i <;> fin_cases j <;> simp_all [R,J_rot,rot_rot,J_J]

theorem R_comm (a : Gauge) (i : Fin 3) (x : Matter) : act a (R i x) = R i (act a x) := by
  fin_cases i <;> simp [R,act_J,act_rot]

def model : Action Gauge Matter where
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

end Torus.Second
