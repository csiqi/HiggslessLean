module

public import Torus.Conjugacy
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! In row (ii) a field is an SU(2) doublet of traceless complex matrices.
We work with the compact real forms in both gauge factors. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.Second

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

instance matInner (n : ℕ) : InnerProductSpace ℝ (M n) where
  inner x y := (x * yᴴ).trace.re
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = (x * xᴴ).trace.re
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [Real.rpow_two, Complex.sq_norm]
  conj_inner_symm x y := by
    change (y * xᴴ).trace.re = (x * yᴴ).trace.re
    rw [← Complex.conj_re (y * xᴴ).trace, ← Complex.star_def, ← trace_conjTranspose]
    simp
  add_left x y z := by
    change ((x + y) * zᴴ).trace.re = _
    rw [add_mul, trace_add, Complex.add_re]
  smul_left x y r := by
    change ((r • x) * yᴴ).trace.re = r * (x * yᴴ).trace.re
    simp [Complex.real_smul]

def su (n : ℕ) : Submodule ℝ (M n) where
  carrier := {a | aᴴ = -a ∧ a.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ta⟩ ⟨hb,tb⟩
    simp [ha,hb,ta,tb,add_comm]
  smul_mem' := by
    rintro r a ⟨ha,ta⟩
    simp [ha,ta]

def sl (n : ℕ) : Submodule ℝ (M n) where
  carrier := {a | a.trace = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; exact (trace_add _ _).trans (by rw [ha,hb,add_zero])
  smul_mem' := by intro r a ha; exact (trace_smul _ _).trans (by rw [ha,smul_zero])

def ad (a b : M n) := a*b - b*a

@[simp] theorem ad_trace (a b : M n) : (ad a b).trace = 0 := by
  rw [ad,trace_sub,trace_mul_comm,sub_self]

theorem ad_mem (a b : su n) : ad a.val b.val ∈ su n :=
  ⟨by simp [ad,a.property.1,b.property.1], ad_trace _ _⟩

theorem ad_add (a b c : M n) : ad a (b+c) = ad a b + ad a c := by
  unfold ad; rw [add_mul,mul_add]; abel

theorem ad_smul (a b : M n) (r : ℂ) : ad a (r • b) = r • ad a b := by
  simp [ad,smul_sub]

theorem ad_star (a : su n) (b : M n) : ad a.val bᴴ = (ad a.val b)ᴴ := by
  simp [ad,a.property.1,sub_eq_add_neg,add_comm]

theorem ad_jac (a b c : M n) : ad (ad a b) c = ad a (ad b c) - ad b (ad a c) := by
  simp only [ad,sub_mul,mul_sub,mul_assoc]; abel

theorem ad_skew (a : su n) (x y : M n) : ⟪ad a.val x,y⟫ = -⟪x,ad a.val y⟫ := by
  change (ad a.val x * yᴴ).trace.re = -(x * (ad a.val y)ᴴ).trace.re
  rw [← ad_star, ad,ad,sub_mul,mul_sub,
    trace_sub,trace_sub,trace_mul_cycle a.val x yᴴ,
    trace_mul_cycle yᴴ a.val x,← mul_assoc, ← mul_assoc]
  simp

def commutator (n : ℕ) : su n →ₗ[ℝ] su n →ₗ[ℝ] su n :=
  LinearMap.mk₂ ℝ (fun a b => ⟨_,ad_mem a b⟩)
    (by intros; apply Subtype.ext; simp [ad,add_mul,mul_add]; abel)
    (by intros; apply Subtype.ext; simp [ad,smul_sub])
    (by intros; apply Subtype.ext; simp [ad_add])
    (by intros; apply Subtype.ext; simp [ad,smul_sub])

@[simp] theorem comm_val (a b : su n) : (commutator n a b).val = ad a.val b.val := rfl

theorem comm_alt (a b : su n) : commutator n a b = -commutator n b a := by
  apply Subtype.ext; simp [ad]

theorem comm_jac (a b c : su n) : commutator n a (commutator n b c) =
    commutator n (commutator n a b) c + commutator n b (commutator n a c) := by
  apply Subtype.ext; simp only [Submodule.coe_add,comm_val,ad_jac,sub_add_cancel]

abbrev Gauge := WithLp 2 (su 3 × su 2)
abbrev Matter := WithLp 2 (sl 3 × sl 3)

theorem gauge_ext {a b : Gauge} (h : a.fst = b.fst) (k : a.snd = b.snd) : a = b :=
  (WithLp.linearEquiv 2 ℝ (su 3 × su 2)).injective (Prod.ext h k)

def bracket : Gauge →ₗ[ℝ] Gauge →ₗ[ℝ] Gauge :=
  LinearMap.mk₂ ℝ (fun a b => WithLp.toLp 2
    (commutator 3 a.fst b.fst, commutator 2 a.snd b.snd))
    (by intros; simp; rfl)
    (by intros; simp; rfl)
    (by intros; simp; rfl)
    (by intros; simp; rfl)

@[simp] theorem bracket_fst (a b : Gauge) :
    (bracket a b).fst = commutator 3 a.fst b.fst := rfl

@[simp] theorem bracket_snd (a b : Gauge) :
    (bracket a b).snd = commutator 2 a.snd b.snd := rfl

theorem bracket_alt (a b : Gauge) : bracket a b = -bracket b a :=
  gauge_ext (comm_alt _ _) (comm_alt _ _)

theorem bracket_jac (a b c : Gauge) :
    bracket a (bracket b c) = bracket (bracket a b) c + bracket b (bracket a c) :=
  gauge_ext (comm_jac _ _ _) (comm_jac _ _ _)

theorem bracket_inv (a b c : Gauge) : ⟪bracket a b,c⟫ = -⟪b,bracket a c⟫ := by
  change ⟪ad a.fst.val b.fst.val,c.fst.val⟫ + ⟪ad a.snd.val b.snd.val,c.snd.val⟫ =
    -(⟪b.fst.val,ad a.fst.val c.fst.val⟫ + ⟪b.snd.val,ad a.snd.val c.snd.val⟫)
  rw [ad_skew,ad_skew,neg_add]

end Torus.Second
