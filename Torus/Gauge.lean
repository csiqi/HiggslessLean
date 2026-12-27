module

public import Torus.Base
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-! In a basis of opposite charges, the compact factors are the skew Hermitian
matrices commuting with a quaternionic or real structure. The flag `sp` is
true for USp and false for SO. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.VI

abbrev I (n : ℕ) := Fin n × Bool
abbrev Mat (n : ℕ) := Matrix (I n) (I n) ℂ

variable {n : ℕ} {sp : Bool}

def barIdx (p : I n) : I n := (p.1, !p.2)

@[simp] theorem barIdx_barIdx (p : I n) : barIdx (barIdx p) = p := by
  simp [barIdx]

def barEquiv (n : ℕ) : I n ≃ I n :=
  ⟨barIdx, barIdx, barIdx_barIdx, barIdx_barIdx⟩

@[simp] theorem barEquiv_apply (p : I n) : barEquiv n p = barIdx p := rfl

def sign (sp : Bool) (p : I n) : ℂ := if sp && p.2 then -1 else 1

@[simp] theorem conj_sign (sp : Bool) (p : I n) : conj (sign sp p) = sign sp p := by
  unfold sign
  split <;> simp

@[simp] theorem sign_mul_sign (sp : Bool) (p : I n) : sign sp p * sign sp p = 1 := by
  unfold sign
  split <;> simp

@[simp] theorem sign_ne_zero (sp : Bool) (p : I n) : sign sp p ≠ 0 := by
  unfold sign
  split <;> simp

theorem sign_bar (sp : Bool) (p : I n) :
    sign sp (barIdx p) = (if sp then -1 else 1) * sign sp p := by
  rcases p with ⟨i,_|_⟩ <;> cases sp <;> simp [sign,barIdx]

def Gauge (n : ℕ) (sp : Bool) : Submodule ℝ (Mat n) where
  carrier := {M | Mᴴ = -M ∧ ∀ p q, M p q * sign sp q =
    sign sp p * conj (M (barIdx p) (barIdx q))}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨hM,kM⟩ ⟨hN,kN⟩
    constructor
    · simp [hM,hN,add_comm]
    · intro p q
      simp only [Matrix.add_apply, add_mul, kM, kN, map_add, mul_add]
  smul_mem' := by
    rintro r M ⟨hM,kM⟩
    constructor
    · simp [hM]
    · intro p q
      simp only [Matrix.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
        mul_assoc, kM]
      ring

theorem gauge_skew (M : Gauge n sp) (p q : I n) :
    conj (M.val q p) = -M.val p q :=
  congrArg (fun N : Mat n => N p q) M.property.1

theorem gauge_real (M : Gauge n sp) (p q : I n) :
    M.val p q * sign sp q = sign sp p * conj (M.val (barIdx p) (barIdx q)) :=
  M.property.2 p q

theorem gauge_form (M : Gauge n sp) (p q : I n) :
    sign sp p * M.val (barIdx p) q + sign sp (barIdx q) * M.val (barIdx q) p = 0 := by
  have h := gauge_real M (barIdx p) q
  rw [barIdx_barIdx, gauge_skew, sign_bar] at h
  rw [sign_bar]
  apply mul_right_cancel₀ (sign_ne_zero sp q)
  rw [zero_mul, add_mul, mul_assoc, h]
  have h₁ := sign_mul_sign sp p
  have h₂ := sign_mul_sign sp q
  linear_combination - (if sp then -1 else (1:ℂ)) * M.val (barIdx q) p * h₁ +
    (if sp then -1 else (1:ℂ)) * M.val (barIdx q) p * h₂

private theorem real_mul (M N : Gauge n sp) (p q : I n) :
    (M.val * N.val) p q * sign sp q =
      sign sp p * conj ((M.val * N.val) (barIdx p) (barIdx q)) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (barEquiv n) _ _ ?_
  intro i
  simp only [barEquiv_apply, map_mul]
  rw [mul_assoc, gauge_real N, ← mul_assoc, gauge_real M, mul_assoc]

theorem gaugeBr_mem (M N : Gauge n sp) :
    M.val * N.val - N.val * M.val ∈ Gauge n sp := by
  constructor
  · simp [M.property.1,N.property.1]
  · intro p q
    rw [Matrix.sub_apply,Matrix.sub_apply,sub_mul,real_mul,real_mul,map_sub,mul_sub]

def gaugeBr (n : ℕ) (sp : Bool) : Gauge n sp →ₗ[ℝ] Gauge n sp →ₗ[ℝ] Gauge n sp :=
  LinearMap.mk₂ ℝ (fun M N => ⟨_,gaugeBr_mem M N⟩)
    (by intros; apply Subtype.ext; simp [add_mul,mul_add]; abel)
    (by intros; apply Subtype.ext; simp [smul_sub])
    (by intros; apply Subtype.ext; simp [add_mul,mul_add]; abel)
    (by intros; apply Subtype.ext; simp [smul_sub])

@[simp] theorem gaugeBr_val (M N : Gauge n sp) :
    (gaugeBr n sp M N).val = M.val * N.val - N.val * M.val := rfl

def signedAt {W : Type} [Neg W] (x : Fin n → W) (p : I n) : W := if p.2 then -x p.1 else x p.1

@[simp] theorem signedAt_bar {W : Type} [AddCommGroup W] (x : Fin n → W) (p : I n) :
    signedAt x (barIdx p) = -signedAt x p := by
  rcases p with ⟨i,_|_⟩ <;> simp [barIdx,signedAt]

theorem gaugeDiag_mem (sp : Bool) (x : Fin n → ℝ) :
    diagonal (fun p => Complex.I * ↑(signedAt x p)) ∈ Gauge n sp := by
  constructor
  · ext p q
    by_cases hp : p = q
    · subst q
      simp
    · simp [diagonal_apply_ne _ hp, diagonal_apply_ne _ (Ne.symm hp)]
  · intro p q
    by_cases hp : p = q
    · subst q
      simp [mul_comm]
    · have hb : barIdx p ≠ barIdx q := (barEquiv n).injective.ne hp
      simp [diagonal_apply_ne _ hp, diagonal_apply_ne _ hb]

def gaugeDiag (n : ℕ) (sp : Bool) : (Fin n → ℝ) →ₗ[ℝ] Gauge n sp where
  toFun := fun x => ⟨_,gaugeDiag_mem sp x⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    simp only [Submodule.coe_add,diagonal_add]
    congr 1
    funext p
    simp only [signedAt,Pi.add_apply]
    split <;> simp [add_comm,mul_add]
  map_smul' := by
    intro r x
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply, ← diagonal_smul]
    congr 1
    funext p
    simp only [signedAt,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
    split <;> push_cast <;> ring

@[simp] theorem gaugeDiag_val (x : Fin n → ℝ) :
    (gaugeDiag n sp x).val = diagonal (fun p => Complex.I * ↑(signedAt x p)) := rfl

def orderPair (sp : Bool) (p q : I n) : Prop :=
  if sp then toLex p ≤ toLex q else toLex p < toLex q

instance (sp : Bool) (p q : I n) : Decidable (orderPair sp p q) := by
  unfold orderPair
  infer_instance

abbrev PairIndex (sp : Bool) (n : ℕ) := {z : I n × I n // orderPair sp z.1 z.2}

instance matInner (n : ℕ) : InnerProductSpace ℝ (Mat n) where
  inner x y := (x * yᴴ).trace.re
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = (x * xᴴ).trace.re
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Real.rpow_two, Complex.sq_norm]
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

theorem gaugeBr_alt (a b : Gauge n sp) :
    gaugeBr n sp a b = -gaugeBr n sp b a := by
  apply Subtype.ext
  simp

theorem gaugeBr_jacobi (a b c : Gauge n sp) :
    gaugeBr n sp a (gaugeBr n sp b c) =
      gaugeBr n sp (gaugeBr n sp a b) c + gaugeBr n sp b (gaugeBr n sp a c) := by
  apply Subtype.ext
  simp only [gaugeBr_val, Submodule.coe_add, sub_mul, mul_sub, mul_assoc]
  abel

theorem gauge_inner (a b : Gauge n sp) : ⟪a,b⟫ = -(a.val * b.val).trace.re := by
  change (a.val * b.valᴴ).trace.re = _
  simp [b.property.1]

theorem gaugeBr_inv (a b c : Gauge n sp) :
    ⟪gaugeBr n sp a b,c⟫ = -⟪b,gaugeBr n sp a c⟫ := by
  rw [gauge_inner, gauge_inner, gaugeBr_val, gaugeBr_val, sub_mul, mul_sub,
    trace_sub, trace_sub, trace_mul_cycle a.val b.val c.val,
    trace_mul_cycle c.val a.val b.val, ← mul_assoc, ← mul_assoc]
  simp

theorem gaugeDiag_injective (n : ℕ) (sp : Bool) :
    Function.Injective (gaugeDiag n sp) := by
  intro x y h
  funext i
  have e := congrArg (fun a : Gauge n sp => (a.val (i,false) (i,false)).im) h
  simpa [signedAt] using e

theorem gaugeDiag_comm (sp : Bool) (x y : Fin n → ℝ) :
    gaugeBr n sp (gaugeDiag n sp x) (gaugeDiag n sp y) = 0 := by
  apply Subtype.ext
  simp [diagonal_mul_diagonal, mul_comm]

theorem gaugeDiag_entry (x : Fin n → ℝ) (a : Gauge n sp) (p q : I n) :
    (gaugeBr n sp (gaugeDiag n sp x) a).val p q =
      (Complex.I * ↑(signedAt x p - signedAt x q)) * a.val p q := by
  rw [gaugeBr_val, gaugeDiag_val, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  push_cast
  ring

def regularValues (n : ℕ) (i : Fin n) : ℝ := (i.val : ℝ) + 1

theorem regular_injective (n : ℕ) : Function.Injective (signedAt (regularValues n)) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> simp [signedAt, regularValues] at h ⊢
  all_goals first | exact Fin.ext h | linarith [show (0 : ℝ) ≤ i.val by positivity, show (0 : ℝ) ≤ j.val by positivity]

theorem gauge_regular (a : Gauge n sp)
    (h : gaugeBr n sp (gaugeDiag n sp (regularValues n)) a = 0) :
    a ∈ LinearMap.range (gaugeDiag n sp) := by
  refine ⟨fun i => (a.val (i,false) (i,false)).im, ?_⟩
  apply Subtype.ext
  ext p q
  by_cases he : p = q
  · subst q
    have hp : (a.val p p).re = 0 := by
      have e := congrArg Complex.re (gauge_skew a p p)
      rw [Complex.conj_re, Complex.neg_re] at e
      linarith
    have e := gauge_real a p p
    rcases p with ⟨i,_|_⟩
    · simp [signedAt,Complex.ext_iff,hp]
    · rw [mul_comm, mul_right_inj' (sign_ne_zero sp _)] at e
      have hi := congrArg Complex.im e
      simp [barIdx] at hi
      simp [signedAt,Complex.ext_iff,hp,hi]
  · have e := gaugeDiag_entry (regularValues n) a p q
    have hn := sub_ne_zero.mpr ((regular_injective n).ne he)
    rw [h] at e
    simp [Complex.I_ne_zero, hn, -Complex.ofReal_sub] at e
    simp [diagonal_apply_ne _ he, e]
end Torus.VI
