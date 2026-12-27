module

public import Torus.First.Tensor
public import Torus.Quotient
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! We keep the metric inherited from the tensor cube. The quaternionic
structure is the product of the three defining structures. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.First
open VI
set_option maxHeartbeats 1200000

abbrev Axes := Slot × Slot × Slot
abbrev Space := EuclideanSpace ℂ Axes

def components (x : Space) (p q r : Slot) := x (p,q,r)

def kernel : Submodule ℂ Space where
  carrier := {x | Traceless (components x)}
  zero_mem' := by simp [Traceless,Alternates,components,contraction,swapLast]
  add_mem' := by
    intro x y hx hy
    change Traceless (components x + components y)
    refine ⟨?_,fun r => ?_,fun r => ?_⟩
    · intro p q r
      simp only [Pi.add_apply,hx.1 p q r,hy.1 p q r,neg_add]
    · simpa only [contraction,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_zero] using
        congrArg₂ (· + ·) (hx.2.1 r) (hy.2.1 r)
    · simpa only [contraction,swapLast,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_zero] using
        congrArg₂ (· + ·) (hx.2.2 r) (hy.2.2 r)
  smul_mem' := by
    intro c x hx
    change Traceless (c • components x)
    refine ⟨?_,fun r => ?_,fun r => ?_⟩
    · intro p q r
      simp only [Pi.smul_apply,smul_eq_mul,hx.1 p q r,mul_neg]
    · simpa only [contraction,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,
        Finset.mul_sum,mul_zero] using congrArg (c * ·) (hx.2.1 r)
    · simpa only [contraction,swapLast,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,
        Finset.mul_sum,mul_zero] using congrArg (c * ·) (hx.2.2 r)

abbrev Scalars := ↥kernel

instance realScalars : InnerProductSpace ℝ Scalars := InnerProductSpace.rclikeToReal ℂ Scalars

def entry (x : Scalars) := components x.val
def point (f : Cube) (h : Traceless f) : Scalars :=
  ⟨WithLp.toLp 2 (fun t => f t.1 t.2.1 t.2.2),h⟩

theorem trace_free (x : Scalars) : Traceless (entry x) := x.property

@[ext] theorem ext {x y : Scalars} (h : ∀ p q r, entry x p q r = entry y p q r) : x = y := by
  apply Subtype.ext
  apply PiLp.ext
  rintro ⟨p,q,r⟩
  exact h p q r

@[simp] theorem entry_point (f : Cube) (h : Traceless f) : entry (point f h) = f := rfl
@[simp] theorem entry_zero : entry 0 = 0 := rfl
@[simp] theorem entry_add (x y : Scalars) : entry (x+y) = entry x + entry y := rfl
@[simp] theorem entry_sub (x y : Scalars) : entry (x-y) = entry x - entry y := rfl
@[simp] theorem entry_neg (x : Scalars) : entry (-x) = -entry x := rfl
@[simp] theorem entry_rsmul (c : ℝ) (x : Scalars) : entry (c • x) = c • entry x := rfl
@[simp] theorem entry_csmul (c : ℂ) (x : Scalars) : entry (c • x) = c • entry x := rfl

def gaugeAct (a : GaugeAlg) (x : Scalars) : Scalars :=
  point (onThree a.val (entry x)) ((trace_free x).acted a)

@[simp] theorem entry_act (a : GaugeAlg) (x : Scalars) :
    entry (gaugeAct a x) = onThree a.val (entry x) := rfl

def representation : GaugeAlg →ₗ[ℝ] Scalars →ₗ[ℝ] Scalars :=
  LinearMap.mk₂ ℝ gaugeAct
    (by intros; apply ext; intros; simp [onThree,add_mul,Finset.sum_add_distrib]; abel)
    (by intros; apply ext; intros; simp [onThree,Complex.real_smul,Finset.mul_sum,mul_assoc])
    (by intros; apply ext; intros; simp [onThree,mul_add,Finset.sum_add_distrib]; abel)
    (by intro c a x; apply ext; intros; simp [onThree,Complex.real_smul,Finset.mul_sum,mul_left_comm _ (c:ℂ)])

theorem gaugeAct_rep (a b : GaugeAlg) (x : Scalars) :
    gaugeAct (gaugeBr 2 true a b) x = gaugeAct a (gaugeAct b x) - gaugeAct b (gaugeAct a x) := by
  apply ext
  exact three_rep _ _ _

theorem inner_entries (x y : Scalars) : inner ℂ x y =
    ∑ p, ∑ q, ∑ r, entry y p q r * conj (entry x p q r) := by
  rw [Submodule.coe_inner,PiLp.inner_apply]
  simp only [Fintype.sum_prod_type, RCLike.inner_apply]
  rfl

theorem gaugeAct_skew (a : GaugeAlg) (x y : Scalars) : ⟪gaugeAct a x,y⟫ = -⟪x,gaugeAct a y⟫ := by
  have h : inner ℂ (gaugeAct a x) y = -inner ℂ x (gaugeAct a y) := by
    rw [inner_entries,inner_entries,entry_act,entry_act,three_skew _ (gauge_skew a)]
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ x,h,map_neg]

def jCube (x : Cube) (p q r : Slot) :=
  sign true p * sign true q * sign true r * conj (x (barIdx p) (barIdx q) (barIdx r))

theorem contraction_j (x : Cube) (r : Slot) :
    contraction (jCube x) r = sign true r * conj (contraction x (barIdx r)) := by
  simp only [contraction,jCube,map_sum,map_mul,conj_sign,Finset.mul_sum]
  refine Fintype.sum_equiv (barEquiv 2) _ _ ?_
  intro p
  simp only [barEquiv_apply, ← mul_assoc, sign_mul_sign, one_mul]
  ring

theorem Traceless.j {x : Cube} (h : Traceless x) : Traceless (jCube x) := by
  refine ⟨?_,fun r => by simp [contraction_j,h.2.1],?_⟩
  · intro p q r
    unfold jCube
    rw [h.1 (barIdx p) (barIdx q),map_neg]
    ring
  · have he : swapLast (jCube x) = jCube (swapLast x) := by
      funext p q r
      unfold jCube swapLast
      ring
    simp [he,contraction_j,h.2.2]

def jmap : Scalars →ₗ[ℝ] Scalars where
  toFun x := point (jCube (entry x)) (trace_free x).j
  map_add' := by intros; apply ext; intros; simp [jCube,mul_add]
  map_smul' := by intros; apply ext; intros; simp [jCube,Complex.real_smul]; ring

@[simp] theorem entry_j (x : Scalars) : entry (jmap x) = jCube (entry x) := rfl

theorem j_square (x : Scalars) : jmap (jmap x) = -x := by
  apply ext
  intro p q r
  simp only [entry_j,entry_neg,Pi.neg_apply,jCube,sign_bar,map_mul,conj_sign,
    map_neg,map_one,starRingEnd_self_apply,ite_true]
  rw [barIdx_barIdx,barIdx_barIdx,barIdx_barIdx]
  have hs : sign true p * sign true q * sign true r * (sign true p * sign true q * sign true r) = 1 := by
    rw [mul_mul_mul_comm,sign_mul_sign,mul_one,mul_mul_mul_comm,sign_mul_sign,sign_mul_sign,one_mul]
  linear_combination -(entry x p q r) * hs

theorem j_iso (x y : Scalars) : ⟪jmap x,jmap y⟫ = ⟪x,y⟫ := by
  have h : inner ℂ (jmap x) (jmap y) = conj (inner ℂ x y) := by
    rw [inner_entries,inner_entries,entry_j,entry_j]
    simp only [jCube,map_sum,map_mul,conj_sign,starRingEnd_self_apply]
    refine Fintype.sum_equiv (barEquiv 2) _ _ fun p =>
      Fintype.sum_equiv (barEquiv 2) _ _ fun q =>
      Fintype.sum_equiv (barEquiv 2) _ _ fun r => ?_
    simp only [barEquiv_apply]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (sign true p * sign true q) (sign true r),
      sign_mul_sign,mul_one,mul_mul_mul_comm (sign true p) (sign true q),sign_mul_sign,
      sign_mul_sign,one_mul,one_mul]
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ x,h]
  exact Complex.conj_re _

theorem j_skew (x y : Scalars) : ⟪jmap x,y⟫ = -⟪x,jmap y⟫ := by
  rw [← j_iso x (jmap y), j_square, inner_neg_right, neg_neg]

private theorem j_sum (a : GaugeAlg) (p : Slot) (f : Slot → ℂ) (c : ℂ) :
    ∑ i, a.val p i * (sign true i * c * conj (f (barIdx i))) =
      sign true p * c * conj (∑ i, a.val (barIdx p) i * f i) := by
  simp only [map_sum,map_mul,Finset.mul_sum]
  refine Fintype.sum_equiv (barEquiv 2) _ _ ?_
  intro i
  rw [barEquiv_apply, ← mul_assoc, ← mul_assoc, gauge_real]
  ring

theorem j_act (a : GaugeAlg) (x : Scalars) : gaugeAct a (jmap x) = jmap (gaugeAct a x) := by
  apply ext
  intro p q r
  have h1 := j_sum a p (fun i => entry x i (barIdx q) (barIdx r)) (sign true q * sign true r)
  have h2 := j_sum a q (fun i => entry x (barIdx p) i (barIdx r)) (sign true p * sign true r)
  have h3 := j_sum a r (entry x (barIdx p) (barIdx q)) (sign true p * sign true q)
  simp only [entry_j,entry_act,jCube,onThree,map_add,mul_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (by simpa only [mul_assoc] using h1)
    (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h2))
    (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h3)

def imul : Scalars →ₗ[ℝ] Scalars := Complex.I • (LinearMap.id : Scalars →ₗ[ℝ] Scalars)

theorem imul_apply (x : Scalars) : imul x = Complex.I • x := rfl

theorem imul_skew (x y : Scalars) : ⟪imul x,y⟫ = -⟪x,imul y⟫ := by
  rw [imul_apply,imul_apply,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ x,
    inner_smul_left x y Complex.I,inner_smul_right x y Complex.I,Complex.conj_I,neg_mul,map_neg]

theorem imul_sq (x : Scalars) : imul (imul x) = -x := by
  rw [imul_apply,imul_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem j_imul (x : Scalars) : jmap (imul x) = -imul (jmap x) := by
  apply ext
  intros
  simp [imul_apply,jCube]
  ring

theorem imul_act (a : GaugeAlg) (x : Scalars) : gaugeAct a (imul x) = imul (gaugeAct a x) := by
  apply ext
  intros
  simp [imul_apply,onThree,mul_add,Finset.mul_sum,mul_left_comm _ Complex.I]

def rotations : Fin 3 → Scalars →ₗ[ℝ] Scalars := ![imul,jmap,imul.comp jmap]

theorem rotations_skew (i : Fin 3) (x y : Scalars) : ⟪rotations i x,y⟫ = -⟪x,rotations i y⟫ := by
  fin_cases i
  · exact imul_skew _ _
  · exact j_skew _ _
  · change ⟪imul (jmap x),y⟫ = -⟪x,imul (jmap y)⟫
    rw [imul_skew,j_skew,j_imul,inner_neg_right,neg_neg]

theorem rotations_square (i : Fin 3) (x : Scalars) : rotations i (rotations i x) = -x := by
  fin_cases i <;> simp [rotations,j_imul,imul_sq,j_square]

theorem rotations_anti (i j : Fin 3) (h : i ≠ j) (x : Scalars) :
    rotations i (rotations j x) = -rotations j (rotations i x) := by
  fin_cases i <;> fin_cases j <;> simp_all [rotations,j_imul,imul_sq,j_square]

theorem rotations_comm (a : GaugeAlg) (i : Fin 3) (x : Scalars) :
    gaugeAct a (rotations i x) = rotations i (gaugeAct a x) := by
  fin_cases i <;> simp [rotations,j_act,imul_act]

def model : Action GaugeAlg Scalars where
  br := gaugeBr 2 true
  ρ := representation
  R := rotations
  alt := gaugeBr_alt
  inv := gaugeBr_inv
  rep := gaugeAct_rep
  skew := gaugeAct_skew
  comm := rotations_comm
  skewR := rotations_skew
  square := rotations_square
  anti := rotations_anti
  ij := fun _ => rfl

end Torus.First
