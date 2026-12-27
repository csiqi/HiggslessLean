module

public import Torus.Tensors
public import Torus.Gauge
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! Every edge carries a half-hypermultiplet. The quaternionic structure
comes from the symplectic endpoint and the real structure from the other. -/
noncomputable section
open Torus.VI
open scoped ComplexConjugate Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Graph

abbrev Link (n m : ℕ) := EuclideanSpace ℂ (I n × I m)
namespace Link
variable {n m : ℕ}
set_option maxHeartbeats 900000

def act (a : Mat n) (b : Mat m) (x : Link n m) : Link n m :=
  WithLp.toLp 2 fun p => onTwo a b (fun i j => x (i,j)) p.1 p.2

theorem entry (a : Mat n) (b : Mat m) (x : Link n m) (p : I n × I m) :
    act a b x p = onTwo a b (fun i j => x (i,j)) p.1 p.2 := rfl

theorem rep (a c : Mat n) (b d : Mat m) (x : Link n m) :
    act (a*c-c*a) (b*d-d*b) x = act a b (act c d x) - act c d (act a b x) :=
  PiLp.ext fun _ => two_rep a c b d (fun i j => x (i,j)) _ _

private theorem dot (x y : Link n m) :
    ⟪x,y⟫ = (∑ p, ∑ q, y (p,q) * conj (x (p,q))).re := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Complex.inner, Complex.re_sum]

theorem skew {s t : Bool} (a : Gauge n s) (b : Gauge m t) (x y : Link n m) :
    ⟪act a.val b.val x,y⟫ = -⟪x,act a.val b.val y⟫ := by
  rw [dot,dot,← Complex.neg_re]
  exact congrArg Complex.re (two_skew _ _ (gauge_skew a) (gauge_skew b)
    (fun i j => x (i,j)) (fun i j => y (i,j)))

def J : Link n m →ₗ[ℝ] Link n m where
  toFun x := WithLp.toLp 2 fun p => sign true p.1 * conj (x (barIdx p.1,barIdx p.2))
  map_add' := by intros; apply PiLp.ext; intro p; simp [mul_add]
  map_smul' := by intros; apply PiLp.ext; intro p; simp [Complex.real_smul]; ring

theorem jval (x : Link n m) (p : I n × I m) :
    J x p = sign true p.1 * conj (x (barIdx p.1,barIdx p.2)) := rfl

theorem j_sq (x : Link n m) : J (J x) = -x := by
  apply PiLp.ext
  intro p
  simp [jval,sign_bar,← mul_assoc]

theorem j_iso (x y : Link n m) : ⟪J x,J y⟫ = ⟪x,y⟫ := by
  rw [dot,dot,← Complex.conj_re (∑ p, ∑ q, y (p,q) * conj (x (p,q)))]
  simp only [map_sum]
  apply congrArg Complex.re
  refine Fintype.sum_equiv (barEquiv n) _ _ fun i => ?_
  refine Fintype.sum_equiv (barEquiv m) _ _ fun j => ?_
  simp only [jval,barEquiv_apply,map_mul,conj_sign,starRingEnd_self_apply]
  rw [mul_mul_mul_comm,sign_mul_sign,one_mul]

theorem j_skew (x y : Link n m) : ⟪J x,y⟫ = -⟪x,J y⟫ := by
  rw [← j_iso x (J y),j_sq,inner_neg_right,neg_neg]

theorem j_act (a : Gauge n true) (b : Gauge m false) (x : Link n m) :
    act a.val b.val (J x) = J (act a.val b.val x) := by
  apply PiLp.ext
  rintro ⟨p,q⟩
  simp only [jval,entry,onTwo,map_add,map_sum,map_mul,mul_add,Finset.mul_sum]
  congr 1
  · refine Fintype.sum_equiv (barEquiv n) _ _ fun i => ?_
    rw [barEquiv_apply,← mul_assoc,gauge_real,mul_assoc]
  · refine Fintype.sum_equiv (barEquiv m) _ _ fun i => ?_
    have hb := gauge_real b q i
    simp only [show ∀ j : I m, sign false j = 1 from fun _ => rfl,mul_one,one_mul] at hb
    rw [barEquiv_apply,hb,mul_left_comm]

def rot : Link n m →ₗ[ℝ] Link n m := Complex.I • (LinearMap.id : Link n m →ₗ[ℝ] Link n m)
theorem rot_val (x : Link n m) : rot x = Complex.I • x := rfl
theorem rot_skew (x y : Link n m) : ⟪rot x,y⟫ = -⟪x,rot y⟫ := by
  simp only [dot,rot_val,PiLp.smul_apply,smul_eq_mul,map_mul,Complex.conj_I,neg_mul,mul_neg,
    Finset.sum_neg_distrib,Complex.neg_re,mul_assoc,mul_left_comm]
theorem rot_rot (x : Link n m) : rot (rot x) = -x := by
  rw [rot_val,rot_val,smul_smul,Complex.I_mul_I,neg_one_smul]
theorem j_rot (x : Link n m) : J (rot x) = -rot (J x) := by
  apply PiLp.ext; intro p; simp [jval,rot_val]; ring
theorem rot_act (a : Mat n) (b : Mat m) (x : Link n m) :
    act a b (rot x) = rot (act a b x) := by
  apply PiLp.ext
  intro p
  simp [entry,rot_val,onTwo,mul_add,Finset.mul_sum,mul_left_comm _ Complex.I]

def R : Fin 3 → Link n m →ₗ[ℝ] Link n m := ![rot,J,rot.comp J]
theorem r_skew (i : Fin 3) (x y : Link n m) : ⟪R i x,y⟫ = -⟪x,R i y⟫ := by
  fin_cases i
  · exact rot_skew _ _
  · exact j_skew _ _
  · change ⟪rot (J x),y⟫ = -⟪x,rot (J y)⟫
    rw [rot_skew,j_skew,j_rot,inner_neg_right,neg_neg]
theorem r_square (i : Fin 3) (x : Link n m) : R i (R i x) = -x := by
  fin_cases i <;> simp [R,j_rot,rot_rot,j_sq]
theorem r_anti (i j : Fin 3) (h : i ≠ j) (x : Link n m) : R i (R j x) = -R j (R i x) := by
  fin_cases i <;> fin_cases j <;> simp_all [R,j_rot,rot_rot,j_sq]
theorem r_comm {s t : Bool} (a : Gauge n s) (b : Gauge m t) (hs : s = true) (ht : t = false)
    (i : Fin 3) (x : Link n m) : act a.val b.val (R i x) = R i (act a.val b.val x) := by
  subst s; subst t
  fin_cases i <;> simp [R,j_act,rot_act]

end Link
end Torus.Graph
