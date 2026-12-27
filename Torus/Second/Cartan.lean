module

public import Torus.Second.Model
public import Torus.Second.Counts

@[expose] public section

/-! The diagonal traceless matrices give a common frame in which to
evaluate every test. The two adjacent differences in the first factor
together with one doublet charge separate points. -/
noncomputable section
open Matrix Module LinearMap
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.Second

set_option maxHeartbeats 900000
variable {n : ℕ}

def diagM (w : Fin n → ℝ) : M n := diagonal fun i => Complex.I * ↑(w i)

def isDiag (m : M n) : Prop := ∀ i j, i ≠ j → m i j = 0

def H : Submodule ℝ Gauge where
  carrier := {a | isDiag a.fst.val ∧ isDiag a.snd.val}
  zero_mem' := by simp [isDiag]
  add_mem' := by
    rintro a b ⟨ha,ka⟩ ⟨hb,kb⟩
    constructor <;> intro i j h
    · simp [ha i j h,hb i j h]
    · simp [ka i j h,kb i j h]
  smul_mem' := by
    rintro r a ⟨ha,ka⟩
    constructor <;> intro i j h
    · simp [ha i j h]
    · simp [ka i j h]

theorem diag_eq (a : su n) (ha : isDiag a.val) :
    a.val = diagM (fun i => (a.val i i).im) := by
  apply Matrix.ext
  intro i j
  by_cases e : i=j
  · subst j
    have h : conj (a.val i i) = -a.val i i :=
      congrArg (fun b : M n => b i i) a.property.1
    have t := congrArg Complex.re h
    simp only [Complex.conj_re,Complex.neg_re] at t
    simp [diagM,Complex.ext_iff]
    linarith
  · simp [diagM,ha i j e, diagonal_apply_ne _ e]

theorem diag_entry (w : Fin n → ℝ) (m : M n) (i j : Fin n) :
    ad (diagM w) m i j = Complex.I * ↑(w i - w j) * m i j := by
  rw [ad,diagM,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  push_cast
  ring

theorem diag_comm (a b : su n) (ha : isDiag a.val) (hb : isDiag b.val) :
    commutator n a b = 0 := by
  apply Subtype.ext
  rw [comm_val,diag_eq a ha,diag_eq b hb]
  simp [ad,diagM,diagonal_mul_diagonal,mul_comm]

theorem abelian : model.Abelian H := by
  intro a ha b hb
  change bracket b a = 0
  exact gauge_ext (diag_comm _ _ hb.1 ha.1) (diag_comm _ _ hb.2 ha.2)

theorem diag_su (w : Fin n → ℝ) (h : ∑ i, w i = 0) : diagM w ∈ su n := by
  constructor
  · simp [diagM]
  · simp [diagM,← Finset.mul_sum,← Complex.ofReal_sum,h]

def r3 : Fin 3 → ℝ := ![-1,0,1]
def r2 : Fin 2 → ℝ := ![1,-1]

def regular : Gauge := WithLp.toLp 2
  (⟨_,diag_su r3 (by simp [Fin.sum_univ_three,r3])⟩,
   ⟨_,diag_su r2 (by simp [Fin.sum_univ_two,r2])⟩)

theorem regular_mem : regular ∈ H :=
  ⟨fun _ _ h => diagonal_apply_ne _ h, fun _ _ h => diagonal_apply_ne _ h⟩

theorem isDiag_of_comm {r : Fin n → ℝ} (hr : Function.Injective r) (m : M n)
    (h : ad (diagM r) m = 0) : isDiag m := by
  intro i j hij
  have e := diag_entry r m i j
  rw [h] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hr.ne hij))))

theorem central_regular (a : Gauge) (h : model.br regular a = 0) : a ∈ H := by
  have h₃ : Function.Injective r3 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r3]
  have h₂ : Function.Injective r2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r2]
  exact ⟨isDiag_of_comm h₃ _ (congrArg (fun m : Gauge => m.fst.val) h),
    isDiag_of_comm h₂ _ (congrArg (fun m : Gauge => m.snd.val) h)⟩

theorem test_of_cartan (h : ∀ U : Submodule ℝ Gauge, U ≤ H → model.excess U ≤ 0) :
    model.Test := by
  intro T ht
  obtain ⟨U,hu,he⟩ := model.move_into bracket_jac H regular regular_mem abelian central_regular T ht
  have b := he.trans_le (h U hu)
  unfold Action.excess at b
  omega

attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

variable {U : Submodule ℝ Gauge}

def imCoord (i : Fin n) : su n →ₗ[ℝ] ℝ :=
  Complex.imCLM.toLinearMap.comp ((Matrix.entryLinearMap ℝ ℂ i i).comp (su n).subtype)

def x (U : Submodule ℝ Gauge) (i : Fin 3) : U :=
  (InnerProductSpace.toDual ℝ U).symm (toContinuousLinearMap
    ((imCoord i).comp ((WithLp.fstₗ 2 ℝ _ _).comp U.subtype)))

def y (U : Submodule ℝ Gauge) (i : Fin 2) : U :=
  (InnerProductSpace.toDual ℝ U).symm (toContinuousLinearMap
    ((imCoord i).comp ((WithLp.sndₗ 2 ℝ _ _).comp U.subtype)))

theorem x_apply (u : U) (i : Fin 3) : ⟪x U i,u⟫ = (u.val.fst.val i i).im :=
  InnerProductSpace.toDual_symm_apply

theorem y_apply (u : U) (i : Fin 2) : ⟪y U i,u⟫ = (u.val.snd.val i i).im :=
  InnerProductSpace.toDual_symm_apply

theorem x_diag (hu : U ≤ H) (u : U) :
    u.val.fst.val = diagM (fun i => ⟪x U i,u⟫) := by
  simp only [x_apply]
  exact diag_eq _ (hu u.property).1

theorem y_diag (hu : U ≤ H) (u : U) :
    u.val.snd.val = diagM (fun i => ⟪y U i,u⟫) := by
  simp only [y_apply]
  exact diag_eq _ (hu u.property).2

theorem y_neg (U : Submodule ℝ Gauge) : y U 1 = -y U 0 := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_neg_left,y_apply,y_apply]
  have h := congrArg Complex.im u.val.snd.property.2
  simp only [Matrix.trace,Fin.sum_univ_two,diag_apply,Complex.add_im,Complex.zero_im] at h
  linarith

theorem separates (hu : U ≤ H) : separate (x U 0) (x U 1) (x U 2) (y U 0) := by
  intro t h₁ h₂ h₃
  have h : ⟪x U 0,t⟫ + ⟪x U 1,t⟫ + ⟪x U 2,t⟫ = 0 := by
    simpa only [Matrix.trace,Fin.sum_univ_three,diag_apply,Complex.add_im,Complex.zero_im,
      x_apply] using congrArg Complex.im t.val.fst.property.2
  have hx : (fun i => ⟪x U i,t⟫) = 0 := by
    funext i
    change ⟪x U i,t⟫ = 0
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 from by omega) with rfl | rfl | rfl <;> linarith
  have hy : (fun i => ⟪y U i,t⟫) = 0 := by
    funext i
    fin_cases i <;> simp [h₃,y_neg]
  apply Subtype.ext
  change t.val = 0
  apply gauge_ext <;> apply Subtype.ext
  · rw [x_diag hu,hx]; simp [diagM]
  · rw [y_diag hu,hy]; simp [diagM]

end Torus.Second
