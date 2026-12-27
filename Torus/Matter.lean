module

public import Torus.Primitive
public import Torus.Product

@[expose] public section

/-! The two half-hypers share a symplectic index. We use ordered tensor
components with the induced Euclidean metric, so a coefficient of the
alternating tensor occurs six times in the squared norm. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.VI
set_option maxHeartbeats 1200000

abbrev Components := (P × S) ⊕ (P × P × P)
abbrev Ambient := EuclideanSpace ℂ Components

def pack (q : Two) (f : Three) : Ambient := WithLp.toLp 2
  (Sum.elim (fun i => q i.1 i.2) (fun i => f i.1 i.2.1 i.2.2))

def Fields : Submodule ℂ Ambient where
  carrier := {x | Primitive (fun p q r => x (.inr (p,q,r)))}
  zero_mem' := by simp [Primitive,Alt,contract]
  add_mem' := by
    intro x y hx hy
    refine ⟨Alt.add hx.1 hy.1,fun r => ?_⟩
    unfold contract
    simp only [PiLp.add_apply,mul_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hx.2 r) (hy.2 r)).trans (add_zero _)
  smul_mem' := by
    intro c x hx
    refine ⟨⟨fun p q r => ?_, fun p q r => ?_⟩, fun r => ?_⟩
    · simp only [PiLp.smul_apply,smul_eq_mul]
      simpa using congrArg (c * ·) (hx.1.1 p q r)
    · simp only [PiLp.smul_apply,smul_eq_mul]
      simpa using congrArg (c * ·) (hx.1.2 p q r)
    · have h := congrArg (c * ·) (hx.2 r)
      simp only [contract,mul_zero,Finset.mul_sum] at h
      simp only [contract,PiLp.smul_apply,smul_eq_mul,mul_left_comm (sign true _) c]
      exact h

abbrev Matter := ↥Fields

instance matterReal : InnerProductSpace ℝ Matter := InnerProductSpace.rclikeToReal ℂ Matter

def Q (x : Matter) (p : P) (q : S) : ℂ := x.val (.inl (p,q))
def Phi (x : Matter) (p q r : P) : ℂ := x.val (.inr (p,q,r))
def field (q : Two) (f : Three) (h : Primitive f) : Matter := ⟨pack q f,h⟩

theorem primitive_phi (x : Matter) : Primitive (Phi x) := x.property

@[ext] theorem matter_ext {x y : Matter} (hq : ∀ i j, Q x i j = Q y i j)
    (hf : ∀ i j k, Phi x i j k = Phi y i j k) : x = y := by
  apply Subtype.ext
  apply PiLp.ext
  rintro (⟨i,j⟩|⟨i,j,k⟩)
  · exact hq _ _
  · exact hf _ _ _

@[simp] theorem Q_field (q : Two) (f : Three) (h : Primitive f) : Q (field q f h) = q := rfl
@[simp] theorem Phi_field (q : Two) (f : Three) (h : Primitive f) : Phi (field q f h) = f := rfl
@[simp] theorem Q_zero : Q 0 = 0 := rfl
@[simp] theorem Phi_zero : Phi 0 = 0 := rfl
@[simp] theorem Q_add (x y : Matter) : Q (x+y) = Q x + Q y := rfl
@[simp] theorem Phi_add (x y : Matter) : Phi (x+y) = Phi x + Phi y := rfl
@[simp] theorem Q_sub (x y : Matter) : Q (x-y) = Q x - Q y := rfl
@[simp] theorem Phi_sub (x y : Matter) : Phi (x-y) = Phi x - Phi y := rfl
@[simp] theorem Q_neg (x : Matter) : Q (-x) = -Q x := rfl
@[simp] theorem Phi_neg (x : Matter) : Phi (-x) = -Phi x := rfl
@[simp] theorem Q_smul (c : ℝ) (x : Matter) : Q (c • x) = c • Q x := rfl
@[simp] theorem Phi_smul (c : ℝ) (x : Matter) : Phi (c • x) = c • Phi x := rfl
@[simp] theorem Q_csmul (c : ℂ) (x : Matter) : Q (c • x) = c • Q x := rfl
@[simp] theorem Phi_csmul (c : ℂ) (x : Matter) : Phi (c • x) = c • Phi x := rfl

def act (a : GroupAlg) (x : Matter) : Matter :=
  field (onTwo a.fst.val a.snd.val (Q x)) (onThree a.fst.val (Phi x))
    ((primitive_phi x).acted a.fst)

@[simp] theorem Q_act (a : GroupAlg) (x : Matter) :
    Q (act a x) = onTwo a.fst.val a.snd.val (Q x) := rfl
@[simp] theorem Phi_act (a : GroupAlg) (x : Matter) :
    Phi (act a x) = onThree a.fst.val (Phi x) := rfl

def rho : GroupAlg →ₗ[ℝ] Matter →ₗ[ℝ] Matter :=
  LinearMap.mk₂ ℝ act
    (by intros; apply matter_ext <;> intros <;>
      simp [onTwo,onThree,add_mul,Finset.sum_add_distrib] <;> abel)
    (by intros; apply matter_ext <;> intros <;>
      simp [onTwo,onThree,Complex.real_smul,Finset.mul_sum,mul_assoc])
    (by intros; apply matter_ext <;> intros <;>
      simp [onTwo,onThree,mul_add,Finset.sum_add_distrib] <;> abel)
    (by intro c a x; apply matter_ext <;> intros <;>
      simp [onTwo,onThree,Complex.real_smul,Finset.mul_sum,mul_left_comm _ (c:ℂ)])

theorem act_rep (a b : GroupAlg) (x : Matter) :
    act (bracket a b) x = act a (act b x) - act b (act a x) := by
  apply matter_ext
  · exact two_rep _ _ _ _ _
  · exact three_rep _ _ _

theorem fields_inner (x y : Matter) : inner ℂ x y =
    (∑ p, ∑ q, Q y p q * conj (Q x p q)) +
    ∑ p, ∑ q, ∑ r, Phi y p q r * conj (Phi x p q r) := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, RCLike.inner_apply]
  rfl

theorem act_skew (a : GroupAlg) (x y : Matter) : ⟪act a x,y⟫ = -⟪x,act a y⟫ := by
  have h : inner ℂ (act a x) y = -inner ℂ x (act a y) := by
    simp only [fields_inner, Q_act,Phi_act,two_skew _ _ (gauge_skew a.fst)
      (gauge_skew a.snd), three_skew _ (gauge_skew a.fst),neg_add]
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ x,h,map_neg]

end Torus.VI
