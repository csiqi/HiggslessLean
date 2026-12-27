module

public import Torus.Graph.Basic
public import Torus.Graph.Link
public import Torus.Conjugacy
public import Torus.Cartan

@[expose] public section

/-! We allow an arbitrary finite diagram, including parallel edges.
All links incident on a given vertex see the same matrix. -/
noncomputable section
open Torus.VI Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Graph.Diagram
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
abbrev Algebra := PiLp 2 (fun i => ↥(Gauge (d.rank i) (d.sp i)))
abbrev Field := PiLp 2 (fun l => Link (d.rank (d.left l)) (d.rank (d.right l)))

def br : d.Algebra →ₗ[ℝ] d.Algebra →ₗ[ℝ] d.Algebra :=
  LinearMap.mk₂ ℝ (fun a b => WithLp.toLp 2 fun i => gaugeBr _ _ (a i) (b i))
    (by intros; apply PiLp.ext; intro; simp)
    (by intros; apply PiLp.ext; intro; simp)
    (by intros; apply PiLp.ext; intro; simp)
    (by intros; apply PiLp.ext; intro; simp)

@[simp] theorem br_apply (a b : d.Algebra) (i : N) :
    (d.br a b) i = gaugeBr _ _ (a i) (b i) := rfl

theorem jac (a b c : d.Algebra) :
    d.br a (d.br b c) = d.br (d.br a b) c + d.br b (d.br a c) :=
  PiLp.ext fun i => gaugeBr_jacobi (a i) (b i) (c i)

def act (a : d.Algebra) (x : d.Field) : d.Field :=
  WithLp.toLp 2 fun l => Link.act (a (d.left l)).val (a (d.right l)).val (x l)

@[simp] theorem act_apply (a : d.Algebra) (x : d.Field) (l : L) :
    d.act a x l = Link.act (a (d.left l)).val (a (d.right l)).val (x l) := rfl

def rho : d.Algebra →ₗ[ℝ] d.Field →ₗ[ℝ] d.Field :=
  LinearMap.mk₂ ℝ d.act
    (by intros; apply PiLp.ext; intro l; apply PiLp.ext; intro p
        simp [Link.entry,onTwo,add_mul,Finset.sum_add_distrib]; abel)
    (by intros; apply PiLp.ext; intro l; apply PiLp.ext; intro p
        simp [Link.entry,onTwo,Complex.real_smul,Finset.mul_sum,mul_assoc])
    (by intros; apply PiLp.ext; intro l; apply PiLp.ext; intro p
        simp [Link.entry,onTwo,mul_add,Finset.sum_add_distrib]; abel)
    (by intro c a x; apply PiLp.ext; intro l; apply PiLp.ext; intro p
        simp [Link.entry,onTwo,Complex.real_smul,Finset.mul_sum,mul_left_comm _ (c : ℂ)])

def R (j : Fin 3) : d.Field →ₗ[ℝ] d.Field where
  toFun x := WithLp.toLp 2 fun l => Link.R j (x l)
  map_add' := by intros; apply PiLp.ext; intro; simp
  map_smul' := by intros; apply PiLp.ext; intro; simp

@[simp] theorem r_apply (j : Fin 3) (x : d.Field) (l : L) : d.R j x l = Link.R j (x l) := rfl

def model : Action d.Algebra d.Field where
  br := d.br
  ρ := d.rho
  R := d.R
  alt a b := PiLp.ext fun i => gaugeBr_alt (a i) (b i)
  inv a b c := by simp only [PiLp.inner_apply,br_apply,gaugeBr_inv,Finset.sum_neg_distrib]
  rep a b x := PiLp.ext fun l => Link.rep (a (d.left l)).val (b (d.left l)).val
    (a (d.right l)).val (b (d.right l)).val (x l)
  skew a x y := by
    change ⟪d.act a x,y⟫ = -⟪x,d.act a y⟫
    rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => Link.skew (a (d.left l)) (a (d.right l)) (x l) (y l)
  comm a j x := PiLp.ext fun l => Link.r_comm (a (d.left l)) (a (d.right l)) (d.hl l) (d.hr l) j (x l)
  skewR j x y := by
    rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => Link.r_skew j (x l) (y l)
  square j x := PiLp.ext fun l => Link.r_square j (x l)
  anti i j h x := PiLp.ext fun l => Link.r_anti i j h (x l)
  ij _ := rfl

end Torus.Graph.Diagram
