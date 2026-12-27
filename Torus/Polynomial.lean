module

public import Torus.Infinitesimal
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-! We may use dependent coordinates, for instance all the components of a
primitive tensor. The coefficient of ε in a polynomial evaluated at x + εy
is the Fréchet derivative applied to y. -/
noncomputable section
open TrivSqZeroExt MvPolynomial
namespace Torus.Action

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {σ B : Type} [CommRing B] (A : Action G V)

structure Coordinates (A : Action G V) (σ : Type) where
  coord : σ → V →L[ℝ] ℂ
  complex : ∀ i x, coord i (A.R 0 x) = Complex.I * coord i x

namespace Coordinates
variable {A} (c : A.Coordinates σ) (ι : B →+* ℂ)

def point (x : V) (i : σ) : ℂ := c.coord i x
def tangent (x y : V) (i : σ) : DualNumber ℂ := (c.coord i x, c.coord i y)
def value (p : MvPolynomial σ B) (x : V) :=
  eval₂Hom ι (c.point x) p
def jet (p : MvPolynomial σ B) (x y : V) :=
  eval₂Hom ((inlHom ℂ ℂ).comp ι) (c.tangent x y) p

set_option maxHeartbeats 1000000

theorem derivative (p : MvPolynomial σ B) (x : V) :
    ∃ D : V →L[ℝ] ℂ, HasFDerivAt (c.value ι p) D x ∧
      (∀ y, D (A.R 0 y) = Complex.I * D y) ∧
      (∀ y, (c.jet ι p x y).fst = c.value ι p x ∧ (c.jet ι p x y).snd = D y) := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    refine ⟨0, ?_, by simp, fun y => ?_⟩
    · have e : c.value ι (C b) = fun _ => ι b := by ext1; simp [value]
      rw [e]
      exact hasFDerivAt_const _ _
    · simp only [jet,value,eval₂Hom_C]
      exact ⟨rfl,rfl⟩
  | add p q hp hq =>
    obtain ⟨D,hD,hI,h⟩ := hp
    obtain ⟨E,hE,hJ,g⟩ := hq
    refine ⟨D + E, ?_, fun y => ?_, fun y => ?_⟩
    · have e : c.value ι (p+q) = c.value ι p + c.value ι q := by ext1; simp [value]
      rw [e]
      exact hD.add hE
    · simp [hI,hJ,mul_add]
    · have e : c.jet ι (p+q) x y = c.jet ι p x y + c.jet ι q x y := map_add _ p q
      have f : c.value ι (p+q) x = c.value ι p x + c.value ι q x := map_add _ p q
      simp [e,f,(h y).1,(h y).2,(g y).1,(g y).2]
  | mul_X p i hp =>
    obtain ⟨D,hD,hI,h⟩ := hp
    refine ⟨c.value ι p x • c.coord i + c.coord i x • D, ?_, ?_, ?_⟩
    · have e : c.value ι (p * X i) = c.value ι p * c.coord i := by
        ext1
        simp [value,point]
      rw [e]
      exact hD.mul (c.coord i).hasFDerivAt
    · intro y
      simp [hI,c.complex]
      ring
    · intro y
      have e : c.jet ι (p * X i) x y = c.jet ι p x y * c.tangent x y i := by
        simp [jet]
      have f : c.value ι (p * X i) x = c.value ι p x * c.coord i x := by
        simp [value,point]
      rw [e,f,fst_mul,DualNumber.snd_mul,(h y).1,(h y).2]
      simp [tangent,mul_comm]

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]

theorem polynomial_constant (h : A.Higgsless) (p : MvPolynomial σ B)
    (hi : ∀ x, A.holZero x → ∀ a, (c.jet ι p x (A.ρ a x)).snd = 0)
    {x : V} (hx : A.holZero x) : c.value ι p x = c.value ι p 0 := by
  apply A.infinitesimal_constant h _ _ hx
  intro z
  obtain ⟨D,hD,hI,he⟩ := c.derivative ι p z
  exact ⟨D,hD,hI,fun hz a => (he _).2.symm.trans (hi z hz a)⟩

end Coordinates
end Torus.Action
