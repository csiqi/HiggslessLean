module

public import Torus.Orbit

@[expose] public section

/-! Can an invariant distinguish a solution of the holomorphic equations
from the origin? Complex linearity of the differential lets us pass from
a compact generator to its imaginary multiple. We only need infinitesimal
invariance along the holomorphic zero locus itself. -/
noncomputable section
namespace Torus.Action

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
variable (A : Action G V)

theorem infinitesimal_constant (h : A.Higgsless) (f : V → ℂ)
    (hf : ∀ x, ∃ D : V →L[ℝ] ℂ, HasFDerivAt f D x ∧
      (∀ y, D (A.R 0 y) = Complex.I * D y) ∧
      (A.holZero x → ∀ a, D (A.ρ a x) = 0))
    {x : V} (hx : A.holZero x) : f x = f 0 := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨_,hd,_⟩ := hf y
    exact hd.continuousAt
  refine A.invariant_constant h f hc ?_ hx
  intro a t y hy
  have hd (s : ℝ) : HasDerivAt (fun u => f (A.imag a u y)) 0 s := by
    obtain ⟨D,hd,hi,ha⟩ := hf (A.imag a s y)
    have he := hd.comp_hasDerivAt s (A.imag_deriv a y s)
    rw [hi,ha (A.holZero_imag hy a s),mul_zero] at he
    exact he
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rwa [A.imag_zero] at e

theorem infinitesimal_vanish (h : A.Higgsless) (f : V → ℂ)
    (hf : ∀ x, ∃ D : V →L[ℝ] ℂ, HasFDerivAt f D x ∧
      (∀ y, D (A.R 0 y) = Complex.I * D y) ∧
      (A.holZero x → ∀ a, D (A.ρ a x) = 0))
    (h0 : f 0 = 0) {x : V} (hx : A.holZero x) : f x = 0 :=
  (A.infinitesimal_constant h f hf hx).trans h0

end Torus.Action
