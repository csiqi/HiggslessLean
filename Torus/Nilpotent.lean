module

public import Torus.Polynomial
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! What survives in the ring before reduction? An invariant polynomial
vanishing at the origin vanishes at every complex point. The Nullstellensatz
then puts a power of the polynomial in the ideal of equations. -/
noncomputable section
open MvPolynomial
namespace Torus.Action.Coordinates

variable {G V σ : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V] [Finite σ]
  {A : Action G V} (c : A.Coordinates σ)

theorem invariant_mem_radical (h : A.Higgsless) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ z : σ → ℂ, (∀ p ∈ I, eval z p = 0) → ∃ x, A.holZero x ∧ c.point x = z)
    (p : MvPolynomial σ ℂ) (h0 : c.value (RingHom.id ℂ) p 0 = 0)
    (hi : ∀ x, A.holZero x → ∀ a, (c.jet (RingHom.id ℂ) p x (A.ρ a x)).snd = 0) :
    p ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hI z (fun q hq => by
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hz q hq)
  rw [aeval_eq_eval]
  exact (c.polynomial_constant (RingHom.id ℂ) h p hi hx).trans h0

theorem invariant_nilpotent (h : A.Higgsless) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ z : σ → ℂ, (∀ p ∈ I, eval z p = 0) → ∃ x, A.holZero x ∧ c.point x = z)
    (p : MvPolynomial σ ℂ) (h0 : c.value (RingHom.id ℂ) p 0 = 0)
    (hi : ∀ x, A.holZero x → ∀ a, (c.jet (RingHom.id ℂ) p x (A.ρ a x)).snd = 0) :
    IsNilpotent (Ideal.Quotient.mk I p) := by
  obtain ⟨n,hn⟩ := c.invariant_mem_radical h I hI p h0 hi
  exact ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

end Torus.Action.Coordinates
