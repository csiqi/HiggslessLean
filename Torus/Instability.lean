module

public import Torus.Orbit
public import Torus.Vacuum

@[expose] public section

/-! The complex equations alone allow nonzero solutions. We show that
their imaginary gauge transformations get arbitrarily close to zero. -/
noncomputable section
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.VI

set_option maxHeartbeats 1000000

theorem fterms_iff_holZero (x : Matter) : FTerms x ↔ model.holZero x := by
  rw [fterms_iff]
  have hi (y z : Matter) : ⟪rot y,z⟫ = (inner ℂ y z).im := by
    rw [real_inner_eq_re_inner ℂ,rot_apply,inner_smul_left y z Complex.I,Complex.conj_I,neg_mul]
    change (-(Complex.I * inner ℂ y z)).re = _
    simp
  change _ ↔ (∀ a, (inner ℂ (J x) (act a x)).re = 0) ∧
    ∀ a, ⟪rot (J x),act a x⟫ = 0
  simp only [hi]
  constructor
  · intro h
    simp [h]
  · intro h a
    exact Complex.ext (h.1 a) (h.2 a)

/-- exp(t i ρ(a)) for a compact generator a and real t. -/
abbrev imaginaryStep (a : GroupAlg) (t : ℝ) := model.imag a t

/-- Points reached by finite products of the imaginary steps. -/
abbrev imaginaryOrbit (x : Matter) := model.imagOrbit x

theorem FTerms.imaginaryStep_mem {x : Matter} (hf : FTerms x) (a : GroupAlg) (t : ℝ) :
    FTerms (imaginaryStep a t x) :=
  (fterms_iff_holZero _).mpr (model.holZero_imag ((fterms_iff_holZero x).mp hf) a t)

theorem origin_mem_closure {x : Matter} (hf : FTerms x) :
    (0:Matter) ∈ closure (imaginaryOrbit x) :=
  model.origin_closure higgsless ((fterms_iff_holZero x).mp hf)

theorem invariant_eq_origin (f : Matter → ℂ) (hc : Continuous f)
    (hi : ∀ a t y, FTerms y → f (imaginaryStep a t y) = f y)
    {x : Matter} (hf : FTerms x) : f x = f 0 :=
  model.invariant_constant higgsless f hc
    (fun a t y h => hi a t y ((fterms_iff_holZero _).mpr h)) ((fterms_iff_holZero _).mp hf)

end Torus.VI
