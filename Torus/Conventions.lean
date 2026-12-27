module

public import Torus.Vacuum

@[expose] public section

/-! Comparison with the component equations in the manuscript. We can
take the orthogonal metric to be δ rather than pairing opposite charges.
The coefficient three from the ordered tensor norm is absorbed into the
normalization of the primitive field. -/
noncomputable section
open scoped ComplexConjugate
namespace Torus.VI
namespace ComponentsForm
set_option maxHeartbeats 1100000

def alpha : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹
def beta : ℂ := (↑(Real.sqrt 3) : ℂ)⁻¹

theorem alpha_sq : 2 * alpha ^ 2 = 1 := by
  rw [alpha, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem beta_sq : 3 * beta ^ 2 = 1 := by
  rw [beta, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def phaseI (i : S) : ℂ := if i.2 then -Complex.I else Complex.I

def paired (q : Two) (p : P) (i : S) : ℂ :=
  alpha * (q p (i.1,false) + phaseI i * q p (i.1,true))

private theorem pair_identity (a b c d : ℂ) :
    alpha * (a + -Complex.I * b) * (alpha * (c + Complex.I * d)) +
    alpha * (a + Complex.I * b) * (alpha * (c + -Complex.I * d)) = b*d + a*c := by
  linear_combination (a*c + b*d) * alpha_sq - 2 * alpha ^ 2 * b * d * Complex.I_sq

theorem paired_bilinear (q k : Two) (p r : P) :
    ∑ i, paired q p i * paired k r (barIdx i) = ∑ i, q p i * k r i := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,Fintype.sum_bool]
  exact pair_identity _ _ _ _

theorem paired_hermitian (q k : Two) (p r : P) :
    ∑ i, conj (paired q p i) * paired k r i = ∑ i, conj (q p i) * k r i := by
  let q' : Two := fun a b => conj (q a b)
  have h (i : S) : conj (paired q p i) = paired q' p (barIdx i) := by
    rcases i with ⟨j,_|_⟩ <;> simp [paired,q',alpha,phaseI,barIdx]
  simp_rw [h]
  rw [← paired_bilinear q' k p r]
  exact Fintype.sum_equiv (barEquiv 3) _ _ (fun i => by simp)

theorem paired_inj {q : Two} (he : paired q = 0) : q = 0 := by
  funext p i
  let k : Two := fun _ j => if j = i then 1 else 0
  have h := paired_bilinear q k p p
  simpa [he,k] using h.symm

theorem rescale {f : Three} (hp : Primitive f) : Primitive (beta • f) := by
  have h := primitive_phi (beta • field 0 f hp)
  rwa [Phi_csmul,Phi_field] at h

def data (q : Two) (f : Three) (hp : Primitive f) : Matter :=
  field (paired q) (beta • f) (rescale hp)

/-- Component F-terms in an orthonormal real basis for the six. -/
def complexEquations (q : Two) (f : Three) : Prop :=
  (∀ i j, ∑ p, sign true p * q p i * q (barIdx p) j = 0) ∧
  (∀ p r, (∑ i, q p i * q r i) +
    ∑ i, ∑ j, sign true i * sign true j * f p i j * f r (barIdx i) (barIdx j) = 0)

theorem complex_to_paired {q : Two} {f : Three} (hp : Primitive f)
    (hf : complexEquations q f) : FTerms (data q f hp) := by
  constructor
  · intro i j
    let i₀ : S := (i.1,false)
    let i₁ : S := (i.1,true)
    let j₀ : S := (j.1,false)
    let j₁ : S := (j.1,true)
    have e : soTerm (data q f hp) i j =
        alpha^2 * (∑ p, sign true p * q p i₀ * q (barIdx p) j₀) +
        alpha^2 * phaseI i * (∑ p, sign true p * q p i₁ * q (barIdx p) j₀) +
        alpha^2 * phaseI j * (∑ p, sign true p * q p i₀ * q (barIdx p) j₁) +
        alpha^2 * phaseI i * phaseI j * (∑ p, sign true p * q p i₁ * q (barIdx p) j₁) := by
      simp only [soTerm,data,Q_field,paired,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      dsimp [i₀,i₁,j₀,j₁]
      ring
    simp [e,hf.1]
  · intro p r
    rw [spTerm,data,Q_field,Phi_field,paired_bilinear]
    refine Eq.trans ?_ (hf.2 p r)
    congr 1
    simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (sign true i * sign true j * f p i j * f r (barIdx i) (barIdx j)) * beta_sq

/-- Here we evaluate the real moment map in the same coordinates as
the transformed complex moment map. -/
theorem draft_vacuum (q : Two) (f : Three) (hp : Primitive f)
    (hf : complexEquations q f) (hd : DTerms (data q f hp)) : q = 0 ∧ f = 0 := by
  obtain ⟨hq,hf'⟩ := fields_vanish _ _ (rescale hp) (complex_to_paired hp hf) hd
  have hb : beta ≠ 0 := by intro h; simpa [h] using beta_sq
  exact ⟨paired_inj hq, (smul_eq_zero.mp hf').resolve_left hb⟩

end ComponentsForm
end Torus.VI
