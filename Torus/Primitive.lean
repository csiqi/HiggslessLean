module

public import Torus.Gauge
public import Torus.Tensors

@[expose] public section

/-! The contraction in the symplectic basis is a sum over opposite
indices. We use it both to define the primitive field and to recover
the eight coordinates removed by the trace condition. -/
noncomputable section
open scoped ComplexConjugate Matrix.Norms.Frobenius
namespace Torus.VI
abbrev P := I 4
abbrev S := I 3
abbrev Three := P → P → P → ℂ
abbrev Two := P → S → ℂ

def Alt (x : Three) : Prop :=
  (∀ p q r, x p q r = -x q p r) ∧ (∀ p q r, x p q r = -x p r q)

def contract (x : Three) (r : P) := ∑ p, sign true p * x p (barIdx p) r

def Primitive (x : Three) : Prop := Alt x ∧ ∀ r, contract x r = 0

theorem Alt.add {x y : Three} (h : Alt x) (k : Alt y) : Alt (x + y) := by
  constructor
  · intro p q r; simp only [Pi.add_apply]; rw [h.1 p q r, k.1 p q r, neg_add]
  · intro p q r; simp only [Pi.add_apply]; rw [h.2 p q r, k.2 p q r, neg_add]

theorem Alt.acted {x : Three} (h : Alt x) (a : Mat 4) : Alt (onThree a x) := by
  constructor
  · intro p q r
    unfold onThree
    simp_rw [h.1 _ q r, h.1 p _ r, h.1 p q _, mul_neg, Finset.sum_neg_distrib]
    ring
  · intro p q r
    unfold onThree
    simp_rw [h.2 _ q r, h.2 p _ r, h.2 p q _, mul_neg, Finset.sum_neg_distrib]
    ring

theorem contract_action (a : Gauge 4 true) (x : Three) (r : P) :
    contract (onThree a.val x) r = ∑ i, a.val r i * contract x i := by
  unfold contract onThree
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have cancel :
      (∑ p, ∑ i, sign true p * (a.val p i * x i (barIdx p) r)) +
        (∑ p, ∑ i, sign true p * (a.val (barIdx p) i * x p i r)) = 0 := by
    rw [← (barEquiv 4).sum_comp (fun p => ∑ i, sign true p * (a.val p i * x i (barIdx p) r))]
    simp only [barEquiv_apply, barIdx_barIdx]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← mul_assoc, ← mul_assoc, ← add_mul, add_comm, gauge_form, zero_mul]
  rw [cancel, zero_add, Finset.sum_comm]
  simp only [mul_left_comm]

theorem Primitive.acted {x : Three} (h : Primitive x) (a : Gauge 4 true) :
    Primitive (onThree a.val x) :=
  ⟨h.1.acted _, fun r => by simp [contract_action,h.2]⟩

def omegaForm (p q : P) : ℂ := if barIdx p = q then sign true p else 0

theorem omega_swap (p q : P) : omegaForm p q = -omegaForm q p := by
  by_cases h : barIdx p = q
  · subst q; simp [omegaForm,sign_bar]
  · have k : barIdx q ≠ p := fun e => h (by rw [← e,barIdx_barIdx])
    simp [omegaForm,h,k]

def tracePart (v : P → ℂ) (p q r : P) : ℂ :=
  omegaForm p q * v r + omegaForm q r * v p + omegaForm r p * v q

theorem trace_alt (v : P → ℂ) : Alt (tracePart v) := by
  constructor
  · intro p q r
    unfold tracePart
    rw [omega_swap p q, omega_swap q r, omega_swap r p]
    ring
  · intro p q r
    unfold tracePart
    rw [omega_swap p q, omega_swap q r, omega_swap r p]
    ring

@[simp] theorem contract_trace (v : P → ℂ) (r : P) :
    contract (tracePart v) r = 6 * v r := by
  have h (p : P) : sign true p * tracePart v p (barIdx p) r =
      v r - (if p = r then v r else 0) - (if barIdx r = p then v r else 0) := by
    have hn (q : P) : barIdx q ≠ q := by
      rcases q with ⟨q, _|_⟩ <;> simp [barIdx]
    by_cases e : p = r
    · subst p
      simp [tracePart,omegaForm,sign_bar,hn]
    by_cases f : barIdx r = p
    · subst p
      simp [tracePart,omegaForm,sign_bar,hn]
    · simp [tracePart,omegaForm,e,f, ← mul_assoc]
  unfold contract
  simp_rw [h]
  simp [Finset.sum_sub_distrib, Fintype.card_prod]
  ring

end Torus.VI
