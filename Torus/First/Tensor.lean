module

public import Torus.Gauge
public import Torus.Tensors

@[expose] public section

/-! The 16 of USp(4) sits in Λ²4 ⊗ 4. We impose the trace
condition on the first pair, obtaining 5 ⊗ 4, and remove the
remaining copy of 4 by contracting the first and last indices. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.First
open VI
abbrev Slot := I 2
abbrev Cube := Slot → Slot → Slot → ℂ
abbrev GaugeAlg := ↥(Gauge 2 true)

def swapLast (x : Cube) (p q r : Slot) := x p r q

def contraction (x : Cube) (r : Slot) := ∑ p, sign true p * x p (barIdx p) r

def Alternates (x : Cube) : Prop := ∀ p q r, x p q r = -x q p r

def Traceless (x : Cube) : Prop :=
  Alternates x ∧ (∀ r, contraction x r = 0) ∧ (∀ r, contraction (swapLast x) r = 0)

theorem contraction_action (a : GaugeAlg) (x : Cube) (r : Slot) :
    contraction (onThree a.val x) r = ∑ i, a.val r i * contraction x i := by
  unfold contraction onThree
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have cancel :
      (∑ p, ∑ i, sign true p * (a.val p i * x i (barIdx p) r)) +
        (∑ p, ∑ i, sign true p * (a.val (barIdx p) i * x p i r)) = 0 := by
    rw [← (barEquiv 2).sum_comp (fun p => ∑ i, sign true p * (a.val p i * x i (barIdx p) r))]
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

theorem Traceless.acted {x : Cube} (h : Traceless x) (a : GaugeAlg) :
    Traceless (onThree a.val x) := by
  refine ⟨?_,fun r => by simp [contraction_action,h.2.1],?_⟩
  · intro p q r
    unfold onThree
    simp_rw [h.1 _ q r, h.1 p _ r, h.1 p q _, mul_neg, Finset.sum_neg_distrib]
    ring
  · have he : swapLast (onThree a.val x) = onThree a.val (swapLast x) := by
      funext p q r
      unfold onThree swapLast
      ring
    simp [he,contraction_action,h.2.2]

def form (p q : Slot) : ℂ := if barIdx p = q then sign true p else 0

theorem form_swap (p q : Slot) : form p q = -form q p := by
  by_cases h : barIdx p = q
  · subst q; simp [form,sign_bar]
  · have k : barIdx q ≠ p := fun e => h (by rw [← e,barIdx_barIdx])
    simp [form,h,k]

/-- Two copies of the defining representation restore both traces. -/
def traces (u v : Slot → ℂ) (p q r : Slot) :=
  form p q * u r + form p r * v q - form q r * v p

theorem traces_alt (u v : Slot → ℂ) : Alternates (traces u v) := by
  intro p q r
  unfold traces
  rw [form_swap p q]
  ring

theorem contraction_traces (u v : Slot → ℂ) (r : Slot) :
    contraction (traces u v) r = 4 * u r + 2 * v r := by
  have h (p : Slot) : sign true p * traces u v p (barIdx p) r =
      u r + (if barIdx p = r then v r else 0) + (if p = r then v r else 0) := by
    have hn (q : Slot) : barIdx q ≠ q := by
      rcases q with ⟨q, _|_⟩ <;> simp [barIdx]
    by_cases e : p = r
    · subst r
      simp [traces,form,sign_bar,hn,mul_add,← mul_assoc]
    by_cases f : barIdx p = r
    · subst r
      simp [traces,form,Ne.symm (hn p),mul_add,← mul_assoc]
    · simp [traces,form,e,f, ← mul_assoc]
  unfold contraction
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← (barEquiv 2).sum_comp (fun p => if barIdx p = r then v r else 0)]
  simp [Fintype.card_prod]
  ring

theorem contraction_swap_traces (u v : Slot → ℂ) (r : Slot) :
    contraction (swapLast (traces u v)) r = u r + 3 * v r := by
  have h (p : Slot) : sign true p * traces u v p r (barIdx p) =
      (if barIdx p = r then u r else 0) + v r - (if p = r then v r else 0) := by
    have hn (q : Slot) : barIdx q ≠ q := by
      rcases q with ⟨q, _|_⟩ <;> simp [barIdx]
    by_cases e : p = r
    · subst r
      simp [traces,form,hn]
    by_cases f : barIdx p = r
    · subst r
      simp [traces,form,Ne.symm (hn p),mul_add,← mul_assoc]
    · have he : barIdx r ≠ barIdx p := (barEquiv 2).injective.ne (Ne.symm e)
      simp [traces,form,e,f,he,← mul_assoc]
  unfold contraction swapLast
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← (barEquiv 2).sum_comp (fun p => if barIdx p = r then u r else 0)]
  simp [Fintype.card_prod]
  ring

end Torus.First
