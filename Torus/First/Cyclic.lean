module

public import Torus.First.Tensor

@[expose] public section

/-! Paper I replaces the second symplectic trace by the cyclic identity.
The equivalence uses the fact that in dimension four the symplectic
contraction of a three-form determines the three-form. -/
noncomputable section
namespace Torus.First
open VI

def cyclic (x : Cube) (p q r : Slot) := x p q r + x q r p + x r p q

theorem cyclic_rotate (x : Cube) (p q r : Slot) : cyclic x p q r = cyclic x q r p := by
  unfold cyclic
  ring

theorem cyclic_alt {x : Cube} (h : Alternates x) : Alternates (cyclic x) := by
  intro p q r
  unfold cyclic
  rw [h p q r, h q r p, h r p q]
  ring

theorem contraction_cyclic {x : Cube} (h : Alternates x) (r : Slot) :
    contraction (cyclic x) r = contraction x r - 2 * contraction (swapLast x) r := by
  unfold contraction cyclic swapLast
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← (barEquiv 2).sum_comp (fun p => sign true p * x (barIdx p) r p)]
  simp only [barEquiv_apply,barIdx_barIdx,sign_bar,ite_true,h r _ _,mul_neg,
    neg_mul,one_mul,Finset.sum_neg_distrib]
  ring

theorem cyclic_zero {x : Cube} (h : Alternates x) (ht : ∀ r, contraction (cyclic x) r = 0) :
    ∀ p q r, cyclic x p q r = 0 := by
  have hd (p r : Slot) : cyclic x p p r = 0 := neg_eq_self.mp ((cyclic_alt h) p p r).symm
  have he (p r : Slot) : cyclic x p r r = 0 := (cyclic_rotate x p r r).trans (hd r p)
  have hf (p r : Slot) : cyclic x p r p = 0 := (cyclic_rotate x p r p).trans (he r p)
  have hsum (r : Slot) :
      cyclic x (0,false) (0,true) r + cyclic x (1,false) (1,true) r = 0 := by
    have H := ht r
    simp only [contraction,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,
      sign,barIdx,Bool.not_false,Bool.not_true,Bool.true_and,
      Bool.false_eq_true,ite_false,ite_true] at H
    rw [(cyclic_alt h) (0,true) (0,false), (cyclic_alt h) (1,true) (1,false)] at H
    linear_combination H/2
  have opp (p r : Slot) : cyclic x p (barIdx p) r = 0 := by
    have e := hsum r
    rcases p with ⟨p,b⟩
    rcases r with ⟨r,c⟩
    fin_cases p <;> cases b <;> fin_cases r <;> cases c <;>
      simp [barIdx,he,hf,(cyclic_alt h) (0,true) (0,false),
        (cyclic_alt h) (1,true) (1,false)] at e ⊢ <;> assumption
  have classify : ∀ p q r : Slot, p=q ∨ q=r ∨ r=p ∨ q=barIdx p ∨ r=barIdx q ∨ p=barIdx r :=
    by decide
  intro p q r
  rcases classify p q r with e|e|e|e|e|e
  · rw [e,hd]
  · rw [e,he]
  · rw [e,hf]
  · rw [e,opp]
  · rw [cyclic_rotate,e,opp]
  · rw [cyclic_rotate x,cyclic_rotate x q r p,e,opp]

theorem traceless_iff (x : Cube) :
    Traceless x ↔ Alternates x ∧ (∀ r, contraction x r = 0) ∧ ∀ p q r, cyclic x p q r = 0 := by
  refine ⟨fun h => ⟨h.1,h.2.1,cyclic_zero h.1 ?_⟩,fun h => ⟨h.1,h.2.1,?_⟩⟩
  · intro r
    rw [contraction_cyclic h.1,h.2.1,h.2.2,mul_zero,sub_zero]
  · intro r
    have e := contraction_cyclic h.1 r
    rw [h.2.1] at e
    have hz : contraction (cyclic x) r = 0 := by simp [contraction,h.2.2]
    rw [hz] at e
    linear_combination e/2

end Torus.First
