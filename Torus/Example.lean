module

public import Torus.Instability

@[expose] public section

/-! A nonzero F-flat field has a single nonzero entry of Q. Each
contraction pairs opposite indices, so all terms vanish individually. -/
noncomputable section
namespace Torus.VI

def singleQ (p : P) (i : S) : ℂ := if p = (0,false) ∧ i = (0,false) then 1 else 0

def sample : Matter := field singleQ 0 (by simp [Primitive,Alt,contract])

theorem sample_ne_zero : sample ≠ 0 := by
  intro h
  have e := congrArg (fun z => Q z (0,false) (0,false)) h
  simp [sample,singleQ] at e

theorem sample_flat : FTerms sample := by
  constructor
  · intro i j
    unfold soTerm
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = (0,false)
    · subst p
      simp [sample,singleQ,barIdx]
    · simp [sample,singleQ,hp]
  · intro p q
    simp only [spTerm,sample,Q_field,Phi_field,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = (0,false)
    · subst i
      simp [singleQ,barIdx]
    · simp [singleQ,hi]

theorem sample_unstable : FTerms sample ∧ sample ≠ 0 ∧ ¬ DTerms sample ∧
    (0:Matter) ∈ closure (imaginaryOrbit sample) :=
  ⟨sample_flat,sample_ne_zero,
   fun hd => sample_ne_zero ((only_vacuum _).mp ⟨sample_flat,hd⟩),origin_mem_closure sample_flat⟩

end Torus.VI
