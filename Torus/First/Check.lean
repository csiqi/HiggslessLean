module

public import Torus.First.Moment

@[expose] public section

/-! A check of the equation printed after the cyclic identity in
Paper I. The contraction with the first index free can vanish even
when the holomorphic moment map is nonzero. -/
noncomputable section
namespace Torus.First
open VI
set_option maxHeartbeats 1800000

namespace Check

abbrev e₁ : Slot := (0,false)
abbrev f₁ : Slot := (0,true)
abbrev e₂ : Slot := (1,false)
abbrev f₂ : Slot := (1,true)

def seed (p q r : Slot) : ℂ :=
  if (p,q,r) = (e₁,f₁,e₁) then -1 else
  if (p,q,r) = (e₁,e₂,f₂) then -1 else
  if (p,q,r) = (e₂,f₂,e₁) then 1 else 0

def probe (p q r : Slot) := seed p q r - seed q p r

private theorem cases4 (p : Slot) : p=e₁ ∨ p=f₁ ∨ p=e₂ ∨ p=f₂ := by
  revert p
  decide

theorem probe_traceless : Traceless probe := by
  refine ⟨?_,?_,?_⟩
  · intro p q r
    exact (neg_sub _ _).symm
  all_goals
    intro r
    rcases cases4 r with rfl|rfl|rfl|rfl <;>
      norm_num [contraction,swapLast,probe,seed,Fintype.sum_prod_type,Fin.sum_univ_two,
        Fintype.sum_bool,sign,barIdx,e₁,e₂,f₁,f₂]

theorem probe_cyclic : ∀ p q r, cyclic probe p q r = 0 :=
  ((traceless_iff _).mp probe_traceless).2.2

theorem probe_first (p q : Slot) : firstPair probe p q = 0 := by
  rcases cases4 p with rfl|rfl|rfl|rfl <;>
    rcases cases4 q with rfl|rfl|rfl|rfl <;>
      norm_num [firstPair,probe,seed,Fintype.sum_prod_type,Fin.sum_univ_two,
        Fintype.sum_bool,sign,barIdx,e₁,e₂,f₁,f₂]

theorem probe_moment : moment probe e₁ e₁ = 4 := by
  rw [moment, probe_first]
  norm_num [lastPair,probe,seed,Fintype.sum_prod_type,Fin.sum_univ_two,
    Fintype.sum_bool,sign,barIdx,e₁,e₂,f₁,f₂]

def otherSeed (p q r : Slot) : ℂ :=
  if (p,q,r) = (e₁,f₁,e₂) then 1 else
  if (p,q,r) = (e₁,e₂,e₁) then 1 else
  if (p,q,r) = (e₁,e₂,f₁) then 1 else
  if (p,q,r) = (f₁,e₂,f₁) then -1 else
  if (p,q,r) = (e₂,f₂,e₂) then -1 else 0

def other (p q r : Slot) := otherSeed p q r - otherSeed q p r

theorem other_traceless : Traceless other := by
  refine ⟨?_,?_,?_⟩
  · intro p q r
    exact (neg_sub _ _).symm
  all_goals
    intro r
    rcases cases4 r with rfl|rfl|rfl|rfl <;>
      norm_num [contraction,swapLast,other,otherSeed,Fintype.sum_prod_type,Fin.sum_univ_two,
        Fintype.sum_bool,sign,barIdx,e₁,e₂,f₁,f₂]

theorem other_first : firstPair other e₂ e₂ = -2 := by
  norm_num [firstPair,other,otherSeed,Fintype.sum_prod_type,Fin.sum_univ_two,
    Fintype.sum_bool,sign,barIdx,e₁,e₂,f₁,f₂]

set_option maxHeartbeats 4500000 in
theorem other_moment (p q : Slot) : moment other p q = 0 := by
  rcases cases4 p with rfl|rfl|rfl|rfl <;>
    rcases cases4 q with rfl|rfl|rfl|rfl <;>
      norm_num [moment,firstPair,lastPair,other,otherSeed,Fintype.sum_prod_type,Fin.sum_univ_two,
        Fintype.sum_bool,sign,barIdx,e₁,e₂,f₁,f₂]

end Check

theorem first_contraction_insufficient :
    ∃ x : Scalars, (∀ p q r, cyclic (entry x) p q r = 0) ∧
      (∀ p q, firstPair (entry x) p q = 0) ∧ ¬ FTerms x := by
  refine ⟨point _ Check.probe_traceless, Check.probe_cyclic, Check.probe_first, ?_⟩
  intro h
  have he := h Check.e₁ Check.e₁
  rw [entry_point,Check.probe_moment] at he
  norm_num at he

theorem first_contraction_unnecessary :
    ∃ x : Scalars, (∀ p q r, cyclic (entry x) p q r = 0) ∧
      FTerms x ∧ ¬ ∀ p q, firstPair (entry x) p q = 0 := by
  refine ⟨point _ Check.other_traceless, ((traceless_iff _).mp Check.other_traceless).2.2,
    Check.other_moment, ?_⟩
  intro h
  have he := h Check.e₂ Check.e₂
  rw [entry_point,Check.other_first] at he
  norm_num at he

end Torus.First
