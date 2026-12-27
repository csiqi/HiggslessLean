module

public import Torus.Counts

@[expose] public section

/-! One calculation for all the orthosymplectic trees. For a vector of
multiplicities, nodes is the sum of squares and edges is the sum of
products along edges. sign is the signed sum (SO positive). -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

structure Tree (B : Type) where
  nodes : B → ℤ
  edges : B → ℤ
  sign : B → ℤ

namespace Tree
variable {B : Type} (q : Tree B)

/-- a is half the neutral dimension vector. One entry of l per
nonzero pair of characters records one of the two multiplicities. -/
def counts (a : B) (l : List (W × B)) : Counts W where
  labels := l.map Prod.fst
  hyper := 2*q.edges a + (l.map fun p => q.edges p.2).sum
  central := 2*q.nodes a - q.sign a + (l.map fun p => q.nodes p.2).sum

def valid (l : List (W × B)) := ∀ p ∈ l, 0 < q.nodes p.2
def positive := ∀ b, 0 < q.nodes b → q.edges b < q.nodes b
def neutral := ∀ b, q.sign b ≤ 2*(q.nodes b - q.edges b)

theorem safe (h₁ : q.positive) (h₂ : q.neutral) (a : B)
    (l : List (W × B)) (hl : q.valid l) : (q.counts a l).safe := by
  unfold Counts.safe counts
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,crk_nil]
    have h := h₂ a
    omega
  | cons p l ih =>
    have hh := h₁ p.2 (hl p (by simp))
    have ht := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hr := crk_step p.1 (l.map Prod.fst)
    simp only [List.map_cons,List.sum_cons] at *
    omega

end Tree
/-- Consecutive integers have nonnegative product. -/
theorem consecutive (x : ℤ) : 0 ≤ x*(x+1) := by
  rcases le_or_gt 0 x with h | h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

end Torus
