module

public import Torus.Quiver

@[expose] public section

/-! Block estimates for an orthogonal node attached to USp(8). -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace VI
/-- One slot for each possible first occurrence of a positive character
among the four symplectic coordinates. Unused slots can be padded by zeros. -/
structure Blocks where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ

def dot (m n : Blocks) := m.p*n.p + m.q*n.q + m.r*n.r + m.s*n.s
def allowance (m : Blocks) := m.p^2 / 4 + m.q^2 / 4 + m.r^2 / 4 + m.s^2 / 4

theorem match_one (m n : ℤ) : m*n - n*n ≤ m^2 / 4 := by
  have h : 4*(m*n - n*n) ≤ m^2 := by linarith only [sq_nonneg (m-2*n)]
  omega

theorem match_all (m n : Blocks) : dot m n - dot n n ≤ allowance m := by
  unfold dot allowance
  linarith only [match_one m.p n.p,match_one m.q n.q,match_one m.r n.r,match_one m.s n.s]

theorem zeros (z u : ℤ) : 2*z*u - u*(2*u-1) ≤ z*(z+1)/2 := by
  have he : 2*(2*z*u - u*(2*u-1)) ≤ z*(z+1) := by
    linarith only [consecutive (z-2*u)]
  omega

def extra (l : List (W × ℤ)) := (l.map fun p => p.2^2).sum

theorem extras (l : List (W × ℤ)) (xs : List W) (hl : ∀ p ∈ l, 0 < p.2) :
    crk (l.map Prod.fst ++ xs) ≤ crk xs + extra l := by
  induction l with
  | nil => simp [extra]
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hb : 1 ≤ p.2^2 := by nlinarith
    have hr := crk_step p.1 (l.map Prod.fst ++ xs)
    simp only [extra,List.map_cons,List.sum_cons,List.cons_append] at *
    omega
end VI
end Torus
