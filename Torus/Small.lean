module

public import Torus.Counts

@[expose] public section

/-! The two rank-two/rank-three sporadic calculations. The order on the
real span of characters is an auxiliary additive total order. -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable [LinearOrder W] [IsOrderedAddMonoid W]

def pairZeros (a b : W) : ℤ := δ (a = b) + δ (a + b = 0)

/-- (i) USp(4), half-hyper in the 16. The defining weights occur twice. -/
def caseI (a b : W) : Counts W where
  labels := [b,a]
  hyper := 2*(δ (a=0) + δ (b=0)) + pairZeros (a+a) b + pairZeros (b+b) a
  central := 2 + 2*(δ (a=0) + δ (b=0) + pairZeros a b)

theorem safe_I {a b : W} (ha : 0 ≤ a) (hb : a ≤ b) : (caseI a b).safe := by
  have h1 := crk_first a
  have h2 : crk [b,a] ≤ crk [a] + δ (b ≠ 0 ∧ b ≠ a ∧ b ≠ a+a) := by
    apply crk_pivot
    intro h
    have hh : b = 0 ∨ b = a ∨ b = a+a := by grind
    have k : a ∈ supportSpace [a] := known (by simp)
    rcases hh with rfl | rfl | rfl
    · exact Submodule.zero_mem _
    · exact k
    · exact Submodule.add_mem _ k k
  simp only [Counts.safe,caseI,pairZeros,δ] at *
  grind

/-- (ii) SU(3) × SU(2). The positive A₂ roots are a,b,a+b and the
A₁ doublet has weights ±c. Include the two Cartan weights of the 8. -/
def caseII (a b c : W) : Counts W where
  labels := [c,b,a]
  hyper := 2*δ (c=0) + pairZeros a c + pairZeros b c + pairZeros (a+b) c
  central := 3 + 2*(δ (a=0) + δ (b=0) + δ (a+b=0) + δ (c=0))

theorem safe_II {a b c : W} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (caseII a b c).safe := by
  have h1 := crk_first a
  have h2 : crk [b,a] ≤ crk [a] + δ (b ≠ 0 ∧ b ≠ a) := by
    apply crk_pivot
    intro h
    have hh : b = 0 ∨ b = a := by grind
    rcases hh with rfl | rfl
    · exact Submodule.zero_mem _
    · exact known (by simp)
  have h3 : crk [c,b,a] ≤ crk [b,a] + δ (c ≠ 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ a+b) := by
    apply crk_pivot
    intro h
    have hh : c = 0 ∨ c = a ∨ c = b ∨ c = a+b := by grind
    rcases hh with rfl | rfl | rfl | rfl
    · exact Submodule.zero_mem _
    · exact known (by simp)
    · exact known (by simp)
    · exact Submodule.add_mem _ (known (by simp)) (known (by simp))
  simp only [Counts.safe,caseII,pairZeros,δ] at *
  grind (splits := 18)

end Torus
