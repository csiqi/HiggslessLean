module

public import Torus.Blocks

@[expose] public section

/-! USp(8) with a half-hyper in Λ³₀. The coordinates are ordered up to
sign. All tests are equalities of characters on the entire subspace. -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace VI
variable [LinearOrder W] [IsOrderedAddMonoid W]

def zcount (a b c d : W) : ℤ :=
  if a ≠ 0 then 0 else if b ≠ a then 1 else if c ≠ b then 2 else if d ≠ c then 3 else 4

def mult (a b c d : W) : Blocks where
  p := if a = 0 then 0 else if b ≠ a then 1 else if c ≠ b then 2 else if d ≠ c then 3 else 4
  q := if b = a then 0 else if c ≠ b then 1 else if d ≠ c then 2 else 3
  r := if c = b then 0 else if d ≠ c then 1 else 2
  s := if d = c then 0 else 1

/-- Four sign choices modulo simultaneous sign reversal. -/
def triple (a b c : W) : ℤ :=
  δ (a+b=c) + δ (a+c=b) + δ (b+c=a) + δ (a+b+c=0)

theorem triple_eq {a b c : W} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) :
    triple a b c = δ (a+b=c) + δ (a=0 ∧ b=c) + 2*δ (c=0) := by
  unfold triple δ
  grind (splits := 14)

def primitive (a b c d : W) :=
  2*zcount a b c d + triple a b c + triple a b d + triple a c d + triple b c d

/-- Discard each coordinate already forced by repetition or an earlier pair sum. -/
def pivots (a b c d : W) :=
  δ (a≠0) + δ (b≠a) + δ (c≠b ∧ c≠a+b) +
  δ (d≠c ∧ d≠a+b ∧ d≠a+c ∧ d≠b+c)

theorem rank_estimate (a b c d : W) : crk [d,c,b,a] ≤ pivots a b c d := by
  have h1 := crk_first a
  have h2 : crk [b,a] ≤ crk [a] + δ (b≠a) := by
    apply crk_pivot
    intro h
    exact known (by simp [not_not.mp h])
  have h3 : crk [c,b,a] ≤ crk [b,a] + δ (c≠b ∧ c≠a+b) := by
    apply crk_pivot
    intro h
    have hh : c = b ∨ c = a+b := by grind
    rcases hh with rfl | rfl
    · exact known (by simp)
    · exact Submodule.add_mem _ (known (by simp)) (known (by simp))
  have h4 : crk [d,c,b,a] ≤ crk [c,b,a] + δ (d≠c ∧ d≠a+b ∧ d≠a+c ∧ d≠b+c) := by
    apply crk_pivot
    intro h
    have hh : d = c ∨ d = a+b ∨ d = a+c ∨ d = b+c := by grind
    rcases hh with rfl | rfl | rfl | rfl
    · exact known (by simp)
    all_goals exact Submodule.add_mem _ (known (by simp)) (known (by simp))
  unfold pivots
  omega

end VI
end Torus
