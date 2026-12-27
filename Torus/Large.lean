module

public import Torus.Coordinates

@[expose] public section

/-! The complete character inequality for case (vi), allowing arbitrary
multiplicities at the orthogonal end. -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace VI
variable [LinearOrder W] [IsOrderedAddMonoid W]

set_option maxHeartbeats 4000000 in
theorem core {a b c d : W} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d) :
    pivots a b c d + primitive a b c d +
      zcount a b c d * (zcount a b c d + 1) / 2 + allowance (mult a b c d) ≤
      zcount a b c d * (2*zcount a b c d + 1) + dot (mult a b c d) (mult a b c d) := by
  unfold primitive pivots
  rw [triple_eq ha hb hc, triple_eq ha hb (hc.trans hd),
    triple_eq ha (hb.trans hc) hd, triple_eq (ha.trans hb) hc hd]
  by_cases h0 : a = 0 <;> by_cases h1 : b = a <;>
    by_cases h2 : c = b <;> by_cases h3 : d = c
  all_goals
    simp only [zcount,mult,allowance,dot,h0,h1,h2,h3,δ,ne_eq,not_true_eq_false,
      not_false_eq_true, ite_true, ite_false]
    norm_num
  all_goals grind (splits := 20)

def caseVI (a b c d : W) (u : ℤ) (n : Blocks) (l : List (W × ℤ)) : Counts W :=
  let z := zcount a b c d
  let m := mult a b c d
  { labels := l.map Prod.fst ++ [d,c,b,a]
    hyper := primitive a b c d + 2*z*u + dot m n
    central := z*(2*z+1) + dot m m + u*(2*u-1) + dot n n + extra l }

theorem safe_VI {a b c d : W} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d)
    (u : ℤ) (n : Blocks) (l : List (W × ℤ)) (hl : ∀ p ∈ l, 0 < p.2) :
    (caseVI a b c d u n l).safe := by
  simp only [Counts.safe,caseVI]
  linarith only [core ha hb hc hd, rank_estimate a b c d, extras l [d,c,b,a] hl,
    match_all (mult a b c d) n, zeros (zcount a b c d) u]

end VI
end Torus
