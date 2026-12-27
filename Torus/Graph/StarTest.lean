module

public import Torus.Graph.Tripod

@[expose] public section

namespace Torus.Graph.Tripod

def Fits (p : ℕ) (a u : ℕ → ℤ) := ∀ j, 0 < j → j < p → 0 ≤ u j ∧ u j ≤ a j

def Pass (p q r : ℕ) (s R : ℤ) (a b c : ℕ → ℤ) :=
  ∀ (t : ℤ) (u v w : ℕ → ℤ), u 0 = t → v 0 = t → w 0 = t →
    0 ≤ t → t ≤ R → Fits p a u → Fits q b v → Fits r c w →
    let n := t^2 + node p u + node q v + node r w
    let e := edge p u + edge q v + edge r w
    (0 < n → e < n) ∧ s*(t - signs p u - signs q v - signs r w) ≤ 2*(n-e)

end Torus.Graph.Tripod
