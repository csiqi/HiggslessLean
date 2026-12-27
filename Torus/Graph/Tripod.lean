module

public import Torus.Graph.Basic

@[expose] public section

/-! A trivalent tree with arm lengths p−1, q−1 and r−1.
We number the vertices of each arm starting at the common vertex 0. -/
namespace Torus.Graph.Tripod

def node (p : ℕ) (u : ℕ → ℤ) := ∑ j ∈ Finset.range (p-1), u (j+1)^2
def edge (p : ℕ) (u : ℕ → ℤ) := ∑ j ∈ Finset.range (p-1), u j * u (j+1)
def signs (p : ℕ) (u : ℕ → ℤ) := ∑ j ∈ Finset.range (p-1), (-1:ℤ)^j * u (j+1)

end Torus.Graph.Tripod
