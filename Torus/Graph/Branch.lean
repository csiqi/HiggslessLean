module

public import Torus.Graph.Arms
public import Torus.Graph.Forks

@[expose] public section

namespace Torus.Graph.Diagram

variable {N L : Type} (d : Diagram N L)

def polarity (i : N) : ℤ := if d.sp i then -1 else 1

/-- A complete arm, including the common root. Edge j goes from j to j+1.
There are no further links at any noncentral vertex. -/
structure Branch (i : N) (e : L) (p : ℕ) where
  ray : Ray (d.polarity i) (d.ranks i) p
  point : ℕ → N
  link : ℕ → L
  root : point 0 = i
  first : link 0 = e
  ranks : ∀ j, j < p → ray.rank j = d.ranks (point j)
  joins : ∀ j, j+1 < p → d.Joins (link j) (point j) (point (j+1))
  falls : ∀ j, j+1 < p →
    d.ranks (point (j+1)) + (if d.sp (point (j+1)) then 1 else 0) <
    d.ranks (point j) + (if d.sp (point j) then 1 else 0)
  covers : ∀ j, j+1 < p → ∀ l k, d.Joins l (point (j+1)) k →
    l = link j ∨ (j+2 < p ∧ l = link (j+1))

end Torus.Graph.Diagram
