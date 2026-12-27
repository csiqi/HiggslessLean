module

public import Torus.Table

@[expose] public section

/-! The orientation records which factor carries the symplectic form.
A rank n at a vertex means that the defining space has dimension 2n. -/
namespace Torus.Graph
structure Diagram (N L : Type) where
  sp : N → Bool
  rank : N → ℕ
  left : L → N
  right : L → N
  hl : ∀ l, sp (left l) = true
  hr : ∀ l, sp (right l) = false

namespace Diagram
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]

def nodes (_d : Diagram N L) (b : N → ℤ) := ∑ i, b i ^ 2
def edges (b : N → ℤ) := ∑ l, b (d.left l) * b (d.right l)
def sign (b : N → ℤ) := ∑ i, if d.sp i then -b i else b i

def Good : Prop :=
  (∀ b, 0 < d.nodes b → d.edges b < d.nodes b) ∧
  (∀ b, d.sign b ≤ 2*(d.nodes b - d.edges b))

end Diagram
end Torus.Graph
