module

public import Torus.Base

@[expose] public section

/-! Characters as lists, with one entry per weight vector. The head
of a list occurs once or not at all in an exterior monomial. -/
namespace Torus.VI
variable {W : Type} [AddCommGroup W]

def signed : List W → List W
  | [] => []
  | a :: l => a :: (-a) :: signed l

def tensor (x y : List W) := y.flatMap (fun b => x.map (· + b))

def wedge2 : List W → List W
  | [] => []
  | a :: l => l.map (a + ·) ++ wedge2 l

def sym2 (l : List W) := l.map (fun a => a+a) ++ wedge2 l

def wedge3 : List W → List W
  | [] => []
  | a :: l => (wedge2 l).map (a + ·) ++ wedge3 l

end Torus.VI
