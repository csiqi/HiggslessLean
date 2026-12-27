module

public import Torus.Quiver

@[expose] public section

/-! E₈ in star order, with the central USp vertex first. E₇ is obtained by
setting the multiplicity at the far end of the long arm to zero. -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

structure E where
  s : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

namespace E
def nodes (x : E) := x.s^2 + x.a^2 + x.b^2 + x.c^2 + x.d^2 + x.e^2 + x.f^2 + x.g^2
def edges (x : E) := x.s*x.a + x.a*x.b + x.b*x.c + x.c*x.d + x.s*x.e + x.e*x.f + x.s*x.g
def sign (x : E) := -x.s + x.a - x.b + x.c - x.d + x.e - x.f + x.g
def Q (x : E) := x.nodes - x.edges
def graph : Tree E := ⟨nodes,edges,sign⟩

/-- Weighted differences from the vector (6,5,4,3,2,4,2,3). -/
theorem squares (x : E) : 720*x.Q =
    12*(5*x.s-6*x.a)^2 + 18*(4*x.a-5*x.b)^2 +
    30*(3*x.b-4*x.c)^2 + 60*(2*x.c-3*x.d)^2 +
    15*(4*x.s-6*x.e)^2 + 45*(2*x.e-4*x.f)^2 + 20*(3*x.s-6*x.g)^2 +
    180*x.d^2 := by
  unfold Q nodes edges
  ring

theorem nonneg (x : E) : 0 ≤ x.Q := by
  have h : 0 ≤ 720*x.Q := by rw [squares]; positivity
  omega

theorem definite (x : E) (hz : x.Q = 0) : x.nodes = 0 ∧ x.sign = 0 := by
  have h := x.squares
  rw [hz] at h
  have h1 := sq_nonneg (5*x.s-6*x.a)
  have h2 := sq_nonneg (4*x.a-5*x.b)
  have h3 := sq_nonneg (3*x.b-4*x.c)
  have h4 := sq_nonneg (2*x.c-3*x.d)
  have h5 := sq_nonneg (4*x.s-6*x.e)
  have h6 := sq_nonneg (2*x.e-4*x.f)
  have h7 := sq_nonneg (3*x.s-6*x.g)
  have h8 := sq_nonneg x.d
  have hd : x.d = 0 := sq_eq_zero_iff.mp (by omega)
  have c4 : 2*x.c-3*x.d = 0 := sq_eq_zero_iff.mp (by omega)
  have c3 : 3*x.b-4*x.c = 0 := sq_eq_zero_iff.mp (by omega)
  have c2 : 4*x.a-5*x.b = 0 := sq_eq_zero_iff.mp (by omega)
  have c1 : 5*x.s-6*x.a = 0 := sq_eq_zero_iff.mp (by omega)
  have c5 : 4*x.s-6*x.e = 0 := sq_eq_zero_iff.mp (by omega)
  have c6 : 2*x.e-4*x.f = 0 := sq_eq_zero_iff.mp (by omega)
  have c7 : 3*x.s-6*x.g = 0 := sq_eq_zero_iff.mp (by omega)
  have hs : x.s = 0 := by omega
  have ha : x.a = 0 := by omega
  have hb : x.b = 0 := by omega
  have hc : x.c = 0 := by omega
  have he : x.e = 0 := by omega
  have hf : x.f = 0 := by omega
  have hg : x.g = 0 := by omega
  simp [nodes,sign,hs,ha,hb,hc,hd,he,hf,hg]

/-- Evaluate Q(kx-w) for Cw = 2ε and Q(w) = 8. -/
theorem shifted (x : E) (k : ℤ) : 0 ≤ k^2*x.Q - 2*k*x.sign + 8 := by
  let y : E := ⟨k*x.s-14,k*x.a-12,k*x.b-8,k*x.c-6,k*x.d-2,k*x.e-10,k*x.f-4,k*x.g-8⟩
  have h : y.Q = k^2*x.Q - 2*k*x.sign + 8 := by
    simp only [Q,nodes,edges,sign,y]; ring
  rw [← h]
  exact y.nonneg

theorem pos : graph.positive := by
  intro x hx
  change 0 < x.nodes at hx
  change x.edges < x.nodes
  have hq : 0 < x.Q := lt_of_le_of_ne x.nonneg
    (fun h => hx.ne' (x.definite h.symm).1)
  exact sub_pos.mp hq

theorem bound : graph.neutral := by
  intro x
  change x.sign ≤ 2*x.Q
  have h := x.nonneg
  by_cases hz : x.Q = 0
  · rw [(x.definite hz).2,hz]; decide
  have h2 := x.shifted 2
  have h3 := x.shifted 3
  norm_num at h2 h3
  omega

theorem safe (a : E) (l : List (W × E)) (h : graph.valid l) :
    (graph.counts a l).safe := graph.safe pos bound a l h

end E
end Torus
