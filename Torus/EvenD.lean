module

public import Torus.Quiver

@[expose] public section

/-! D_(4+2k). Start with the two orthogonal prongs, then adjoin
an orthogonal-symplectic pair to the long arm at each step. -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

inductive D where
  | fork (u v : ℤ)
  | step (a b : ℤ) (tail : D)

namespace D
def pairs : D → ℕ
  | fork _ _ => 0
  | step _ _ t => pairs t + 1

def head : D → ℤ
  | fork u v => u + v
  | step a _ _ => a

def nodes : D → ℤ
  | fork u v => u^2 + v^2
  | step a b t => a^2 + b^2 + nodes t

def edges : D → ℤ
  | fork _ _ => 0
  | step a b t => a*b + b*t.head + edges t

def sign : D → ℤ
  | fork u v => u + v
  | step a b t => a - b + sign t

def cost (t : D) := 2*(t.nodes - t.edges) - t.head^2

theorem fork_cost (u v : ℤ) : (fork u v).cost = (u-v)^2 := by
  simp only [cost,head,nodes,edges]; ring

theorem step_cost (a b : ℤ) (t : D) :
    (step a b t).cost = (a-b)^2 + (b-t.head)^2 + t.cost := by
  simp only [cost,head,nodes,edges]; ring

theorem nonneg (t : D) : 0 ≤ t.cost := by
  induction t with
  | fork u v => rw [fork_cost]; positivity
  | step a b t ih => rw [step_cost]; positivity

theorem definite (t : D) (hc : t.cost = 0) (hh : t.head = 0) : t.nodes = 0 := by
  induction t with
  | fork u v =>
    rw [fork_cost,sq_eq_zero_iff] at hc
    rw [head] at hh
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    simp [nodes,hu,hv]
  | step a b t ih =>
    rw [step_cost] at hc
    rw [head] at hh
    have e₁ := sq_nonneg (a-b)
    have e₂ := sq_nonneg (b-t.head)
    have e₃ := nonneg t
    have hab : a-b = 0 := sq_eq_zero_iff.mp (by omega)
    have hbt : b-t.head = 0 := sq_eq_zero_iff.mp (by omega)
    have hb : b = 0 := by omega
    have h := ih (by omega) (by omega)
    simp [nodes,hh,hb,h]

theorem signed (t : D) : 0 ≤ t.cost + t.head - t.sign := by
  induction t with
  | fork u v =>
    simp only [fork_cost,head,sign,add_sub_cancel_right]; positivity
  | step a b t ih =>
    rw [step_cost,head,sign]
    linarith only [ih,sq_nonneg (a-b),consecutive (b-t.head)]

def graph : Tree D := ⟨nodes,edges,sign⟩

theorem pos : graph.positive := by
  intro t h
  change 0 < t.nodes at h
  change t.edges < t.nodes
  by_contra! he
  have hc := t.nonneg
  have hz : t.cost + t.head^2 ≤ 0 := by unfold cost; omega
  have hh := sq_nonneg t.head
  exact h.ne' (t.definite (by omega) (sq_eq_zero_iff.mp (by omega)))

theorem bound : graph.neutral := by
  intro t
  change t.sign ≤ 2*(t.nodes - t.edges)
  have h := t.signed
  unfold cost at h
  linarith only [h,consecutive (-t.head)]

theorem safe (a : D) (l : List (W × D)) (h : graph.valid l) :
    (graph.counts a l).safe := graph.safe pos bound a l h

end D
end Torus
