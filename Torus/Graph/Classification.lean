module

public import Torus.Graph.StarModel
public import Torus.Graph.TripodBounds
public import Torus.Graph.Criterion

@[expose] public section

/-! The classification for balanced three-arm quivers with even
orthogonal nodes. Each Ray imposes the balance equations along one arm.
The hypothesis hc is the remaining equation at the central vertex. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Tripod
variable {s R : ℤ} {p q r : ℕ}

theorem classification (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hpq : p ≤ q) (hqr : q ≤ r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    (star p q r s R a.rank b.rank c.rank).model.Higgsless ↔ Listed a b c := by
  rw [Diagram.criterion, bounded_iff p q r s R a.rank b.rank c.rank hs a.center_pos
      a.pos b.pos c.pos, pass_iff a b c hs hpq hqr hc]

theorem off_list (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hpq : p ≤ q) (hqr : q ≤ r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s)
    (hn : ¬Listed a b c) :
    let d := star p q r s R a.rank b.rank c.rank
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  have h := mt (classification a b c hs hpq hqr hc).mp hn
  unfold Action.Higgsless at h
  push Not at h
  exact h

end Torus.Graph.Tripod
