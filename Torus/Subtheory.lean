module

public import Torus.Action

@[expose] public section

/-! When does a vacuum of a subquiver survive in the full quiver?
We set the extra fields to zero. If the action on the remaining
fields factors through the smaller gauge algebra, each moment map
pulls back along that same projection. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Torus.Action

variable {G H V W : Type}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

structure Subtheory (A : Action G V) (B : Action H W) where
  includeField : V →ₗᵢ[ℝ] W
  project : H →ₗ[ℝ] G
  rot : ∀ i x, includeField (A.R i x) = B.R i (includeField x)
  act : ∀ a x, includeField (A.ρ (project a) x) = B.ρ a (includeField x)

namespace Subtheory
variable {A : Action G V} {B : Action H W} (s : A.Subtheory B)

theorem pullback (x : V) (i : Fin 3) (a : H) :
    ⟪B.R i (s.includeField x), B.ρ a (s.includeField x)⟫ =
      ⟪A.R i x, A.ρ (s.project a) x⟫ := by
  rw [← s.rot, ← s.act, s.includeField.inner_map_map]

theorem extend {x : V} (hx : A.ZeroMoment x) : B.ZeroMoment (s.includeField x) :=
  fun i a => (s.pullback x i a).trans (hx i (s.project a))

theorem zero_iff (hs : Function.Surjective s.project) (x : V) :
    B.ZeroMoment (s.includeField x) ↔ A.ZeroMoment x := by
  refine ⟨?_,s.extend⟩
  intro h i b
  obtain ⟨a,rfl⟩ := hs b
  exact (s.pullback x i a).symm.trans (h i a)

theorem extend_nonzero {x : V} (hx : A.ZeroMoment x) (hn : x ≠ 0) :
    B.ZeroMoment (s.includeField x) ∧ s.includeField x ≠ 0 :=
  ⟨s.extend hx,fun e => hn (s.includeField.injective (e.trans (map_zero _).symm))⟩

include s in
theorem higgsless (h : B.Higgsless) : A.Higgsless := by
  intro x hx
  exact s.includeField.injective ((h _ (s.extend hx)).trans (map_zero _).symm)

def trans {K X : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {C : Action K X}
    (t : B.Subtheory C) : A.Subtheory C where
  includeField := t.includeField.comp s.includeField
  project := s.project.comp t.project
  rot i x := (congrArg t.includeField (s.rot i x)).trans (t.rot i _)
  act a x := (congrArg t.includeField (s.act (t.project a) x)).trans (t.act a _)

end Subtheory

/-- At fixed gauge algebra, deleting a quaternionic summand of the
matter representation preserves Higgslessness. -/
theorem higgsless_of_extra_matter (A : Action G V) (B : Action G W) (e : V →ₗᵢ[ℝ] W)
    (hr : ∀ i x, e (A.R i x) = B.R i (e x))
    (ha : ∀ a x, e (A.ρ a x) = B.ρ a (e x))
    (h : B.Higgsless) : A.Higgsless :=
  (show A.Subtheory B from ⟨e,LinearMap.id,hr,ha⟩).higgsless h

/-- At fixed matter content the implication goes the other way for
the gauge algebra. Each added generator imposes three more equations. -/
theorem higgsless_of_subalgebra (A : Action G V) (B : Action H V) (j : G →ₗ[ℝ] H)
    (hr : A.R = B.R) (ha : ∀ a, A.ρ a = B.ρ (j a))
    (h : A.Higgsless) : B.Higgsless := by
  intro x hx
  apply h x
  intro i a
  rw [hr,ha]
  exact hx i (j a)

end Torus.Action
