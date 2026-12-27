module

public import Torus.Graph.Dimensions
public import Torus.Graph.Witness

@[expose] public section

/-! A finite test for arbitrary bifundamental diagrams with even orthogonal
dimensions. On a nonzero charge we count the multiplicities of one sign.
On the zero charge we use half the dimension of the neutral block. -/
noncomputable section
open Torus.VI Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Graph.Diagram

set_option maxHeartbeats 1500000
attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]

theorem charge_bound (h : d.BoundedGood)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (x : ∀ i, Fin (d.rank i) → W)
    (sep : ∀ u : W, (∀ i j, ⟪x i j,u⟫ = 0) → u = 0) :
    d.model.excess (d.diag x).range ≤ 0 := by
  let := lexOrder W
  let := lexCompat W
  exact (d.excess_iff x sep).mpr (d.estimate_bounded h x sep)

theorem diagonal_bound (h : d.BoundedGood) (U : Submodule ℝ d.Algebra) (hu : U ≤ d.H) :
    d.model.excess U ≤ 0 := by
  have e := d.charge_bound h (W := U) (d.charge U) (d.charge_sep hu)
  rwa [d.diag_charge hu,Submodule.range_subtype] at e

theorem test (h : d.BoundedGood) : d.model.Test := by
  intro T ht
  obtain ⟨U,hu,he⟩ := d.move T ht
  have hn := he.trans_le (d.diagonal_bound h U hu)
  unfold Action.excess at hn
  omega

theorem criterion : d.model.Higgsless ↔ d.BoundedGood := by
  constructor
  · intro h
    apply d.bounded_of_all
    intro W _ _ _ _ _ x sep
    apply (d.excess_iff x sep).mp
    have ht := d.model.test_of_zero h _ (d.diag_ab x)
    unfold Action.excess
    omega
  · exact fun h => d.model.zero_of_test (d.test h)

theorem higgsless (h : d.Good) : d.model.Higgsless :=
  d.criterion.mpr (d.bounded_of_good h)

theorem has_vacuum (h : ¬d.BoundedGood) : ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  have hn := mt d.criterion.mp h
  unfold Action.Higgsless at hn
  push Not at hn
  exact hn

end Torus.Graph.Diagram
