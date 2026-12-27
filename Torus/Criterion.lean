module

public import Torus.Energy

@[expose] public section

/-! The infinitesimal torus criterion, in both directions. -/
noncomputable section
open Module Submodule LinearMap
open scoped RealInnerProductSpace
namespace Torus

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
namespace Action
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable (A : Action G V)

theorem pair_bound {W : Submodule ℝ V} {x z : V} (hx : x ∈ W) (hu : ⟪x,x⟫ = 1)
    (hm : ∀ v ∈ W, A.F x * ⟪v,v⟫^2 ≤ A.F v)
    (hz : z ∈ W) (hn : A.Normal x z) (r : ℝ) :
    A.F x * (r^2 + ⟪z,z⟫)^2 ≤ A.F (r • x + z) := by
  have hp := hm _ (W.add_mem (W.smul_mem r hx) hz)
  have hq := hm _ (W.add_mem (W.smul_mem (-r) hx) hz)
  rw [A.F_reflect hn] at hq
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hu,real_inner_comm x z] at hp hq
  linarith only [hp,hq,mul_nonneg (A.F_nonneg x) (sq_nonneg (2*r*⟪x,z⟫))]

theorem test_of_zero (h : A.Higgsless) : A.Test := by
  intro T ht
  by_contra! hd
  obtain ⟨v,hv,hn,_⟩ := A.normal_exists ht hd (show (0:V) ∈ A.fixed T from (A.fixed T).zero_mem)
  obtain ⟨x,hx,hu,hm⟩ := A.F_min (W := A.fixed T) ⟨v,hv,hn⟩
  have hp : 0 < A.F x := by
    refine lt_of_le_of_ne (A.F_nonneg x) ?_
    intro e
    have ex := h x (A.zero_of_F e.symm)
    simp [ex] at hu
  obtain ⟨y,hy,hn,ho⟩ := A.normal_exists ht hd hx
  have hb (r : ℝ) : 2 * A.F x * ⟪y,y⟫ * r^2 ≤ A.F y := by
    have hf (j) := A.pair_bound hx hu hm (A.fixed_R hy j) (A.normal_R ho j) r
    simp only [A.isoR] at hf
    linarith only [A.pair_bound hx hu hm hy ho r, hf 0, hf 1, hf 2,
      A.average ho r, mul_nonneg hp.le (sq_nonneg ⟪y,y⟫)]
  let c := A.F y / (2 * A.F x * ⟪y,y⟫)
  have hc : c < (c + 1)^2 := by nlinarith only [sq_nonneg (c + 1/2)]
  have hpos : 0 < 2 * A.F x * ⟪y,y⟫ := mul_pos (by positivity) (real_inner_self_pos.mpr hn)
  have hl := (div_lt_iff₀ hpos).mp hc
  rw [mul_comm] at hl
  exact (hb (c + 1)).not_gt hl

/-- Only the origin solves the three moment-map equations iff the dimension
inequality holds for every abelian subalgebra, including the zero subalgebra. -/
theorem higgsless_iff : A.Higgsless ↔ A.Test := ⟨A.test_of_zero, A.zero_of_test⟩

end Action
end Torus
