module

public import Torus.Normal

@[expose] public section

/-! A quartic norm of the moment map, its minimum and the quaternionic averaging identity. -/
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

def mu (i : Fin 3) (a : G) (x : V) := ⟪A.R i x, A.ρ a x⟫

def F (x : V) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin (finrank ℝ G), (A.mu i (finBasis ℝ G j) x)^2

theorem F_nonneg (x) : 0 ≤ A.F x := by unfold F; positivity

theorem zero_of_F {x : V} (h : A.F x = 0) : A.ZeroMoment x := by
  unfold F at h
  intro i a
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h i
    (Finset.mem_univ i)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h₁
  have e : (innerₗ V (A.R i x)).comp (A.ρ.flip x) = (0 : G →ₗ[ℝ] ℝ) := by
    apply (finBasis ℝ G).ext
    intro j
    exact sq_eq_zero_iff.mp (h₂ j (Finset.mem_univ j))
  exact LinearMap.congr_fun e a

theorem F_cont : Continuous A.F := by
  unfold F
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (Continuous.inner (𝕜 := ℝ) (A.R i).continuous_of_finiteDimensional
    (A.ρ (finBasis ℝ G j)).continuous_of_finiteDimensional).pow 2

theorem F_scale (r : ℝ) (x : V) : A.F (r • x) = r^4 * A.F x := by
  simp only [F,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [mu,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem F_min {W : Submodule ℝ V} (hne : ∃ v ∈ W, v ≠ 0) :
    ∃ x ∈ W, ⟪x,x⟫ = 1 ∧ ∀ v ∈ W, A.F x * ⟪v,v⟫^2 ≤ A.F v := by
  let S := Metric.sphere (0:V) 1 ∩ (W : Set V)
  have mem (v : V) (hv : v ∈ W) (hn : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨?_, W.smul_mem _ hv⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (by positivity : 0 ≤ ‖v‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  obtain ⟨v,hv,hn⟩ := hne
  have hc : IsCompact S := (isCompact_sphere (0:V) 1).inter_right W.closed_of_finiteDimensional
  obtain ⟨x,⟨hs,hx⟩,hm⟩ := hc.exists_isMinOn ⟨_,mem v hv hn⟩ A.F_cont.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hs
  refine ⟨x,hx,by rw [real_inner_self_eq_norm_sq,hs,one_pow],?_⟩
  intro w hw
  by_cases h : w = 0
  · simpa [h] using A.F_nonneg w
  have he : A.F x ≤ A.F (‖w‖⁻¹ • w) := hm (mem w hw h)
  rw [A.F_scale,inv_pow,← div_eq_inv_mul] at he
  rw [real_inner_self_eq_norm_sq,← pow_mul]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr h) 4)).mp he

theorem mu_add {x y : V} (h : A.Normal x y) (r : ℝ) (i) (a) :
    A.mu i a (r • x + y) = r^2 * A.mu i a x + A.mu i a y := by
  have ha : ⟪A.R i x,A.ρ a y⟫ = 0 := by
    rw [real_inner_comm, A.skew, A.comm, real_inner_comm, (h a).2, neg_zero]
  have hb : ⟪A.R i y,A.ρ a x⟫ = 0 := by
    rw [A.swapR, (h a).2, neg_zero]
  simp only [mu,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,ha,hb]
  ring

theorem mu_rot (i j : Fin 3) (a) (y) :
    A.mu i a (A.R j y) = if i = j then A.mu i a y else -A.mu i a y := by
  unfold mu
  rw [A.comm]
  split
  · subst j; rw [A.isoR]
  · rename_i h; rw [A.anti i j h,inner_neg_left,A.isoR]

theorem F_reflect {x y : V} (h : A.Normal x y) (r : ℝ) :
    A.F ((-r) • x + y) = A.F (r • x + y) := by
  simp only [F,A.mu_add h,neg_sq]

theorem average {x y : V} (h : A.Normal x y) (r : ℝ) :
    A.F (r • x + y) + A.F (r • x + A.R 0 y) +
    A.F (r • x + A.R 1 y) + A.F (r • x + A.R 2 y) =
    4*r^4*A.F x + 4*A.F y := by
  simp only [F,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [A.mu_add h, A.mu_add (A.normal_R h 0), A.mu_add (A.normal_R h 1),
      A.mu_add (A.normal_R h 2), A.mu_rot, A.mu_rot, A.mu_rot]
  fin_cases i <;> norm_num <;> ring
end Action
end Torus
