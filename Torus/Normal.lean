module

public import Torus.Obstruction

@[expose] public section

/-! A quaternionic normal direction to the infinitesimal orbit exists if a test fails. -/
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

theorem extend_orth {T : Submodule ℝ G} {x y : V}
    (hx : x ∈ A.fixed T) (hy : y ∈ A.fixed T)
    (hz : ∀ a ∈ A.cent T, ⟪A.ρ a x,y⟫ = 0) (b : G) : ⟪A.ρ b x,y⟫ = 0 := by
  let f : G →ₗ[ℝ] ℝ := (innerₗ V y).comp (A.ρ.flip x)
  let z := (InnerProductSpace.toDual ℝ G).symm (LinearMap.toContinuousLinearMap f)
  have rep (a : G) : ⟪z,a⟫ = ⟪A.ρ a x,y⟫ := by
    rw [real_inner_comm y (A.ρ a x)]
    exact InnerProductSpace.toDual_symm_apply
  have hc : z ∈ A.cent T := by
    intro t ht
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [A.inv,rep,A.rep,hx t ht,map_zero,sub_zero,A.skew,hy t ht,inner_zero_right,neg_zero,neg_zero]
  have hzz := hz z hc
  rw [← rep] at hzz
  rw [← rep, inner_self_eq_zero.mp hzz, inner_zero_left]

def Normal (x y : V) : Prop :=
  ∀ a, ⟪A.ρ a x,y⟫ = 0 ∧ ∀ i, ⟪A.R i (A.ρ a x),y⟫ = 0

theorem normal_exists {T : Submodule ℝ G} (ht : A.Abelian T)
    (hd : 4 * finrank ℝ (A.cent T) < finrank ℝ (A.fixed T) + 4 * finrank ℝ T)
    {x : V} (hx : x ∈ A.fixed T) :
    ∃ y ∈ A.fixed T, y ≠ 0 ∧ A.Normal x y := by
  let U := (A.orb T x).range
  let K := (A.hull U).range
  have hk := Submodule.finrank_mono (A.ker_contains ht hx)
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hu := (A.orb T x).finrank_range_add_finrank_ker
  change finrank ℝ U + _ = _ at hu
  have hdim : finrank ℝ K < finrank ℝ (A.fixed T) := by
    have hm : finrank ℝ K ≤ 4 * finrank ℝ U := A.hull_dim_le U
    omega
  have hn : A.fixed T ⊓ Kᗮ ≠ ⊥ := by
    intro hz
    have m := Submodule.finrank_sup_add_finrank_inf_eq (A.fixed T) Kᗮ
    rw [hz, finrank_bot] at m
    have n := K.finrank_add_finrank_orthogonal
    have w := (A.fixed T ⊔ Kᗮ).finrank_le
    omega
  obtain ⟨y,⟨hy,hp⟩,hny⟩ := (Submodule.ne_bot_iff _).mp hn
  have base (a) (ha : a ∈ A.cent T) : A.ρ a x ∈ U :=
    ⟨⟨a,ha⟩,rfl⟩
  have main (a) (ha : a ∈ A.cent T) : ⟪A.ρ a x,y⟫ = 0 := by
    apply (K.mem_orthogonal y).mp hp
    refine ⟨((⟨A.ρ a x,base a ha⟩,0),0,0),?_⟩
    simp [hull]
  have rot (i : Fin 3) (a) (ha : a ∈ A.cent T) : ⟪A.ρ a (A.R i x),y⟫ = 0 := by
    rw [A.comm]
    apply (K.mem_orthogonal y).mp hp
    let u : U := ⟨A.ρ a x,base a ha⟩
    fin_cases i
    · exact ⟨((0,u),0,0), by simp [hull,u]⟩
    · exact ⟨((0,0),u,0), by simp [hull,u]⟩
    · exact ⟨((0,0),0,u), by simp [hull,u]⟩
  refine ⟨y,hy,hny,fun a => ⟨A.extend_orth hx hy main a, fun i => ?_⟩⟩
  rw [← A.comm]
  exact A.extend_orth (A.fixed_R hx i) hy (rot i) a

theorem normal_R {x y : V} (h : A.Normal x y) (j : Fin 3) :
    A.Normal x (A.R j y) := by
  intro a
  have he (w : V) : ⟪w,A.R j y⟫ = - ⟪A.R j w,y⟫ := by rw [A.skewR,neg_neg]
  have ho := (h a).2
  refine ⟨by rw [he, ho,neg_zero], fun i => ?_⟩
  rw [he]
  let w := A.ρ a x
  have hik : A.R 0 (A.R 2 w) = -A.R 1 w := by rw [← A.ij, A.square]
  have hkj : A.R 2 (A.R 1 w) = -A.R 0 w := by rw [← A.ij, A.square, map_neg]
  change -⟪A.R j (A.R i w),y⟫ = 0
  change ∀ i, ⟪A.R i w,y⟫ = 0 at ho
  have hw : ⟪w,y⟫ = 0 := (h a).1
  fin_cases j <;> fin_cases i <;>
    simp [A.square, A.ij, hik, hkj, A.anti 1 0 (by decide), A.anti 1 2 (by decide),
      A.anti 2 0 (by decide), ho, hw]

end Action
end Torus
