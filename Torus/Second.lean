module

public import Torus.Second.Transfer
public import Torus.Quotient

@[expose] public section

/-! The SU(3) × SU(2) half-hypermultiplet in (8,2). The zero-level
equations on a doublet of traceless 3 × 3 matrices have a single
solution. We also check the dimensions at the trivial subspace. -/
noncomputable section
open Matrix Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Second

theorem only_vacuum (z : Matter) : model.ZeroMoment z ↔ z = 0 := by
  exact ⟨higgsless z,by rintro rfl; intro i a; simp⟩

theorem fields_vanish (p q : M 3) (hp : p.trace = 0) (hq : q.trace = 0)
    (h : model.ZeroMoment (mk p q hp hq)) : p = 0 ∧ q = 0 :=
  ⟨congrArg X (higgsless _ h),congrArg Y (higgsless _ h)⟩

theorem one_point (K : Type) [Group K] [MulAction K model.Locus] :
    ∃ p : model.Reduced K, ∀ q, q = p := by
  have hs := model.locus_iff.mpr higgsless
  have h0 : ∀ g : K, g • model.origin = model.origin := fun _ => hs.elim _ _
  obtain ⟨p⟩ := model.reduced_nonempty K
  exact ⟨p,fun q => ((model.reduced_iff K h0).mpr higgsless).elim q p⟩

theorem block_zero (n : ℕ) : block (0 : Fin n → ℝ) 0 = sl n := by
  apply Submodule.ext
  intro a
  exact ⟨fun h => h.1,fun h => ⟨h,by simp⟩⟩

theorem compact_zero (n : ℕ) : compactBlock (0 : Fin n → ℝ) = su n := by
  apply Submodule.ext
  intro a
  change (a ∈ block (0 : Fin n → ℝ) 0 ∧ aᴴ = -a) ↔ aᴴ = -a ∧ a.trace = 0
  rw [block_zero,and_comm]
  rfl

theorem su3_finrank : finrank ℝ (su 3) = 8 := by
  have h := compact_three (0 : Fin 3 → ℝ)
  rw [compact_zero] at h
  norm_num [δ] at h
  exact_mod_cast h

theorem su2_finrank : finrank ℝ (su 2) = 3 := by
  have h := compact_two (0 : Fin 2 → ℝ) (by simp)
  rw [compact_zero] at h
  norm_num [δ] at h
  exact_mod_cast h

theorem adjoint_finrank : finrank ℝ (sl 3) = 16 := by
  have h := double_compact (0 : Fin 3 → ℝ)
  rw [compact_zero, block_zero, su3_finrank] at h
  exact h.symm

theorem gauge_finrank : finrank ℝ Gauge = 11 := by
  rw [(WithLp.linearEquiv 2 ℝ (su 3 × su 2)).finrank_eq,finrank_prod,su3_finrank,su2_finrank]

theorem matter_finrank : finrank ℝ Matter = 32 := by
  rw [(WithLp.linearEquiv 2 ℝ (sl 3 × sl 3)).finrank_eq,finrank_prod,adjoint_finrank]

private theorem regular_dim {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (a : Fin 3 → W) (b : Fin 2 → W) (hb : b 1 = -b 0)
    (h₁ : a 0 ≠ a 1) (h₂ : a 1 ≠ a 2) (h₃ : a 0 ≠ a 2) (hy : b 0 ≠ 0) :
    finrank ℝ (compactBlock a) + finrank ℝ (compactBlock b) = 3 := by
  let := lexOrder W
  let := lexCompat W
  have k := compact_three a
  have l := compact_two b hb
  simp only [δ,h₁,h₂,h₃,hy,ite_false] at k l
  omega

section
attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

private theorem regular_rank (U : Submodule ℝ Gauge) (hu : U ≤ H) (hr : regular ∈ U) :
    finrank ℝ (model.cent U) = 3 := by
  let u : U := ⟨regular,hr⟩
  have hx (i : Fin 3) : ⟪x U i,u⟫ = r3 i := by
    rw [x_apply]
    change (diagM r3 i i).im = _
    simp [diagM]
  have hy : y U 0 ≠ 0 := by
    intro h
    have e := y_apply u 0
    rw [h,inner_zero_left] at e
    change 0 = (diagM r2 0 0).im at e
    simp [diagM,r2] at e
  have hn (i j : Fin 3) (h : r3 i ≠ r3 j) : x U i ≠ x U j := by
    intro e
    apply h
    rw [← hx,← hx, e]
  exact (central_rank hu).trans (regular_dim (W := U) (x U) (y U) (y_neg U)
    (hn 0 1 (by norm_num [r3])) (hn 1 2 (by norm_num [r3])) (hn 0 2 (by norm_num [r3])) hy)
end

theorem cartan_finrank : finrank ℝ H = 3 := by
  have eq : model.cent H = H :=
    le_antisymm (fun a ha => central_regular a (ha regular regular_mem)) abelian
  rw [← eq]
  exact regular_rank H le_rfl regular_mem

end Torus.Second
