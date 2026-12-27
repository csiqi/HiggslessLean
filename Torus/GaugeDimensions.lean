module

public import Torus.ProductCentral

@[expose] public section

/-! At the trivial subspace the centralizer is the entire gauge algebra.
Evaluating the character identities there checks both gauge dimensions.
The diagonal Cartan has four independent coordinates in the symplectic
factor and three in the orthogonal factor. -/
noncomputable section
open Module
open scoped Matrix.Norms.Frobenius
namespace Torus.VI

private theorem gauge_dim_zero (sp : Bool) (n : ℕ) :
    (finrank ℝ (Gauge n sp) : ℤ) =
      freq ((if sp then sym2 else wedge2) (signed (List.ofFn (0 : Fin n → ℝ)))) 0 := by
  have he : gaugeCentral sp (0 : Fin n → ℝ) = ⊤ := by
    apply eq_top_iff.mpr
    intro a _ t
    simp
    change gaugeBr n sp (gaugeDiag n sp 0) a = 0
    simp
  rw [← gaugeCentral_freq, he, finrank_top]

theorem usp8_finrank : finrank ℝ (Gauge 4 true) = 36 := by
  have he := gauge_dim_zero true 4
  norm_num [List.ofFn_succ,signed,sym2,wedge2,δ] at he
  exact_mod_cast he

theorem so6_finrank : finrank ℝ (Gauge 3 false) = 15 := by
  have he := gauge_dim_zero false 3
  norm_num [List.ofFn_succ,signed,wedge2,δ] at he
  exact_mod_cast he

theorem group_finrank : finrank ℝ GroupAlg = 51 := by
  rw [(WithLp.linearEquiv 2 ℝ (Gauge 4 true × Gauge 3 false)).finrank_eq,
    finrank_prod,usp8_finrank,so6_finrank]

theorem cartan_finrank : finrank ℝ H = 7 := by
  let f : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] GroupAlg :=
    (WithLp.linearEquiv 2 ℝ (Gauge 4 true × Gauge 3 false)).symm.toLinearMap.comp
      ((gaugeDiag 4 true).prodMap (gaugeDiag 3 false))
  have hinj : Function.Injective f := by
    intro a b h
    exact Prod.ext (gaugeDiag_injective _ _ (congrArg WithLp.fst h))
      (gaugeDiag_injective _ _ (congrArg WithLp.snd h))
  have he : LinearMap.range f = H := by
    apply le_antisymm
    · rintro _ ⟨⟨x,y⟩,rfl⟩
      exact (mem_H _).mpr ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    · intro a ha
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (mem_H _).mp ha
      exact ⟨(x,y), group_ext hx hy⟩
  rw [← he,LinearMap.finrank_range_of_inj hinj,finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]

end Torus.VI
