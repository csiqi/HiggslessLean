module

public import Torus.Cartan
public import Torus.GaugeCentral
public import Torus.PairCount

@[expose] public section

/-! The adjoint multiplicity in a diagonal subspace is the sum of a
symmetric-square and an exterior-square multiplicity. The same variable
u runs through both factors, so diagonal subspaces need not split. -/
noncomputable section
open Module Submodule Classical
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.VI
set_option maxHeartbeats 600000

theorem gaugeCentral_freq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [LinearOrder W] {n : ℕ} (sp : Bool) (x : Fin n → W) :
    (finrank ℝ (gaugeCentral sp x) : ℤ) =
      freq ((if sp then sym2 else wedge2) (signed (List.ofFn x))) 0 := by
  rw [gaugeCentral_dim, ← pair_card]
  congr 2
  exact Subsingleton.elim _ _

private theorem finrank_product {M N : Type} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (L : Submodule ℝ M) (R : Submodule ℝ N) :
    finrank ℝ (L.prod R) = finrank ℝ L + finrank ℝ R := by
  rw [(L.prodEquiv R).finrank_eq, finrank_prod]

attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (A : Action GroupAlg V) (hbr : A.br = bracket) {U : Submodule ℝ GroupAlg}
include hbr

theorem product_central_sum (hu : U ≤ H) :
    finrank ℝ (A.cent U) = finrank ℝ (gaugeCentral true (xCharge U)) +
      finrank ℝ (gaugeCentral false (yCharge U)) := by
  let e : GroupAlg ≃ₗ[ℝ] (Gauge 4 true × Gauge 3 false) := WithLp.linearEquiv 2 ℝ _
  have he : (A.cent U).map e.toLinearMap =
      (gaugeCentral true (xCharge U)).prod (gaugeCentral false (yCharge U)) := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      constructor
      · intro u
        have h := ha u.val u.property
        rw [hbr] at h
        rw [← diag_fst hu]
        exact congrArg WithLp.fst h
      · intro u
        have h := ha u.val u.property
        rw [hbr] at h
        rw [← diag_snd hu]
        exact congrArg WithLp.snd h
    · rintro ⟨a,b⟩ ⟨ha,hb⟩
      refine ⟨WithLp.toLp 2 (a,b), ?_,rfl⟩
      intro t ht
      let u : U := ⟨t,ht⟩
      rw [hbr]
      apply group_ext
      · change gaugeBr 4 true u.val.fst a = 0
        rw [diag_fst hu]
        exact ha u
      · change gaugeBr 3 false u.val.snd b = 0
        rw [diag_snd hu]
        exact hb u
  rw [← e.finrank_map_eq (A.cent U), he, finrank_product]

theorem product_central_dim (hu : U ≤ H) :
    finrank ℝ (A.cent U) =
      Fintype.card {p : PairIndex true 4 //
        signedAt (xCharge U) p.val.1 + signedAt (xCharge U) p.val.2 = 0} +
      Fintype.card {p : PairIndex false 3 //
        signedAt (yCharge U) p.val.1 + signedAt (yCharge U) p.val.2 = 0} := by
  rw [product_central_sum A hbr hu, gaugeCentral_dim, gaugeCentral_dim]
  simp only [← Nat.card_eq_fintype_card]

theorem product_central_freq (hu : U ≤ H) [LinearOrder U] :
    (finrank ℝ (A.cent U) : ℤ) = freq (sym2 (signed (List.ofFn (xCharge U)))) 0 +
      freq (wedge2 (signed (List.ofFn (yCharge U)))) 0 := by
  rw [product_central_sum A hbr hu, Nat.cast_add, gaugeCentral_freq, gaugeCentral_freq]
  rfl

omit hbr in
private theorem neutral_inequality
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (x : Fin 4 → W) (y : Fin 3 → W) (m g : ℤ)
    (hr : crk (List.ofFn x ++ List.ofFn y) = (finrank ℝ W : ℤ))
    (hg : ∀ [LinearOrder W], g = freq (sym2 (signed (List.ofFn x))) 0 +
      freq (wedge2 (signed (List.ofFn y))) 0)
    (hm : ∀ [LinearOrder W], m ≤ 2*(freq (wedge3 (signed (List.ofFn x))) 0 -
      freq (signed (List.ofFn x)) 0 +
      freq (tensor (signed (List.ofFn x)) (signed (List.ofFn y))) 0)) :
    m + 4*(finrank ℝ W : ℤ) - 4*g ≤ 0 := by
  let := lexOrder W
  let := lexCompat W
  have hc := character_bound (List.ofFn x) (List.ofFn y) (by simp) (by simp)
  rw [hr, ← hg] at hc
  linarith only [hc,@hm inferInstance]

/-- An upper bound on the number of independent neutral tensor entries
suffices. In particular we need no surjectivity assertion for the map
from the primitive tensor to its permitted coordinates. -/
theorem neutral_test [FiniteDimensional ℝ V]
    (hm : ∀ (U : Submodule ℝ GroupAlg), U ≤ H → ∀ [LinearOrder U],
      let x := signed (List.ofFn (xCharge U))
      let y := signed (List.ofFn (yCharge U))
      (finrank ℝ (A.fixed U) : ℤ) ≤ 2*(freq (wedge3 x) 0 - freq x 0 + freq (tensor x y) 0)) :
    A.Test := by
  have aux (U : Submodule ℝ GroupAlg) (hu : U ≤ H) : A.excess U ≤ 0 := by
    have key := neutral_inequality (W := U) (xCharge U) (yCharge U) (finrank ℝ (A.fixed U))
      (finrank ℝ (A.cent U)) (charge_rank hu) (fun [_] => product_central_freq A hbr hu)
      (fun [_] => hm U hu)
    exact key
  exact cartan_test A hbr aux

end Torus.VI
