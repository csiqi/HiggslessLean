module

public import Torus.First.Neutral
public import Torus.First.Check
public import Torus.ProductCentral

@[expose] public section

/-! Theory (i). Can a nonzero traceless tensor in the 16 solve all
three moment-map equations? The two trace conditions reduce the
neutral count precisely to that of the rank-two sporadic calculation. -/
noncomputable section
open Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.First
open VI
set_option maxHeartbeats 1200000

def cartan := LinearMap.range (gaugeDiag 2 true)

theorem cartan_abelian : model.Abelian cartan := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact gaugeDiag_comm _ _ _

theorem group_finrank : finrank ℝ GaugeAlg = 10 := by
  have he : gaugeCentral true (0 : Fin 2 → ℝ) = ⊤ := by
    apply eq_top_iff.mpr
    intro a _ t
    simp
    change gaugeBr 2 true (gaugeDiag 2 true 0) a = 0
    simp
  have h := gaugeCentral_freq true (0 : Fin 2 → ℝ)
  rw [he,finrank_top] at h
  norm_num [List.ofFn_succ,signed,sym2,wedge2,δ] at h
  exact_mod_cast h

section Weights
attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

def charge (U : Submodule ℝ GaugeAlg) (i : Fin 2) : U :=
  (InnerProductSpace.toDual ℝ U).symm (LinearMap.toContinuousLinearMap
    ((diagonalEntry true i).comp U.subtype))

variable {U : Submodule ℝ GaugeAlg}

theorem diagonal (hu : U ≤ cartan) (u : U) :
    u.val = gaugeDiag 2 true (fun i => ⟪charge U i,u⟫) := by
  obtain ⟨x,hx⟩ := hu u.property
  rw [← hx]
  congr 1
  funext i
  rw [charge,InnerProductSpace.toDual_symm_apply]
  change x i = diagonalEntry true i u.val
  rw [← hx,diagonalEntry_spec]

theorem full_rank (hu : U ≤ cartan) :
    crk (List.ofFn (charge U)) = (finrank ℝ U : ℤ) := by
  apply rank_of_separates (W := U)
  intro u h
  have he : (fun i => ⟪charge U i,u⟫) = 0 :=
    funext fun i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  apply Subtype.ext
  change u.val = 0
  rw [diagonal hu,he,map_zero]

theorem central_dim (hu : U ≤ cartan) [LinearOrder U] :
    (finrank ℝ (model.cent U) : ℤ) = freq (sym2 (signed (List.ofFn (charge U)))) 0 := by
  have he : model.cent U = gaugeCentral true (charge U) := by
    apply le_antisymm
    · intro a ha u
      rw [← diagonal hu u]
      exact ha u.val u.property
    · intro a ha b hb
      let u : U := ⟨b,hb⟩
      change gaugeBr 2 true u.val a = 0
      rw [diagonal hu u]
      exact ha u
  rw [he,gaugeCentral_freq]
  rfl

private theorem signed_eval (x : Fin 2 → U) (p : Slot) (u : U) :
    signedAt (fun i => ⟪x i,u⟫) p = ⟪signedAt x p,u⟫ := by
  unfold signedAt
  split <;> simp

theorem act_diagonal (hu : U ≤ cartan) (u : U) (z : Scalars) (p q r : Slot) :
    entry (gaugeAct u.val z) p q r =
      Complex.I * ↑⟪weight (charge U) (r,p,q),u⟫ * entry z p q r := by
  rw [entry_act,diagonal hu]
  simp only [onThree,gaugeDiag_val,Matrix.diagonal_apply,signed_eval,weight,inner_add_left]
  simp
  ring

theorem fixed_iff (hu : U ≤ cartan) (z : Scalars) :
    z ∈ model.fixed U ↔ ∀ p q r, weight (charge U) (r,p,q) ≠ 0 → entry z p q r = 0 := by
  constructor
  · intro hz p q r hn
    let w := weight (charge U) (r,p,q)
    have h : gaugeAct w.val z = 0 := hz w.val w.property
    have hw : w.val ≠ 0 := fun e => hn (Subtype.ext e)
    have he : ⟪w.val,w.val⟫ ≠ 0 := (real_inner_self_pos.mpr hw).ne'
    have k := act_diagonal hu w z p q r
    rw [h,entry_zero] at k
    exact (mul_eq_zero.mp k.symm).resolve_left (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr he))
  · intro hz a ha
    let u : U := ⟨a,ha⟩
    change gaugeAct u.val z = 0
    apply ext
    intro p q r
    rw [act_diagonal hu]
    by_cases hn : weight (charge U) (r,p,q) = 0
    · simp only [hn,inner_zero_left,Complex.ofReal_zero,mul_zero,zero_mul]
      rfl
    · rw [hz _ _ _ hn,mul_zero]; rfl

theorem excess_le (hu : U ≤ cartan) : model.excess U ≤ 0 := by
  let := lexOrder U
  let := lexCompat U
  have h := character_bound (charge U)
  have he := neutral_dim (charge U) (model.fixed U) (fixed_iff hu)
  rw [full_rank hu,← central_dim hu] at h
  unfold Action.excess
  linarith only [h,he]

end Weights

theorem model_test : model.Test := by
  intro T ht
  let r := gaugeDiag 2 true (regularValues 2)
  obtain ⟨U,hu,he⟩ := model.move_into gaugeBr_jacobi cartan r
    ⟨regularValues 2,rfl⟩ cartan_abelian gauge_regular T ht
  have h := he.trans_le (excess_le hu)
  unfold Action.excess at h
  omega

theorem higgsless : model.Higgsless := model.zero_of_test model_test

theorem only_vacuum (z : Scalars) : model.ZeroMoment z ↔ z = 0 :=
  ⟨higgsless z,by rintro rfl; intro i a; simp⟩

theorem flat_vacuum (z : Scalars) : FTerms z ∧ DTerms z ↔ z = 0 :=
  (flat_iff z).trans (only_vacuum z)

theorem field_vanishes (q : Cube) (hp : Traceless q)
    (hf : FTerms (point q hp)) (hd : DTerms (point q hp)) : q = 0 :=
  congrArg entry ((flat_vacuum _).mp ⟨hf,hd⟩)

theorem one_point (K : Type) [Group K] [MulAction K model.Locus] :
    ∃ p : model.Reduced K, ∀ q, q = p := by
  have hs := model.locus_iff.mpr higgsless
  have h0 : ∀ g : K, g • model.origin = model.origin := fun _ => hs.elim _ _
  obtain ⟨p⟩ := model.reduced_nonempty K
  exact ⟨p,fun q => ((model.reduced_iff K h0).mpr higgsless).elim q p⟩

end Torus.First
