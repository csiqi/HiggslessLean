module

public import Torus.Neutral
public import Torus.ProductCentral
public import Torus.FEquivalence
public import Torus.Quotient

@[expose] public section

/-! The only vacuum of theory (vi) is Q = Φ = 0. The estimates below
start with the entries of the two matrices of an arbitrary diagonal
generator. No spectrum is supplied to the final theorem. -/
noncomputable section
open Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.VI
set_option maxHeartbeats 1500000

section Weights
attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup
variable {U : Submodule ℝ GroupAlg}

private theorem charge_eval {n : ℕ} (x : Fin n → U) (p : I n) (u : U) :
    signedAt (fun i => ⟪x i,u⟫) p = ⟪signedAt x p,u⟫ := by
  unfold signedAt
  split <;> simp

theorem diag_Q (hu : U ≤ H) (u : U) (z : Matter) (i : P) (j : S) :
    Q (act u.val z) i j =
      Complex.I * ↑⟪signedAt (xCharge U) i + signedAt (yCharge U) j,u⟫ * Q z i j := by
  rw [Q_act,diag_fst hu,diag_snd hu]
  simp only [onTwo,gaugeDiag_val,Matrix.diagonal_apply,charge_eval,inner_add_left]
  simp
  ring

theorem diag_phi (hu : U ≤ H) (u : U) (z : Matter) (i j k : P) :
    Phi (act u.val z) i j k =
      Complex.I * ↑⟪signedAt (xCharge U) i + signedAt (xCharge U) j +
        signedAt (xCharge U) k,u⟫ * Phi z i j k := by
  rw [Phi_act,diag_fst hu]
  simp only [onThree,gaugeDiag_val,Matrix.diagonal_apply,charge_eval,inner_add_left]
  simp
  ring

private theorem kill_component {w : U} (hw : w ≠ 0) {c : ℂ}
    (h : Complex.I * ↑⟪w,w⟫ * c = 0) : c = 0 := by
  have hn : w.val ≠ 0 := fun e => hw (Subtype.ext e)
  have he : ⟪w.val,w.val⟫ ≠ 0 := (real_inner_self_pos.mpr hn).ne'
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr he))

theorem fixed_Q (hu : U ≤ H) (z : Matter) (hz : z ∈ model.fixed U) (i : P) (j : S)
    (h : signedAt (xCharge U) i + signedAt (yCharge U) j ≠ 0) : Q z i j = 0 := by
  let w := signedAt (xCharge U) i + signedAt (yCharge U) j
  have he : act w.val z = 0 := hz w.val w.property
  apply kill_component h
  rw [← diag_Q hu w z i j, he]
  rfl

theorem fixed_phi (hu : U ≤ H) (z : Matter) (hz : z ∈ model.fixed U) (i j k : P)
    (h : signedAt (xCharge U) i + signedAt (xCharge U) j + signedAt (xCharge U) k ≠ 0) :
    Phi z i j k = 0 := by
  let w := signedAt (xCharge U) i + signedAt (xCharge U) j + signedAt (xCharge U) k
  have he : act w.val z = 0 := hz w.val w.property
  apply kill_component h
  rw [← diag_phi hu w z i j k,he]
  rfl

theorem model_test : model.Test := by
  apply neutral_test model rfl
  intro U hu ord
  exact fixed_upper (xCharge U) (yCharge U) (model.fixed U) (fixed_Q hu) (fixed_phi hu)

end Weights

theorem higgsless : model.Higgsless := model.zero_of_test model_test

theorem flat_iff (z : Matter) : FTerms z ∧ DTerms z ↔ model.ZeroMoment z := by
  rw [zero_iff,fterms_iff,and_comm]

theorem only_vacuum (z : Matter) : FTerms z ∧ DTerms z ↔ z = 0 := by
  rw [flat_iff]
  exact ⟨higgsless z, by rintro rfl; intro i a; simp⟩

theorem fields_vanish (q : Two) (f : Three) (hp : Primitive f)
    (hf : FTerms (field q f hp)) (hd : DTerms (field q f hp)) : q = 0 ∧ f = 0 := by
  have e := (only_vacuum _).mp ⟨hf,hd⟩
  exact ⟨congrArg Q e,congrArg Phi e⟩

theorem one_point (K : Type) [Group K] [MulAction K model.Locus] :
    ∃ p : model.Reduced K, ∀ q, q = p := by
  have hs := model.locus_iff.mpr higgsless
  have h0 : ∀ g : K, g • model.origin = model.origin := fun _ => hs.elim _ _
  obtain ⟨p⟩ := model.reduced_nonempty K
  exact ⟨p,fun q => ((model.reduced_iff K h0).mpr higgsless).elim q p⟩

end Torus.VI
