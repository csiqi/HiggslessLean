module

public import Torus.Gauge
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! We compute the real dimension of a compact centralizer by adjoining
a second copy multiplied by i. The resulting matrices have free complex
entries indexed by the neutral symmetric or alternating pairs. -/
noncomputable section
open Module Matrix Classical
open scoped ComplexConjugate RealInnerProductSpace
namespace Torus.VI

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n : ℕ} {sp : Bool} {x : Fin n → W}

set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

def gaugeCentral (sp : Bool) (x : Fin n → W) : Submodule ℝ (Gauge n sp) where
  carrier := {a | ∀ t : W, gaugeBr n sp (gaugeDiag n sp (fun i => ⟪x i,t⟫)) a = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb t; rw [map_add,ha,hb,add_zero]
  smul_mem' := by intro r a ha t; rw [map_smul,ha,smul_zero]

theorem signedAt_inner (x : Fin n → W) (p : I n) (t : W) :
    signedAt (fun i => ⟪x i,t⟫) p = ⟪signedAt x p,t⟫ := by
  unfold signedAt
  split <;> simp

theorem gaugeCentral_mem (a : Gauge n sp) (x : Fin n → W) :
    a ∈ gaugeCentral sp x ↔
      ∀ p q, signedAt x p ≠ signedAt x q → a.val p q = 0 := by
  constructor
  · intro h p q hp
    let u := signedAt x p - signedAt x q
    have hu : ⟪u,u⟫ ≠ 0 := fun e => hp (sub_eq_zero.mp (inner_self_eq_zero.mp e))
    have e := gaugeDiag_entry (fun i => ⟪x i,u⟫) a p q
    rw [h u, signedAt_inner,signedAt_inner,← inner_sub_left] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (mul_ne_zero Complex.I_ne_zero (mt Complex.ofReal_eq_zero.mp hu))
  · intro h t
    apply Subtype.ext
    apply Matrix.ext
    intro p q
    rw [gaugeDiag_entry,signedAt_inner,signedAt_inner]
    by_cases hp : signedAt x p = signedAt x q
    · simp [hp]
    · simp [h p q hp]

namespace Central

def twist (sp : Bool) (p q : I n) : ℂ := -(sign sp p * sign sp q)

theorem twist_symm (sp : Bool) (p q : I n) : twist sp p q = twist sp q p := by
  simp [twist, mul_comm]

@[simp] theorem twist_sq (sp : Bool) (p q : I n) :
    twist sp p q * twist sp p q = 1 := by
  unfold twist
  rw [neg_mul_neg, mul_mul_mul_comm,sign_mul_sign,sign_mul_sign,one_mul]

@[simp] theorem twist_bar (sp : Bool) (p q : I n) :
    twist sp (barIdx q) (barIdx p) = twist sp p q := by
  cases sp <;> simp [twist,sign_bar,mul_comm]

@[simp] theorem twist_conj (sp : Bool) (p q : I n) :
    conj (twist sp p q) = twist sp p q := by
  simp [twist]

@[simp] theorem twist_diag (sp : Bool) (p : I n) :
    twist sp p (barIdx p) = if sp then 1 else -1 := by
  cases sp <;> simp [twist,sign_bar]

/-- The remaining relations after complexification. -/
def Allowed (sp : Bool) (x : Fin n → W) (M : Mat n) : Prop :=
  (∀ p q, M p q = twist sp p q * M (barIdx q) (barIdx p)) ∧
  (∀ p q, signedAt x p ≠ signedAt x q → M p q = 0)

variable {M N : Mat n}

theorem Allowed.adjoint (h : Allowed sp x M) : Allowed sp x Mᴴ := by
  constructor
  · intro p q
    simp only [conjTranspose_apply, Complex.star_def]
    rw [h.1 q p, map_mul, twist_conj, twist_symm]
  · intro p q hn
    simp [h.2 q p (Ne.symm hn)]

theorem Allowed.plus (h : Allowed sp x M) (k : Allowed sp x N) : Allowed sp x (M + N) := by
  constructor
  · intro p q
    rw [Matrix.add_apply,h.1 p q,k.1 p q,Matrix.add_apply,mul_add]
  · intro p q hn
    simp [h.2 p q hn,k.2 p q hn]

theorem Allowed.scale (h : Allowed sp x M) (r : ℂ) : Allowed sp x (r • M) := by
  constructor
  · intro p q
    simp only [Matrix.smul_apply,smul_eq_mul]
    rw [h.1 p q, mul_left_comm]
  · intro p q hn
    simp [h.2 p q hn]

theorem allowed (a : gaugeCentral sp x) : Allowed sp x a.val.val := by
  refine ⟨?_, (gaugeCentral_mem a.val x).mp a.property⟩
  intro p q
  have e := gauge_real a.val p q
  rw [gauge_skew] at e
  apply mul_right_cancel₀ (sign_ne_zero sp q)
  rw [e,twist]
  linear_combination sign sp p * a.val.val (barIdx q) (barIdx p) * sign_mul_sign sp q

theorem Allowed.real (h : Allowed sp x M) (hs : Mᴴ = -M) : M ∈ Gauge n sp := by
  refine ⟨hs,?_⟩
  intro p q
  have e : conj (M (barIdx p) (barIdx q)) = -M (barIdx q) (barIdx p) :=
    congrArg (fun N : Mat n => N (barIdx q) (barIdx p)) hs
  rw [h.1 p q,e,twist]
  linear_combination - sign sp p * M (barIdx q) (barIdx p) * sign_mul_sign sp q

theorem Allowed.split (h : Allowed sp x M) :
    ∃ a b : gaugeCentral sp x, M = a.val.val + Complex.I • b.val.val := by
  let A := (2⁻¹ : ℂ) • (M - Mᴴ)
  let B := (-Complex.I / 2) • (M + Mᴴ)
  have hA : Allowed sp x A := by
    apply Allowed.scale
    simpa only [neg_one_smul,sub_eq_add_neg] using h.plus (h.adjoint.scale (-1))
  have hB : Allowed sp x B := (h.plus h.adjoint).scale _
  have ka : Aᴴ = -A := by simp [A,← smul_neg]
  have kb : Bᴴ = -B := by simp [B,add_comm,neg_div]
  let a : Gauge n sp := ⟨A,hA.real ka⟩
  let b : Gauge n sp := ⟨B,hB.real kb⟩
  refine ⟨⟨a,(gaugeCentral_mem a x).mpr hA.2⟩,⟨b,(gaugeCentral_mem b x).mpr hB.2⟩,?_⟩
  change M = A + Complex.I • B
  unfold A B
  rw [smul_smul, show Complex.I * (-Complex.I / 2) = (2⁻¹ : ℂ) by
      rw [← mul_div_assoc,mul_neg,Complex.I_mul_I]; ring,
    ← smul_add,sub_add_add_cancel,← two_smul ℂ,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]

abbrev Neutral (sp : Bool) (x : Fin n → W) :=
  {p : PairIndex sp n // signedAt x p.val.1 + signedAt x p.val.2 = 0}

def data (f : Neutral sp x → ℂ) (p q : I n) : ℂ :=
  if h : orderPair sp p q then
    if k : signedAt x p + signedAt x q = 0 then f ⟨⟨(p,q),h⟩,k⟩ else 0
  else 0

def extend (f : Neutral sp x → ℂ) : Mat n :=
  Matrix.of fun p q =>
    if toLex (barIdx p) ≤ toLex q then data f (barIdx p) q
    else twist sp p q * data f q (barIdx p)

theorem extend_allowed (f : Neutral sp x → ℂ) : Allowed sp x (extend f) := by
  constructor
  · intro p q
    simp only [extend,of_apply,barIdx_barIdx,twist_bar]
    rcases lt_trichotomy (toLex (barIdx p)) (toLex q) with h|h|h
    · rw [ite_eq_left h.le,ite_eq_right h.not_ge,← mul_assoc,twist_sq,one_mul]
    · have e : q = barIdx p := toLex.injective h.symm
      subst q
      cases sp <;> simp [data,orderPair]
    · rw [ite_eq_left h.le,ite_eq_right h.not_ge]
  · intro p q hn
    have h : signedAt x (barIdx p) + signedAt x q ≠ 0 := by
      rw [signedAt_bar, ne_eq, neg_add_eq_zero]
      exact hn
    have h' : signedAt x q + signedAt x (barIdx p) ≠ 0 := by rw [add_comm]; exact h
    simp [extend,data,h,h',-signedAt_bar]

theorem read_extend (f : Neutral sp x → ℂ) (z : Neutral sp x) :
    extend f (barIdx z.val.val.1) z.val.val.2 = f z := by
  rcases z with ⟨⟨⟨p,q⟩,ho⟩,hz⟩
  change signedAt x p + signedAt x q = 0 at hz
  change orderPair sp p q at ho
  have h : toLex p ≤ toLex q := by
    unfold orderPair at ho
    split at ho
    · exact ho
    · exact ho.le
  simp [extend,h,data,ho,hz]

theorem Allowed.vanish (h : Allowed sp x M)
    (hz : ∀ z : Neutral sp x, M (barIdx z.val.val.1) z.val.val.2 = 0) : M = 0 := by
  have step (p q : I n) (hle : toLex p ≤ toLex q) : M (barIdx p) q = 0 := by
    by_cases hn : signedAt x (barIdx p) = signedAt x q
    · have he : signedAt x p + signedAt x q = 0 := by rw [← hn,signedAt_bar,add_neg_cancel]
      by_cases ho : orderPair sp p q
      · exact hz ⟨⟨(p,q),ho⟩,he⟩
      cases sp
      · have heq : q = p := toLex.injective
          (le_antisymm (le_of_not_gt (by simpa [orderPair] using ho)) hle)
        subst q
        have e := h.1 (barIdx p) p
        rw [barIdx_barIdx,twist_symm,twist_diag] at e
        norm_num at e
        linear_combination e / 2
      · exact False.elim (ho (by simpa [orderPair] using hle))
    · exact h.2 _ _ hn
  apply Matrix.ext
  intro p q
  rcases le_total (toLex (barIdx p)) (toLex q) with he|he
  · simpa using step (barIdx p) q he
  · rw [h.1,step q (barIdx p) he,mul_zero,Matrix.zero_apply]

def coords (sp : Bool) (x : Fin n → W) :
    (gaugeCentral sp x × gaugeCentral sp x) →ₗ[ℝ] (Neutral sp x → ℂ) where
  toFun := fun a z =>
    (a.1.val.val + Complex.I • a.2.val.val) (barIdx z.val.val.1) z.val.val.2
  map_add' := by intros; funext z; simp; ring
  map_smul' := by intros; funext z; simp [Complex.real_smul]; ring

theorem coords_surjective (sp : Bool) (x : Fin n → W) :
    Function.Surjective (coords sp x) := by
  intro f
  obtain ⟨a,b,h⟩ := (extend_allowed f).split
  refine ⟨(a,b),?_⟩
  funext z
  change (a.val.val + Complex.I • b.val.val) (barIdx z.val.val.1) z.val.val.2 = _
  rw [← h, read_extend]

private theorem inj_of_zero {M N : Type} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (f : M →ₗ[ℝ] N) (h : ∀ a, f a = 0 → a = 0) :
    Function.Injective f := by
  intro a b e
  apply sub_eq_zero.mp
  exact h _ (by rw [map_sub,e,sub_self])

theorem coords_injective (sp : Bool) (x : Fin n → W) :
    Function.Injective (coords sp x) := by
  refine inj_of_zero (M := gaugeCentral sp x × gaugeCentral sp x) (N := Neutral sp x → ℂ) (coords sp x) ?_
  rintro ⟨a,b⟩ hab
  have e : a.val.val + Complex.I • b.val.val = 0 :=
    ((allowed a).plus ((allowed b).scale Complex.I)).vanish
      (fun z => congrFun hab z)
  have h := congrArg Matrix.conjTranspose e
  simp only [conjTranspose_add,conjTranspose_smul,a.val.property.1,b.val.property.1,
    Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg,conjTranspose_zero] at h
  have hb : b.val.val = 0 := by
    have hs : (2:ℂ) • (Complex.I • b.val.val) = 0 := by
      rw [two_smul]
      calc
        _ = (a.val.val + Complex.I • b.val.val) + (-a.val.val + Complex.I • b.val.val) := by abel
        _ = 0 := by rw [e,h,zero_add]
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left (by norm_num))).resolve_left Complex.I_ne_zero
  rw [hb, smul_zero,add_zero] at e
  exact Prod.ext (Subtype.ext (Subtype.ext e)) (Subtype.ext (Subtype.ext hb))

end Central

private theorem dim_double (M : Type) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] :
    finrank ℝ (M × M) = finrank ℝ M + finrank ℝ M := finrank_prod

open Central in
theorem gaugeCentral_dim (sp : Bool) (x : Fin n → W) :
    finrank ℝ (gaugeCentral sp x) =
      Fintype.card {p : PairIndex sp n // signedAt x p.val.1 + signedAt x p.val.2 = 0} := by
  have h := (LinearEquiv.ofBijective (coords sp x)
    ⟨coords_injective sp x,coords_surjective sp x⟩).finrank_eq
  have e : finrank ℝ (gaugeCentral sp x × gaugeCentral sp x) =
      finrank ℝ (gaugeCentral sp x) + finrank ℝ (gaugeCentral sp x) := dim_double (gaugeCentral sp x)
  rw [e,finrank_pi_fintype] at h
  simp only [Complex.finrank_real_complex,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  change _ = Fintype.card (Neutral sp x)
  omega

theorem gauge_central_dim (x : Fin n → W) (K : Submodule ℝ (Gauge n sp))
    (hK : ∀ a, a ∈ K ↔ ∀ t : W, gaugeBr n sp (gaugeDiag n sp (fun i => ⟪x i,t⟫)) a = 0) :
    finrank ℝ K =
      Fintype.card {p : PairIndex sp n // signedAt x p.val.1 + signedAt x p.val.2 = 0} := by
  rw [show K = gaugeCentral sp x from Submodule.ext hK, gaugeCentral_dim]

end Torus.VI
