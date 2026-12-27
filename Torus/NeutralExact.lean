module

public import Torus.Vacuum

@[expose] public section

/-! The contraction splits in each charge sector. A neutral alternating
form has neutral trace, since contracting a pair removes opposite charges. -/
noncomputable section
open Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.VI

set_option maxHeartbeats 1000000

variable {W : Type} [AddCommGroup W] [LinearOrder W] (x : Fin 4 → W) (y : Fin 3 → W)
  (K : Submodule ℝ Matter)

private theorem neutral_triples {f : Three} (hf : Alt f)
    (h : ∀ p q r, (p,q,r) ∈ triples (slots 4) →
      signedAt x p + signedAt x q + signedAt x r ≠ 0 → f p q r = 0)
    (p q r : P) (hn : signedAt x p + signedAt x q + signedAt x r ≠ 0) : f p q r = 0 := by
  let g : Three := fun i j k =>
    if signedAt x i + signedAt x j + signedAt x k = 0 then 0 else f i j k
  have hg : Alt g := by
    constructor
    · intro i j k
      unfold g
      rw [add_comm (signedAt x j) (signedAt x i), hf.1 i j k]
      split <;> simp
    · intro i j k
      unfold g
      rw [add_right_comm (signedAt x i) (signedAt x k), hf.2 i j k]
      split <;> simp
  have e : g = 0 := by
    apply hg.zero_of_triples
    intro i j k ht
    unfold g
    split
    · rfl
    · exact h _ _ _ ht ‹_›
  have hk := congrFun (congrFun (congrFun e p) q) r
  simpa [g, hn] using hk

theorem includeTrace_surjective
    (hk : ∀ z, (∀ i j, signedAt x i + signedAt y j ≠ 0 → Q z i j = 0) →
       (∀ i j k, signedAt x i + signedAt x j + signedAt x k ≠ 0 → Phi z i j k = 0) → z ∈ K) :
    Function.Surjective (includeTrace x y K) := by
  rintro ⟨q,f⟩
  let q' : P × S → ℂ := fun t =>
    if h : signedAt x t.1 + signedAt y t.2 = 0 then q ⟨t,h⟩ else 0
  let f' : TripleSlot → ℂ := fun t =>
    if h : signedAt x t.val.1 + signedAt x t.val.2.1 + signedAt x t.val.2.2 = 0 then
      f ⟨t.val,t.property,h⟩ else 0
  obtain ⟨⟨z,v⟩,e⟩ := restore_surjective (q',f')
  have eq (p : P) (i : S) : Q z p i = q' (p,i) := congrFun (congrArg Prod.fst e) (p,i)
  have ef (t : TripleSlot) :
      (Phi z + tracePart v) t.val.1 t.val.2.1 t.val.2.2 = f' t :=
    congrFun (congrArg Prod.snd e) t
  have hf : ∀ i j k, signedAt x i + signedAt x j + signedAt x k ≠ 0 →
      (Phi z + tracePart v) i j k = 0 := by
    refine neutral_triples x ((primitive_phi z).1.add (trace_alt v)) ?_
    intro i j k ht hn
    exact (ef ⟨(i,j,k),ht⟩).trans (dite_eq_right hn)
  let w : NOne x → ℂ := fun i => v i.val
  have ew : extend x w = v := by
    funext k
    by_cases h : signedAt x k = 0
    · exact extend_at x w ⟨k,h⟩
    have hc : contract (Phi z + tracePart v) k = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hf i (barIdx i) k (by simpa using h),mul_zero]
    have hs : contract (Phi z + tracePart v) k = contract (Phi z) k + contract (tracePart v) k :=
      by simp [contract,mul_add,Finset.sum_add_distrib]
    rw [hs,(primitive_phi z).2,zero_add,contract_trace] at hc
    simp [extend,h,(mul_eq_zero.mp hc).resolve_left (by norm_num)]
  have hz : z ∈ K := by
    apply hk z
    · intro i j hn
      exact (eq i j).trans (dite_eq_right hn)
    · intro i j k hn
      have h := hf i j k hn
      rw [← ew, Pi.add_apply, Pi.add_apply, Pi.add_apply, trace_neutral x w hn,add_zero] at h
      exact h
  refine ⟨(⟨z,hz⟩,w),Prod.ext ?_ ?_⟩
  · funext t
    exact (eq t.val.1 t.val.2).trans (dite_eq_left t.property)
  · funext t
    change (Phi z + tracePart (extend x w)) t.val.1 t.val.2.1 t.val.2.2 = f t
    rw [ew]
    exact (ef ⟨t.val,t.property.1⟩).trans (dite_eq_left t.property.2)

theorem fixed_exact
    (hk : ∀ z, z ∈ K ↔ (∀ i j, signedAt x i + signedAt y j ≠ 0 → Q z i j = 0) ∧
      (∀ i j k, signedAt x i + signedAt x j + signedAt x k ≠ 0 → Phi z i j k = 0)) :
    (finrank ℝ K : ℤ) = 2 * (freq (wedge3 (signed (List.ofFn x))) 0 -
      freq (signed (List.ofFn x)) 0 +
      freq (tensor (signed (List.ofFn x)) (signed (List.ofFn y))) 0) := by
  have h := (LinearEquiv.ofBijective (includeTrace x y K)
    ⟨includeTrace_injective x y K (fun z h => ((hk z).mp h).1)
      (fun z h => ((hk z).mp h).2),
      includeTrace_surjective x y K (fun z h g => (hk z).mpr ⟨h,g⟩)⟩).finrank_eq
  rw [finrank_prod,finrank_prod,finrank_real_of_complex (NOne x → ℂ),
    finrank_real_of_complex (NTwo x y → ℂ),finrank_real_of_complex (NThree x → ℂ),
    finrank_pi,finrank_pi,finrank_pi] at h
  rw [wedge3_card,signed_card,tensor_card]
  change (finrank ℝ K : ℤ) = 2 * ((Fintype.card (NThree x) : ℤ) - Fintype.card (NOne x)
    + Fintype.card (NTwo x y))
  omega

section Weights
attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

variable {U : Submodule ℝ GroupAlg}

theorem model_fixed_exact (hu : U ≤ H) [LinearOrder U] :
    (finrank ℝ (model.fixed U) : ℤ) =
      2 * (freq (wedge3 (signed (List.ofFn (xCharge U)))) 0 -
        freq (signed (List.ofFn (xCharge U))) 0 +
        freq (tensor (signed (List.ofFn (xCharge U))) (signed (List.ofFn (yCharge U)))) 0) := by
  apply fixed_exact
  intro z
  refine ⟨fun h => ⟨fixed_Q hu z h, fixed_phi hu z h⟩, ?_⟩
  rintro ⟨hq,hf⟩ t ht
  let u : U := ⟨t,ht⟩
  change act u.val z = 0
  apply matter_ext
  · intro i j
    rw [diag_Q hu]
    by_cases h : signedAt (xCharge U) i + signedAt (yCharge U) j = 0
    · simp only [h,inner_zero_left, Complex.ofReal_zero,mul_zero,zero_mul]
      rfl
    · rw [hq _ _ h,mul_zero]; rfl
  · intro i j k
    rw [diag_phi hu]
    by_cases h : signedAt (xCharge U) i + signedAt (xCharge U) j + signedAt (xCharge U) k = 0
    · simp only [h,inner_zero_left, Complex.ofReal_zero,mul_zero,zero_mul]
      rfl
    · rw [hf _ _ _ h,mul_zero]; rfl

end Weights
end Torus.VI
