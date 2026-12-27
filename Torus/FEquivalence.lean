module

public import Torus.FTerms
public import Torus.GaugeCentral

@[expose] public section

/-! Testing the holomorphic moment map on the compact algebra detects
every entry of both F-terms. We complexify the test matrices and use
the conjugate of the tensor itself to get a sum of squares. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate
namespace Torus.VI
open Central

set_option maxHeartbeats 1000000

theorem soTerm_swap (x : Matter) (i j : S) : soTerm x i j = -soTerm x j i := by
  unfold soTerm
  rw [← (barEquiv 4).sum_comp (fun p => sign true p * Q x p i * Q x (barIdx p) j),
      ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [barEquiv_apply,barIdx_barIdx,sign_bar]
  simp only [ite_true]
  ring

theorem spTerm_swap (x : Matter) (p q : P) : spTerm x p q = spTerm x q p := by
  unfold spTerm
  congr 1
  · rw [← (barEquiv 3).sum_comp (fun i => Q x p i * Q x q (barIdx i))]
    simp [mul_comm]
  · congr 1
    rw [← (barEquiv 4).sum_comp (fun i => ∑ j,
      sign true i * sign true j * Phi x p i j * Phi x q (barIdx i) (barIdx j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (barEquiv 4).sum_comp (fun j => sign true (barEquiv 4 i) * sign true j *
      Phi x p (barEquiv 4 i) j * Phi x q (barIdx (barEquiv 4 i)) (barIdx j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [barEquiv_apply,barIdx_barIdx,sign_bar,ite_true]
    ring

private theorem detect {n : ℕ} (sp : Bool) (F : I n → I n → ℂ)
    (hs : ∀ i j, F i j = if sp then F j i else - F j i)
    (h : ∀ a : Gauge n sp, (∑ p, ∑ q, sign sp p * a.val p q * F q (barIdx p)) = 0) :
    ∀ i j, F i j = 0 := by
  let M : Mat n := Matrix.of fun p q => sign sp p * conj (F q (barIdx p))
  have hm : Allowed sp (fun _ => (0:ℝ)) M := by
    constructor
    · intro p q
      simp only [M,Matrix.of_apply,barIdx_barIdx,twist,sign_bar]
      rw [hs (barIdx p) q]
      cases sp <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg]
      · linear_combination - sign false p * conj (F q (barIdx p)) * sign_mul_sign false q
      · linear_combination - sign true p * conj (F q (barIdx p)) * sign_mul_sign true q
    · intro p q
      simp [signedAt]
  obtain ⟨a,b,hab⟩ := hm.split
  have test : (∑ p, ∑ q, sign sp p * M p q * F q (barIdx p)) = 0 := by
    rw [hab]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,add_mul,
      Finset.sum_add_distrib,h a.val,zero_add]
    have h' := congrArg (Complex.I * ·) (h b.val)
    simp only [mul_zero,Finset.mul_sum] at h'
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h'
  have normZero : (∑ p, ∑ q, ‖F q (barIdx p)‖ ^ 2) = 0 := by
    have h' := congrArg Complex.re test
    simp only [M,Matrix.of_apply,← mul_assoc,sign_mul_sign,one_mul,Complex.re_sum,Complex.zero_re] at h'
    simp_rw [mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h'
    exact h'
  intro i j
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp normZero
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (hz (barIdx j) (Finset.mem_univ _)) i (Finset.mem_univ _)
  simpa using hij

theorem fterms_iff (x : Matter) :
    FTerms x ↔ ∀ a, inner ℂ (J x) (act a x) = 0 := by
  refine ⟨FTerms.vanish,fun h => ⟨?_,?_⟩⟩
  · apply detect false (soTerm x) (soTerm_swap x)
    intro a
    have ha := h (WithLp.toLp 2 (0,a))
    rw [holomorphic_moment] at ha
    simpa [sign] using ha
  · apply detect true (spTerm x) (spTerm_swap x)
    intro a
    have ha := h (WithLp.toLp 2 (a,0))
    rw [holomorphic_moment] at ha
    simpa using ha

end Torus.VI
