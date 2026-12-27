module

public import Torus.First.Model
public import Torus.First.Cyclic
public import Torus.GaugeCentral

@[expose] public section

/-! The first two tensor indices are interchangeable up to sign.
The third is distinguished. Varying all three in the complex moment
map gives two copies of the first contraction and one of the last. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate RealInnerProductSpace
namespace Torus.First
open VI
set_option maxHeartbeats 1200000

def firstPair (x : Cube) (a i : Slot) :=
  ∑ b, ∑ c, sign true b * sign true c * x a b c * x i (barIdx b) (barIdx c)

def lastPair (x : Cube) (a i : Slot) :=
  ∑ b, ∑ c, sign true b * sign true c * x b c a * x (barIdx b) (barIdx c) i

def moment (x : Cube) (a i : Slot) := 2 * firstPair x a i + lastPair x a i

theorem firstPair_symm (x : Cube) (a i : Slot) : firstPair x a i = firstPair x i a := by
  unfold firstPair
  refine Fintype.sum_equiv (barEquiv 2) _ _ fun b =>
    Fintype.sum_equiv (barEquiv 2) _ _ fun c => ?_
  simp only [barEquiv_apply,barIdx_barIdx,sign_bar,ite_true]
  ring

theorem lastPair_symm (x : Cube) (a i : Slot) : lastPair x a i = lastPair x i a :=
  firstPair_symm (fun a b c => x b c a) a i

theorem moment_symm (x : Cube) (a i : Slot) : moment x a i = moment x i a := by
  rw [moment,moment,firstPair_symm x a i,lastPair_symm x a i]

private theorem entry_conj (x : Scalars) (p q r : Slot) :
    conj (entry (jmap x) p q r) = sign true p * sign true q * sign true r *
      entry x (barIdx p) (barIdx q) (barIdx r) := by
  simp [jCube]

private theorem first_value (x : Scalars) (a : GaugeAlg) :
    (∑ p, ∑ q, ∑ r, (∑ i, a.val p i * entry x i q r) * conj (entry (jmap x) p q r)) =
      ∑ p, ∑ i, sign true p * a.val p i * firstPair (entry x) i (barIdx p) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [entry_conj, firstPair, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (f := fun r i => a.val p i * entry x i _ r * _)]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem second_value (x : Scalars) (a : GaugeAlg) :
    (∑ p, ∑ q, ∑ r, (∑ i, a.val q i * entry x p i r) * conj (entry (jmap x) p q r)) =
      ∑ p, ∑ i, sign true p * a.val p i * firstPair (entry x) i (barIdx p) := by
  rw [← first_value, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  simp only [(trace_free x).1 q _ r,(trace_free (jmap x)).1 q p r,
    mul_neg,Finset.sum_neg_distrib,map_neg,neg_mul,neg_neg]

private theorem last_value (x : Scalars) (a : GaugeAlg) :
    (∑ p, ∑ q, ∑ r, (∑ i, a.val r i * entry x p q i) * conj (entry (jmap x) p q r)) =
      ∑ p, ∑ i, sign true p * a.val p i * lastPair (entry x) i (barIdx p) := by
  simp_rw [Finset.sum_comm (f := fun q r => (∑ i, a.val r i * entry x _ q i) * _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [entry_conj, lastPair, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (f := fun r i => a.val p i * entry x _ r i * _)]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem moment_expansion (x : Scalars) (a : GaugeAlg) :
    inner ℂ (jmap x) (gaugeAct a x) =
      ∑ p, ∑ i, sign true p * a.val p i * moment (entry x) i (barIdx p) := by
  rw [inner_entries, entry_act]
  simp only [onThree, add_mul, Finset.sum_add_distrib, first_value, second_value, last_value]
  simp only [moment, two_mul, mul_add, Finset.sum_add_distrib]

private theorem detect (F : Slot → Slot → ℂ) (hs : ∀ i j, F i j = F j i)
    (h : ∀ a : GaugeAlg, (∑ p, ∑ q, sign true p * a.val p q * F q (barIdx p)) = 0) :
    ∀ i j, F i j = 0 := by
  let M : Mat 2 := Matrix.of fun p q => sign true p * conj (F q (barIdx p))
  have hm : Central.Allowed true (fun _ => (0:ℝ)) M := by
    constructor
    · intro p q
      simp only [M,Matrix.of_apply,barIdx_barIdx,Central.twist,sign_bar,ite_true]
      rw [hs (barIdx p) q]
      linear_combination - sign true p * conj (F q (barIdx p)) * sign_mul_sign true q
    · intro p q
      simp [signedAt]
  obtain ⟨a,b,hab⟩ := hm.split
  have test : (∑ p, ∑ q, sign true p * M p q * F q (barIdx p)) = 0 := by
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

def FTerms (x : Scalars) := ∀ p q, moment (entry x) p q = 0
def DTerms (x : Scalars) := ∀ a : GaugeAlg, (inner ℂ x (gaugeAct a x)).im = 0

theorem fterms_iff (x : Scalars) :
    FTerms x ↔ ∀ a : GaugeAlg, inner ℂ (jmap x) (gaugeAct a x) = 0 := by
  simp_rw [moment_expansion]
  exact ⟨fun h a => by simp [show ∀ p q, moment (entry x) p q = 0 from h],
    detect _ (moment_symm _)⟩

private theorem inner_imul (x y : Scalars) : ⟪imul x,y⟫ = (inner ℂ x y).im := by
  rw [real_inner_eq_re_inner ℂ,imul_apply,inner_smul_left x y Complex.I,Complex.conj_I,neg_mul]
  change (-(Complex.I * inner ℂ x y)).re = _
  simp

theorem flat_iff (x : Scalars) : FTerms x ∧ DTerms x ↔ model.ZeroMoment x := by
  rw [fterms_iff]
  constructor
  · rintro ⟨hf,hd⟩ i a
    change ⟪rotations i x,gaugeAct a x⟫ = 0
    fin_cases i
    · exact (inner_imul _ _).trans (hd a)
    · change (inner ℂ (jmap x) (gaugeAct a x)).re = 0
      rw [hf]; rfl
    · change ⟪imul (jmap x),gaugeAct a x⟫ = 0
      rw [inner_imul,hf]; rfl
  · intro h
    constructor
    · intro a
      apply Complex.ext
      · exact h 1 a
      · rw [← inner_imul]; exact h 2 a
    · intro a; rw [← inner_imul]; exact h 0 a

end Torus.First
