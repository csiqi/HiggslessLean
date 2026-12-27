module

public import Torus.Quaternionic

@[expose] public section

/-! In the basis of opposite charges the orthogonal form pairs i with
barIdx i. The three equal terms in the variation of the ordered tensor
give the factor of three in the symplectic moment map. -/
noncomputable section
open scoped Matrix.Norms.Frobenius ComplexConjugate
namespace Torus.VI

set_option maxHeartbeats 1000000

def soTerm (x : Matter) (i j : S) :=
  ∑ p, sign true p * Q x p i * Q x (barIdx p) j

def spTerm (x : Matter) (p q : P) :=
  (∑ i, Q x p i * Q x q (barIdx i)) +
  3 * ∑ i, ∑ j, sign true i * sign true j * Phi x p i j * Phi x q (barIdx i) (barIdx j)

def FTerms (x : Matter) : Prop :=
  (∀ i j, soTerm x i j = 0) ∧ (∀ p q, spTerm x p q = 0)

private theorem q_conj (x : Matter) (p : P) (q : S) :
    conj (Q (J x) p q) = sign true p * Q x (barIdx p) (barIdx q) := by
  simp [Q, J_entry, phase, rev]

private theorem phi_conj (x : Matter) (p q r : P) :
    conj (Phi (J x) p q r) = sign true p * sign true q * sign true r *
      Phi x (barIdx p) (barIdx q) (barIdx r) := by
  simp [Phi, J_entry, phase, rev]

private theorem two_inner (x : Matter) (a : GroupAlg) :
    (∑ p, ∑ q, Q (act a x) p q * conj (Q (J x) p q)) =
      (∑ p, ∑ i, sign true p * a.fst.val p i * ∑ q, Q x i q * Q x (barIdx p) (barIdx q)) +
      ∑ q, ∑ j, a.snd.val q j * soTerm x j (barIdx q) := by
  simp only [Q_act, onTwo, add_mul, Finset.sum_add_distrib, q_conj]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum, soTerm]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem triple_swap (x : Matter) (a : Mat 4) :
    (∑ p, ∑ q, ∑ r, onThree a (Phi x) p q r * conj (Phi (J x) p q r)) =
    3 * ∑ p, ∑ q, ∑ r, (∑ i, a p i * Phi x i q r) * conj (Phi (J x) p q r) := by
  have hx := (primitive_phi x).1
  have hy := (primitive_phi (J x)).1
  have h2 :
      (∑ p, ∑ q, ∑ r, (∑ i, a q i * Phi x p i r) * conj (Phi (J x) p q r)) =
      ∑ p, ∑ q, ∑ r, (∑ i, a p i * Phi x i q r) * conj (Phi (J x) p q r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    simp only [hx.1 q _ r, hy.1 q p r, mul_neg, Finset.sum_neg_distrib, map_neg, neg_mul, neg_neg]
  have h3 :
      (∑ p, ∑ q, ∑ r, (∑ i, a r i * Phi x p q i) * conj (Phi (J x) p q r)) =
      ∑ p, ∑ q, ∑ r, (∑ i, a q i * Phi x p i r) * conj (Phi (J x) p q r) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [hx.2 p r _, hy.2 p r q, mul_neg, Finset.sum_neg_distrib, map_neg, neg_mul, neg_neg]
  simp only [onThree, add_mul, Finset.sum_add_distrib, h3,h2]
  ring

private theorem three_inner (x : Matter) (a : GroupAlg) :
    (∑ p, ∑ q, ∑ r, Phi (act a x) p q r * conj (Phi (J x) p q r)) =
      ∑ p, ∑ i, sign true p * a.fst.val p i *
      (3 * ∑ q, ∑ r, sign true q * sign true r * Phi x i q r *
        Phi x (barIdx p) (barIdx q) (barIdx r)) := by
  rw [Phi_act, triple_swap]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [phi_conj, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (f := fun q i => 3 * (a.fst.val p i * Phi x i _ q * _))]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem holomorphic_moment (x : Matter) (a : GroupAlg) :
    inner ℂ (J x) (act a x) =
      (∑ p, ∑ i, sign true p * a.fst.val p i * spTerm x i (barIdx p)) +
      ∑ q, ∑ j, a.snd.val q j * soTerm x j (barIdx q) := by
  rw [fields_inner, two_inner, three_inner]
  simp only [spTerm, mul_add, Finset.sum_add_distrib]
  ring

theorem FTerms.vanish {x : Matter} (h : FTerms x) (a : GroupAlg) :
    inner ℂ (J x) (act a x) = 0 := by
  rw [holomorphic_moment]
  simp [h.1,h.2]

end Torus.VI
