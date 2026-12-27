module

public import Torus.Base

@[expose] public section

/-! Infinitesimal actions on two and three tensor factors. -/
noncomputable section
open scoped ComplexConjugate
namespace Torus.VI
variable {P S : Type} [Fintype P] [Fintype S]
set_option maxHeartbeats 1200000

def onTwo (a : Matrix P P ℂ) (b : Matrix S S ℂ) (x : P → S → ℂ) (p : P) (q : S) :=
  (∑ i, a p i * x i q) + ∑ j, b q j * x p j

def onThree (a : Matrix P P ℂ) (x : P → P → P → ℂ) (p q r : P) :=
  (∑ i, a p i * x i q r) + (∑ i, a q i * x p i r) + ∑ i, a r i * x p q i

private theorem double (a b : Matrix P P ℂ) (p : P) (f : P → ℂ) :
    ∑ j, (a * b) p j * f j = ∑ i, ∑ j, a p i * (b i j * f j) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem cross_term (a : Matrix P P ℂ) (b : Matrix S S ℂ)
    (p : P) (q : S) (f : P → S → ℂ) :
    ∑ i, ∑ j, a p i * (b q j * f i j) = ∑ j, ∑ i, b q j * (a p i * f i j) := by
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem two_rep (a c : Matrix P P ℂ) (b d : Matrix S S ℂ)
    (x : P → S → ℂ) (p : P) (q : S) :
    onTwo (a*c-c*a) (b*d-d*b) x p q =
      onTwo a b (onTwo c d x) p q - onTwo c d (onTwo a b x) p q := by
  simp only [onTwo, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, double,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [cross_term a d p q x, cross_term c b p q x]
  ring

theorem three_rep (a b : Matrix P P ℂ) (x : P → P → P → ℂ) (p q r : P) :
    onThree (a*b-b*a) x p q r =
      onThree a (onThree b x) p q r - onThree b (onThree a x) p q r := by
  simp only [onThree, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, double,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [cross_term a b p q (fun i j => x i j r), cross_term b a p q (fun i j => x i j r),
      cross_term a b p r (fun i j => x i q j), cross_term b a p r (fun i j => x i q j),
      cross_term a b q r (x p), cross_term b a q r (x p)]
  ring

theorem skew_one (a : Matrix P P ℂ) (ha : ∀ i j, conj (a j i) = -a i j) (x y : P → ℂ) :
    ∑ p, y p * conj (∑ i, a p i * x i) = -(∑ p, (∑ i, a p i * y i) * conj (x p)) := by
  simp only [map_sum, map_mul, ha, Finset.mul_sum, Finset.sum_mul, neg_mul, mul_neg,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

theorem two_skew (a : Matrix P P ℂ) (b : Matrix S S ℂ)
    (ha : ∀ i j, conj (a j i) = -a i j) (hb : ∀ i j, conj (b j i) = -b i j)
    (x y : P → S → ℂ) :
    ∑ p, ∑ q, y p q * conj (onTwo a b x p q) =
      -(∑ p, ∑ q, onTwo a b y p q * conj (x p q)) := by
  simp only [onTwo,map_add,mul_add,add_mul,Finset.sum_add_distrib]
  have h (q : S) := skew_one a ha (fun i => x i q) (fun i => y i q)
  rw [Finset.sum_comm (f := fun p q => y p q * conj (∑ i, a p i * x i q)),
    Finset.sum_comm (f := fun p q => (∑ i, a p i * y i q) * conj (x p q))]
  simp only [h, skew_one b hb, Finset.sum_neg_distrib, neg_add]

theorem three_skew (a : Matrix P P ℂ) (ha : ∀ i j, conj (a j i) = -a i j)
    (x y : P → P → P → ℂ) :
    ∑ p, ∑ q, ∑ r, y p q r * conj (onThree a x p q r) =
      -(∑ p, ∑ q, ∑ r, onThree a y p q r * conj (x p q r)) := by
  have h (r : P) := two_skew a a ha ha (fun i j => x i j r) (fun i j => y i j r)
  have shift (f : P → P → P → ℂ) : ∑ p, ∑ q, ∑ r, f p q r = ∑ r, ∑ p, ∑ q, f p q r := by
    simp_rw [Finset.sum_comm (f := fun q r => f _ q r)]
    rw [Finset.sum_comm]
  have e (x : P → P → P → ℂ) (p q r : P) :
      onThree a x p q r = onTwo a a (fun i j => x i j r) p q + ∑ i, a r i * x p q i := rfl
  simp only [e,map_add,mul_add,add_mul,Finset.sum_add_distrib]
  rw [shift (fun p q r => y p q r * conj (onTwo a a (fun i j => x i j r) p q)),
      shift (fun p q r => onTwo a a (fun i j => y i j r) p q * conj (x p q r))]
  simp only [h, skew_one a ha, Finset.sum_neg_distrib, neg_add]

end Torus.VI
