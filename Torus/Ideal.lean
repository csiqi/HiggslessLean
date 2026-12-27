module

public import Torus.Presentation
public import Torus.Nilpotent

@[expose] public section

/-! Equations for the holomorphic zero locus. The linear equations cut
out the space of fields inside a redundant set of complex coordinates.
The remaining generators are the quadratic moment maps themselves. -/
noncomputable section
open MvPolynomial
open scoped RealInnerProductSpace
namespace Torus.Action

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (A : Action G V) {σ : Type} [Fintype σ]

set_option maxHeartbeats 900000

def complexPair (a : G) (x y : V) : ℂ :=
  ↑⟪A.R 1 x,A.ρ a y⟫ + Complex.I * ↑⟪A.R 2 x,A.ρ a y⟫

theorem pair_swap (a : G) (x y : V) : A.complexPair a x y = A.complexPair a y x := by
  have e (i : Fin 3) : ⟪A.R i x,A.ρ a y⟫ = ⟪A.R i y,A.ρ a x⟫ := by
    rw [A.skewR,← A.comm,← A.skew,real_inner_comm]
  rw [complexPair,complexPair,e 1,e 2]

theorem pair_I (a : G) (x y : V) :
    A.complexPair a (A.R 0 x) y = Complex.I * A.complexPair a x y := by
  have e : A.R 2 (A.R 0 x) = A.R 1 x := by
    rw [A.anti 2 0 (by decide),← A.ij,A.square,neg_neg]
  rw [complexPair,A.anti 1 0 (by decide),A.ij,e,inner_neg_left,Complex.ofReal_neg,
      complexPair,mul_add,← mul_assoc,Complex.I_mul_I]
  ring

theorem hol_iff (x : V) : A.holZero x ↔ ∀ a, A.complexPair a x x = 0 := by
  constructor
  · exact fun h a => by simp [complexPair,h.1 a,h.2 a]
  · intro h
    exact ⟨fun a => by simpa [complexPair] using congrArg Complex.re (h a),
           fun a => by simpa [complexPair] using congrArg Complex.im (h a)⟩

theorem linear_eval (v : σ → V) (z : σ → ℂ) (f : V →ₗ[ℝ] ℂ)
    (hf : ∀ x, f (A.R 0 x) = Complex.I * f x) :
    f (A.evaluate v z) = ∑ i, z i * f (v i) := by
  rw [evaluate,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add,map_smul,map_smul,hf,Complex.real_smul,Complex.real_smul,← mul_assoc,
    ← add_mul,Complex.re_add_im]

theorem pair_eval (a : G) (v : σ → V) (z : σ → ℂ) (y : V) :
    A.complexPair a (A.evaluate v z) y = ∑ i, z i * A.complexPair a (v i) y := by
  let f : V →ₗ[ℝ] ℂ :=
    { toFun := fun x => A.complexPair a x y
      map_add' := by intros; simp only [complexPair,map_add,inner_add_left,Complex.ofReal_add]; ring
      map_smul' := by
        intro r x
        simp [complexPair,real_inner_smul_left,Complex.real_smul]
        ring }
  exact A.linear_eval v z f (fun x => A.pair_I a x y)

namespace Presentation
variable {A} (P : A.Presentation σ)

def linearEq (i : σ) : MvPolynomial σ ℂ :=
  (∑ j, X j * C (P.c.coord i (P.v j))) - X i

def quadEq (a : G) : MvPolynomial σ ℂ :=
  ∑ i, X i * ∑ j, X j * C (A.complexPair a (P.v j) (P.v i))

def ideal : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span (Set.range P.linearEq ∪ Set.range P.quadEq)

theorem eval_linear (z : σ → ℂ) (i : σ) :
    eval z (P.linearEq i) = P.c.point (A.evaluate P.v z) i - z i := by
  have h := A.linear_eval P.v z (P.c.coord i).toLinearMap (P.c.complex i)
  simp only [ContinuousLinearMap.coe_coe] at h
  simp [linearEq,Coordinates.point,h]

theorem eval_quad (z : σ → ℂ) (a : G) :
    eval z (P.quadEq a) = A.complexPair a (A.evaluate P.v z) (A.evaluate P.v z) := by
  rw [A.pair_eval]
  simp only [quadEq,map_sum,map_mul,eval_X,eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.pair_swap a (P.v i),A.pair_eval]

theorem zeros (z : σ → ℂ) :
    (∀ p ∈ P.ideal, eval z p = 0) ↔ ∃ x, A.holZero x ∧ P.c.point x = z := by
  constructor
  · intro h
    refine ⟨A.evaluate P.v z,(A.hol_iff _).mpr (fun a => ?_),funext fun i => ?_⟩
    · rw [← P.eval_quad]
      exact h _ (Ideal.subset_span (Or.inr ⟨a,rfl⟩))
    · apply sub_eq_zero.mp
      rw [← P.eval_linear]
      exact h _ (Ideal.subset_span (Or.inl ⟨i,rfl⟩))
  · rintro ⟨x,hx,rfl⟩
    change P.ideal ≤ RingHom.ker (eval (P.c.point x))
    apply Ideal.span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨a,rfl⟩)
    · change eval (P.c.point x) (P.linearEq i) = 0
      rw [P.eval_linear,P.left_inv,sub_self]
    · change eval (P.c.point x) (P.quadEq a) = 0
      rw [P.eval_quad,P.left_inv]
      exact (A.hol_iff x).mp hx a

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]

theorem nilpotent (h : A.Higgsless) (p : MvPolynomial σ ℂ)
    (h0 : P.c.value (RingHom.id ℂ) p 0 = 0)
    (hi : ∀ x, A.holZero x → ∀ a, (P.c.jet (RingHom.id ℂ) p x (A.ρ a x)).snd = 0) :
    IsNilpotent (Ideal.Quotient.mk P.ideal p) :=
  P.c.invariant_nilpotent h P.ideal (fun z => (P.zeros z).mp) p h0 hi

end Presentation
end Torus.Action
