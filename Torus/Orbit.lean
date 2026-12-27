module

public import Torus.Flow
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! If every solution of the three real moment maps vanishes, where
can the solutions of the holomorphic equations go? We minimize the norm
in the closure of the set reached by exponentiating imaginary generators. -/
noncomputable section
open Module LinearMap
open scoped RealInnerProductSpace
namespace Torus.Action
open Flow
variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (A : Action G V)

def holZero (x : V) : Prop :=
  (∀ a, ⟪A.R 1 x,A.ρ a x⟫ = 0) ∧ (∀ a, ⟪A.R 2 x,A.ρ a x⟫ = 0)

/-- The exponential of t I ρ(a), for real t and a compact generator a. -/
def imag (a : G) (t : ℝ) := rotate ((A.R 0).comp (A.ρ a)) t

@[simp] theorem imag_zero (a : G) (x : V) : A.imag a 0 x = x := rotate_zero _ x

theorem imag_deriv (a : G) (x : V) (t : ℝ) :
    HasDerivAt (fun s => A.imag a s x) (A.R 0 (A.ρ a (A.imag a t x))) t := ode _ _ _

namespace Orbit

/-- If the field flows by Iρ(a), evolve the two test generators by the
adjoint action so the sum of the two pairings stays constant. -/
def tests (a : G) : WithLp 2 (G × G) →ₗ[ℝ] WithLp 2 (G × G) where
  toFun y := WithLp.toLp 2 (A.br a y.snd,-A.br a y.fst)
  map_add' := by intros; simp only [WithLp.add_snd,WithLp.add_fst,map_add,neg_add]; rfl
  map_smul' := by intros; simp; rw [← smul_neg]; rfl

theorem cancel (a u v : G) (y : V) :
    (⟪A.R 1 y,A.ρ (A.br a v) y + A.ρ u (A.R 0 (A.ρ a y))⟫ +
      ⟪A.R 1 (A.R 0 (A.ρ a y)),A.ρ u y⟫) +
    (⟪A.R 2 y,A.ρ (-A.br a u) y + A.ρ v (A.R 0 (A.ρ a y))⟫ +
      ⟪A.R 2 (A.R 0 (A.ρ a y)),A.ρ v y⟫) = 0 := by
  have h1 (z : V) : A.R 1 (A.R 0 z) = - A.R 2 z := by
    rw [A.anti 1 0 (by decide), A.ij]
  have h2 (z : V) : A.R 0 (A.R 2 z) = - A.R 1 z := by rw [← A.ij,A.square]
  have h3 (z : V) : A.R 2 (A.R 0 z) = A.R 1 z := by
    rw [A.anti 2 0 (by decide), h2,neg_neg]
  rw [h1,h3,map_neg,LinearMap.neg_apply, A.comm u 0, A.comm v 0, A.rep,A.rep,
      inner_add_right,inner_add_right,inner_sub_right,inner_neg_right,inner_sub_right,
      inner_neg_left,← neg_eq_iff_eq_neg.mpr (A.skewR 0 (A.R 1 y) (A.ρ u (A.ρ a y)))]
  simp only [A.ij]
  have k1 := A.skewR 0 (A.R 2 y) (A.ρ v (A.ρ a y))
  have k2 := A.skew a (A.R 2 y) (A.ρ u y)
  have k3 := A.skew a (A.R 1 y) (A.ρ v y)
  rw [h2,inner_neg_left] at k1
  rw [A.comm] at k2 k3
  linarith

theorem test_deriv (a : G) (x : V) {u v : ℝ → G} {s : ℝ}
    (hu : HasDerivAt u (A.br a (v s)) s) (hv : HasDerivAt v (-A.br a (u s)) s) :
    HasDerivAt (fun t =>
      ⟪A.R 1 (A.imag a t x),A.ρ (u t) (A.imag a t x)⟫ +
      ⟪A.R 2 (A.imag a t x),A.ρ (v t) (A.imag a t x)⟫) 0 s := by
  have h := A.imag_deriv a x s
  have h₁ := ((toContinuousLinearMap (A.R 1)).hasFDerivAt.comp_hasDerivAt s h).inner ℝ
    (((bilinear A.ρ).hasFDerivAt.comp_hasDerivAt s hu).clm_apply h)
  have h₂ := ((toContinuousLinearMap (A.R 2)).hasFDerivAt.comp_hasDerivAt s h).inner ℝ
    (((bilinear A.ρ).hasFDerivAt.comp_hasDerivAt s hv).clm_apply h)
  rw [← cancel A a (u s) (v s) (A.imag a s x)]
  exact h₁.add h₂

theorem conserve_pair (a : G) (t : ℝ) {x : V} (hx : A.holZero x) (b c : G) :
    ⟪A.R 1 (A.imag a t x),A.ρ b (A.imag a t x)⟫ +
    ⟪A.R 2 (A.imag a t x),A.ρ c (A.imag a t x)⟫ = 0 := by
  let z : WithLp 2 (G × G) := WithLp.toLp 2 (b,c)
  let w := fun s => rotate (tests A a) (s-t) z
  have hw (s : ℝ) : HasDerivAt w (tests A a (w s)) s := by
    have h := (ode (tests A a) z (s-t)).scomp s ((hasDerivAt_id' s).sub_const t)
    rw [one_smul] at h
    exact h
  let u := fun s => (w s).fst
  let v := fun s => (w s).snd
  have hu (s : ℝ) : HasDerivAt u (A.br a (v s)) s :=
    (WithLp.fstL 2 ℝ G G).hasFDerivAt.comp_hasDerivAt s (hw s)
  have hv (s : ℝ) : HasDerivAt v (-A.br a (u s)) s :=
    (WithLp.sndL 2 ℝ G G).hasFDerivAt.comp_hasDerivAt s (hw s)
  have h (s : ℝ) := test_deriv A a x (hu s) (hv s)
  have e := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  have e₁ : u t = b := by simp [u,w,z]
  have e₂ : v t = c := by simp [v,w,z]
  rwa [e₁,e₂,imag_zero,hx.1,hx.2,zero_add] at e

end Orbit

theorem holZero_imag {x : V} (hx : A.holZero x) (a : G) (t : ℝ) :
    A.holZero (A.imag a t x) := by
  constructor
  · intro b
    simpa using Orbit.conserve_pair A a t hx b 0
  · intro b
    simpa using Orbit.conserve_pair A a t hx 0 b

/-- Finite products of exp(t I ρ(a)). -/
def imagOrbit (x : V) : Set V :=
  {y | Relation.ReflTransGen (fun u v => ∃ (a : G) (t : ℝ), v = A.imag a t u) x y}

theorem imagOrbit_induction {x : V} {P : V → Prop} (hx : P x)
    (h : ∀ y, P y → ∀ a t, P (A.imag a t y)) :
    ∀ y ∈ A.imagOrbit x, P y := by
  intro y hy
  unfold imagOrbit at hy
  simp only [Set.mem_ofPred_eq] at hy
  induction hy with
  | refl => exact hx
  | tail _ step ih =>
    obtain ⟨a,t,rfl⟩ := step
    exact h _ ih _ _

theorem holZero_closed : IsClosed {x | A.holZero x} := by
  simp only [holZero,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  all_goals
    refine isClosed_iInter fun a => isClosed_eq ?_ continuous_const
    exact (LinearMap.continuous_of_finiteDimensional _).inner
      (LinearMap.continuous_of_finiteDimensional _)

theorem holZero_closure {x y : V} (hx : A.holZero x) (hy : y ∈ closure (A.imagOrbit x)) :
    A.holZero y :=
  closure_minimal (show A.imagOrbit x ⊆ {u | A.holZero u} from
    fun u hu => A.imagOrbit_induction hx (fun _ h => A.holZero_imag h) u hu)
    A.holZero_closed hy

theorem closure_imag (x : V) (a : G) (t : ℝ) :
    Set.MapsTo (A.imag a t) (closure (A.imagOrbit x)) (closure (A.imagOrbit x)) := by
  have h : Set.MapsTo (A.imag a t) (A.imagOrbit x) (A.imagOrbit x) :=
    fun _ hu => Relation.ReflTransGen.tail hu ⟨a,t,rfl⟩
  exact h.closure (A.imag a t).continuous

/-- At a minimum of the norm on the closure the real moment map also
vanishes, by differentiating along each imaginary generator. -/
theorem exists_zero_in_closure {x : V} (hx : A.holZero x) :
    ∃ y ∈ closure (A.imagOrbit x), A.ZeroMoment y := by
  have ne : (A.imagOrbit x).Nonempty := ⟨x,Relation.ReflTransGen.refl⟩
  obtain ⟨y,hy,he⟩ := isClosed_closure.exists_infDist_eq_dist ne.closure (0:V)
  have hf := A.holZero_closure hx hy
  refine ⟨y,hy,?_⟩
  intro i a
  fin_cases i
  · have hm : IsLocalMin (fun t => ⟪A.imag a t y,A.imag a t y⟫) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      have h := Metric.infDist_le_dist_of_mem (x := (0:V)) (A.closure_imag x a t hy)
      rw [he,dist_zero_left,dist_zero_left] at h
      simp only [imag_zero,real_inner_self_eq_norm_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    have h := hm.hasDerivAt_eq_zero ((A.imag_deriv a y 0).inner ℝ (A.imag_deriv a y 0))
    rw [imag_zero,real_inner_comm (A.R 0 _)] at h
    change ⟪A.R 0 y,A.ρ a y⟫ = 0
    rw [A.skewR,real_inner_comm]
    linarith
  · exact hf.1 a
  · exact hf.2 a

theorem origin_closure (h : A.Higgsless) {x : V} (hx : A.holZero x) :
    (0:V) ∈ closure (A.imagOrbit x) := by
  obtain ⟨y,hy,he⟩ := A.exists_zero_in_closure hx
  rwa [h y he] at hy

theorem invariant_constant (h : A.Higgsless) {Z : Type} [TopologicalSpace Z] [T1Space Z]
    (f : V → Z) (hc : Continuous f)
    (hi : ∀ a t y, A.holZero y → f (A.imag a t y) = f y)
    {x : V} (hx : A.holZero x) : f x = f 0 := by
  have hs : A.imagOrbit x ⊆ f ⁻¹' {f x} := by
    intro y hy
    exact (A.imagOrbit_induction (P := fun z => A.holZero z ∧ f z = f x)
      ⟨hx,rfl⟩ (fun z hz a t => ⟨A.holZero_imag hz.1 a t,(hi a t z hz.1).trans hz.2⟩) y hy).2
  exact Eq.symm (closure_minimal hs (isClosed_singleton.preimage hc) (A.origin_closure h hx))

end Torus.Action
