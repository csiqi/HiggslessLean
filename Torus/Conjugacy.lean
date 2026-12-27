module

public import Torus.Application
public import Torus.Flow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! We can test the excess in a single Cartan. For an abelian subspace
already partly in the chosen Cartan, we fix the common subspace and move
one more generator into the Cartan by maximizing its inner product with a
regular element. This argument only uses the invariant metrics and Jacobi. -/
noncomputable section
open Module Submodule LinearMap
open scoped RealInnerProductSpace
namespace Torus.Action
open Flow

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable (A : Action G V)

namespace Conjugacy

/-- Simultaneous orthogonal changes of basis preserving the bracket and
the representation, and fixing all elements of S. -/
def stabilizer (S : Submodule ℝ G) : Set ((G →L[ℝ] G) × (V →L[ℝ] V)) :=
  {p | (∀ a, ‖p.1 a‖ = ‖a‖) ∧ (∀ x, ‖p.2 x‖ = ‖x‖) ∧
    (∀ a b, p.1 (A.br a b) = A.br (p.1 a) (p.1 b)) ∧
    (∀ a x, p.2 (A.ρ a x) = A.ρ (p.1 a) (p.2 x)) ∧
    (∀ a ∈ S, p.1 a = a)}

theorem compact (S : Submodule ℝ G) : IsCompact (stabilizer A S) := by
  apply (isCompact_closedBall (0 : (G →L[ℝ] G) × (V →L[ℝ] V)) 1).of_isClosed_subset
  · unfold stabilizer
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
    · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) ?_
      change Continuous fun p : (G →L[ℝ] G) × (V →L[ℝ] V) => bilinear A.br (p.1 a) (p.1 b)
      fun_prop
    · refine isClosed_iInter fun a => isClosed_iInter fun x => isClosed_eq (by fun_prop) ?_
      change Continuous fun p : (G →L[ℝ] G) × (V →L[ℝ] V) => bilinear A.ρ (p.1 a) (p.2 x)
      fun_prop
    · exact isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
  · rintro ⟨f,g⟩ ⟨hf,hg,_⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff]
    exact ⟨f.opNorm_le_bound zero_le_one (fun a => by rw [one_mul]; exact (hf a).le),
      g.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact (hg x).le)⟩

theorem injective (f : V →L[ℝ] V) (h : ∀ v, ‖f v‖ = ‖v‖) :
    Function.Injective f := by
  intro x y e
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← h,map_sub,e,sub_self,norm_zero]

theorem map_fixed (B : G →ₗ[ℝ] V →ₗ[ℝ] V)
    (f : G →L[ℝ] G) (g : V →L[ℝ] V) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (h : ∀ a x, g (B a x) = B (f a) (g x))
    (T : Submodule ℝ G) (X Y : Submodule ℝ V)
    (hx : ∀ x, x ∈ X ↔ ∀ a ∈ T, B a x = 0)
    (hy : ∀ y, y ∈ Y ↔ ∀ b ∈ T.map f.toLinearMap, B b y = 0) :
    finrank ℝ X = finrank ℝ Y := by
  have hi : Function.Injective g.toLinearMap := injective g hg
  have e : X.map g.toLinearMap = Y := by
    apply le_antisymm
    · rintro _ ⟨x,hx',rfl⟩
      apply (hy _).mpr
      rintro _ ⟨a,ha,rfl⟩
      change B (f a) (g x) = 0
      rw [← h, (hx x).mp hx' a ha, map_zero]
    · intro y hy'
      obtain ⟨x,rfl⟩ := LinearMap.surjective_of_injective hi y
      refine ⟨x,(hx x).mpr ?_,rfl⟩
      intro a ha
      apply injective g hg
      rw [h,map_zero]
      exact (hy _).mp hy' _ (Submodule.mem_map_of_mem ha)
  rw [← e]
  exact ((LinearEquiv.ofInjectiveEndo g.toLinearMap hi).finrank_map_eq X).symm

theorem transport {S : Submodule ℝ G} {p : (G →L[ℝ] G) × (V →L[ℝ] V)}
    (hp : p ∈ stabilizer A S) (T : Submodule ℝ G) (ht : A.Abelian T) :
    A.Abelian (T.map p.1.toLinearMap) ∧ A.excess T = A.excess (T.map p.1.toLinearMap) := by
  obtain ⟨hf,hg,hb,hρ,_⟩ := hp
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change A.br (p.1 y) (p.1 x) = 0
    rw [← hb,ht hx y hy,map_zero]
  · have ht' : finrank ℝ (T.map p.1.toLinearMap) = finrank ℝ T :=
      (LinearEquiv.ofInjectiveEndo p.1.toLinearMap (injective p.1 hf)).finrank_map_eq T
    unfold excess
    rw [ht', map_fixed A.br p.1 p.1 hf hb T (A.cent T) (A.cent (T.map p.1.toLinearMap))
      (fun _ => Iff.rfl) (fun _ => Iff.rfl),
      map_fixed A.ρ p.1 p.2 hg hρ T (A.fixed T) (A.fixed (T.map p.1.toLinearMap))
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)]


variable (jac : ∀ a b c, A.br a (A.br b c) = A.br (A.br a b) c + A.br b (A.br a c))
include jac

theorem vary {S : Submodule ℝ G} {p : (G →L[ℝ] G) × (V →L[ℝ] V)}
    (hp : p ∈ stabilizer A S) {a : G} (ha : a ∈ A.cent S) (t : ℝ) :
    ((rotate (A.br a) t).comp p.1, (rotate (A.ρ a) t).comp p.2) ∈ stabilizer A S := by
  obtain ⟨hf,hg,hb,hρ,hfix⟩ := hp
  refine ⟨fun b => (preserve _ (A.inv a) t _).trans (hf b),
    fun x => (preserve _ (A.skew a) t _).trans (hg x),?_,?_,?_⟩
  · intro b c
    change rotate (A.br a) t (p.1 (A.br b c)) = _
    rw [hb]
    exact intertwine _ _ (A.inv a) A.br (jac a) _ _ _
  · intro b x
    change rotate (A.ρ a) t (p.2 (A.ρ b x)) = _
    rw [hρ]
    apply intertwine (A.br a) (A.ρ a) (A.skew a) A.ρ
    intro u v
    rw [A.rep, sub_add_cancel]
  · intro b hb'
    change rotate (A.br a) t (p.1 b) = b
    rw [hfix b hb']
    exact fix _ (A.inv a) _ (by rw [A.alt, ha b hb', neg_zero]) t

/-- Holding S fixed pointwise, move any element of its centralizer to one
commuting with the prescribed element r of that same centralizer. -/
theorem align (S : Submodule ℝ G) (r x : G) (hr : r ∈ A.cent S) (hx : x ∈ A.cent S) :
    ∃ p ∈ stabilizer A S, A.br r (p.1 x) = 0 := by
  have ne : (stabilizer A S).Nonempty :=
    ⟨(1,1),fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨p,hp,hm⟩ := (compact A S).exists_isMaxOn ne
    (f := fun q => ⟪q.1 x,r⟫) (by fun_prop)
  refine ⟨p,hp,?_⟩
  let y := p.1 x
  let a := A.br r y
  have hy : y ∈ A.cent S := by
    intro b hb
    change A.br b (p.1 x) = 0
    rw [← hp.2.2.2.2 b hb, ← hp.2.2.1, hx b hb, map_zero]
  have ha : a ∈ A.cent S := by
    intro b hb
    rw [show a = A.br r y from rfl, jac, hr b hb, hy b hb, map_zero, map_zero,
      LinearMap.zero_apply, add_zero]
  have hmax : IsLocalMax (fun t => ⟪rotate (A.br a) t y,r⟫) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change ⟪rotate (A.br a) t y,r⟫ ≤ ⟪rotate (A.br a) 0 y,r⟫
    rw [rotate_zero]
    exact hm (vary A jac hp ha t)
  have hd := hmax.hasDerivAt_eq_zero ((ode (A.br a) y 0).inner ℝ (hasDerivAt_const 0 r))
  rw [inner_zero_right, zero_add, rotate_zero, A.alt a y, inner_neg_left,
    A.inv, A.alt y r, inner_neg_right, neg_neg, neg_eq_zero] at hd
  exact inner_self_eq_zero.mp hd

end Conjugacy

/-- For the torus test, it suffices to use subspaces of one Cartan containing
a regular element. We can always move an abelian subspace into this Cartan
without changing any of the three dimensions entering the excess. -/
theorem move_into
    (jac : ∀ a b c, A.br a (A.br b c) = A.br (A.br a b) c + A.br b (A.br a c))
    (H : Submodule ℝ G) (reg : G) (hr : reg ∈ H) (hab : A.Abelian H)
    (hreg : ∀ a, A.br reg a = 0 → a ∈ H)
    (T : Submodule ℝ G) (ht : A.Abelian T) :
    ∃ U : Submodule ℝ G, U ≤ H ∧ A.excess T = A.excess U := by
  let dims := {n : ℕ | ∃ U, A.Abelian U ∧ A.excess T = A.excess U ∧
      finrank ℝ (U ⊓ H : Submodule ℝ G) = n}
  have ne : dims.Nonempty := ⟨_,T,ht,rfl,rfl⟩
  have bd : BddAbove dims := by
    refine ⟨finrank ℝ G, ?_⟩
    rintro _ ⟨U,_,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨U,hu,he,hm⟩ := Nat.sSup_mem ne bd
  refine ⟨U,?_,he⟩
  intro x hx
  let S := U ⊓ H
  have hr' : reg ∈ A.cent S := fun b hb => hab hr b hb.2
  have hx' : x ∈ A.cent S := fun b hb => hu hx b hb.1
  obtain ⟨p,hp,hc⟩ := Conjugacy.align A jac S reg x hr' hx'
  let W := U.map p.1.toLinearMap
  obtain ⟨hw,hew⟩ := Conjugacy.transport A hp U hu
  have hs : S ≤ W ⊓ H := by
    intro b hb
    exact ⟨⟨b,hb.1,hp.2.2.2.2 b hb⟩,hb.2⟩
  have eq : S = W ⊓ H := by
    apply Submodule.eq_of_le_of_finrank_le hs
    change _ ≤ finrank ℝ (U ⊓ H : Submodule ℝ G)
    rw [hm]
    exact le_csSup bd ⟨W,hw,he.trans hew,rfl⟩
  have hy : p.1 x ∈ S := eq.symm ▸ (show p.1 x ∈ W ⊓ H from
    ⟨⟨x,hx,rfl⟩,hreg _ hc⟩)
  have e := Conjugacy.injective p.1 hp.1 (hp.2.2.2.2 (p.1 x) hy)
  rw [← e]
  exact hy.2

end Torus.Action
