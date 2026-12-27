module

public import Torus.Base

@[expose] public section

/-!
Infinitesimal form of the zero-level torus test.
The compact Lie algebra is equipped with an invariant Euclidean metric.
Inner products and all dimensions are real.  The three R's are I,J,K.
-/
noncomputable section
open Module Submodule LinearMap
open scoped RealInnerProductSpace
namespace Torus

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]

set_option linter.unusedSectionVars false

structure Action (G V : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  br : G →ₗ[ℝ] G →ₗ[ℝ] G
  ρ : G →ₗ[ℝ] V →ₗ[ℝ] V
  R : Fin 3 → V →ₗ[ℝ] V
  alt : ∀ a b, br a b = -br b a
  inv : ∀ a b c, ⟪br a b, c⟫ = -⟪b, br a c⟫
  rep : ∀ a b x, ρ (br a b) x = ρ a (ρ b x) - ρ b (ρ a x)
  skew : ∀ a x y, ⟪ρ a x,y⟫ = -⟪x,ρ a y⟫
  comm : ∀ a i x, ρ a (R i x) = R i (ρ a x)
  skewR : ∀ i x y, ⟪R i x,y⟫ = -⟪x,R i y⟫
  square : ∀ i x, R i (R i x) = -x
  anti : ∀ i j, i ≠ j → ∀ x, R i (R j x) = - R j (R i x)
  ij : ∀ x, R 0 (R 1 x) = R 2 x

namespace Action
variable (A : Action G V)

def cent (T : Submodule ℝ G) : Submodule ℝ G where
  carrier := {a | ∀ b ∈ T, A.br b a = 0}
  add_mem' := by intro a b ha hb t ht; rw [map_add,ha t ht,hb t ht,add_zero]
  zero_mem' := by intro t _; exact map_zero _
  smul_mem' := by intro r a ha t ht; rw [map_smul,ha t ht,smul_zero]

def fixed (T : Submodule ℝ G) : Submodule ℝ V where
  carrier := {x | ∀ a ∈ T, A.ρ a x = 0}
  add_mem' := by intro x y hx hy t ht; rw [map_add,hx t ht,hy t ht,add_zero]
  zero_mem' := by intro t _; exact map_zero _
  smul_mem' := by intro r x hx t ht; rw [map_smul,hx t ht,smul_zero]

def Abelian (T : Submodule ℝ G) : Prop := T ≤ A.cent T

def ZeroMoment (x : V) : Prop := ∀ i a, ⟪A.R i x, A.ρ a x⟫ = 0

def Higgsless : Prop := ∀ x, A.ZeroMoment x → x = 0

def Test : Prop := ∀ T, A.Abelian T →
  finrank ℝ (A.fixed T) + 4 * finrank ℝ T ≤ 4 * finrank ℝ (A.cent T)

def orb (T : Submodule ℝ G) (x : V) : A.cent T →ₗ[ℝ] V :=
  (A.ρ.flip x).comp (A.cent T).subtype

theorem fixed_R {T : Submodule ℝ G} {x : V} (hx : x ∈ A.fixed T) (i) :
    A.R i x ∈ A.fixed T := by
  intro a ha
  rw [A.comm, hx a ha, map_zero]

theorem orb_fixed {T : Submodule ℝ G} {x : V} (hx : x ∈ A.fixed T) :
    (A.orb T x).range ≤ A.fixed T := by
  rintro _ ⟨a,rfl⟩ b hb
  change A.ρ b (A.ρ a.val x) = 0
  have e := A.rep b a.val x
  rw [a.property b hb, map_zero, LinearMap.zero_apply, hx b hb, map_zero, sub_zero] at e
  exact e.symm

theorem ker_contains {T : Submodule ℝ G} {x : V} (ht : A.Abelian T)
    (hx : x ∈ A.fixed T) :
    T ≤ ((A.orb T x).ker.map (A.cent T).subtype) := by
  intro a ha
  exact ⟨⟨a,ht ha⟩, hx a ha, rfl⟩

set_option maxHeartbeats 750000 in
theorem max_stabilizer (x : V) :
    ∃ T, A.Abelian T ∧ x ∈ A.fixed T ∧ finrank ℝ (A.orb T x).ker = finrank ℝ T := by
  let D := {n : ℕ | ∃ T, A.Abelian T ∧ x ∈ A.fixed T ∧ finrank ℝ T = n}
  have h0 : D.Nonempty := by
    refine ⟨_, ⊥, bot_le, ?_, rfl⟩
    intro t ht
    rw [show t = 0 from ht, map_zero, LinearMap.zero_apply]
  have bd : BddAbove D := by
    refine ⟨finrank ℝ G, ?_⟩
    rintro _ ⟨T,_,_,rfl⟩
    exact T.finrank_le
  obtain ⟨T,ht,hx,hm⟩ := Nat.sSup_mem h0 bd
  refine ⟨T,ht,hx,?_⟩
  suffices eq : ((A.orb T x).ker.map (A.cent T).subtype) = T by
    rw [← Submodule.finrank_map_subtype_eq (A.cent T) (A.orb T x).ker, eq]
  refine le_antisymm ?_ (A.ker_contains ht hx)
  rintro _ ⟨⟨a,ha⟩,hk,rfl⟩
  change a ∈ T
  change A.ρ a x = 0 at hk
  let U := T ⊔ (ℝ ∙ a)
  have ab : A.Abelian U := by
    rintro b hb c hc
    obtain ⟨s,hs,b1,hb1,rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨t,ht',c1,hc1,rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hb1
    obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hc1
    have haa : A.br a a = 0 := by
      have e := A.alt a a
      have w := congrArg (fun z => ⟪z, A.br a a⟫) e
      rw [inner_neg_left] at w
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp; linarith
    have eas : A.br a s = 0 := by rw [A.alt, ha s hs, neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ht hs t ht',
      ha t ht', eas, haa, smul_zero, add_zero]
  have fx : x ∈ A.fixed U := by
    intro b hb
    obtain ⟨s,hs,b1,hb1,rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hb1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hx s hs,
      hk, smul_zero, add_zero]
  have le : finrank ℝ U ≤ finrank ℝ T := by
    rw [hm]; exact le_csSup bd ⟨U,ab,fx,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le (show T ≤ U from le_sup_left) le
  rw [eq]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)

end Action
end Torus
