module

public import Torus.Application

@[expose] public section

/-! The reduced Higgs branch considered as a set of orbits. The only
property of the induced group action needed here is that it fixes zero. -/
noncomputable section
open Module Submodule LinearMap
open scoped RealInnerProductSpace
namespace Torus

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
namespace Action
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable (A : Action G V)

def Locus := {x : V // A.ZeroMoment x}

def origin : A.Locus := ⟨0,by intro i a; simp⟩

theorem locus_iff : Subsingleton A.Locus ↔ A.Higgsless := by
  constructor
  · intro h x hx
    have he : (⟨x,hx⟩ : A.Locus) = A.origin := h.elim _ _
    exact congrArg Subtype.val he
  · intro h
    constructor
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    exact Subtype.ext ((h x hx).trans (h y hy).symm)

variable (K : Type) [Group K] [MulAction K A.Locus]

def orbitRelation : Setoid A.Locus where
  r x y := ∃ g : K, g • x = y
  iseqv := by
    constructor
    · intro x; exact ⟨1, one_smul K x⟩
    · rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹, inv_smul_smul g x⟩
    · rintro x _ _ ⟨g,rfl⟩ ⟨f,rfl⟩
      exact ⟨f*g, mul_smul f g x⟩

def Reduced := Quotient (A.orbitRelation K)

theorem reduced_nonempty : Nonempty (A.Reduced K) :=
  ⟨Quotient.mk (A.orbitRelation K) A.origin⟩

theorem reduced_iff (h0 : ∀ g : K, g • A.origin = A.origin) :
    Subsingleton (A.Reduced K) ↔ A.Higgsless := by
  constructor
  · intro h x hx
    have he : Quotient.mk (A.orbitRelation K) A.origin =
        Quotient.mk (A.orbitRelation K) (⟨x,hx⟩ : A.Locus) := h.elim _ _
    obtain ⟨g,hg⟩ := Quotient.exact he
    have he' : (⟨x,hx⟩ : A.Locus) = A.origin := hg.symm.trans (h0 g)
    exact congrArg Subtype.val he'
  · intro h
    have hs := A.locus_iff.mpr h
    constructor
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => rw [hs.elim x y]

theorem torus_quotient_iff (h0 : ∀ g : K, g • A.origin = A.origin) :
    Subsingleton (A.Reduced K) ↔ A.Test :=
  (A.reduced_iff K h0).trans A.higgsless_iff

theorem table2_point {e : Entry} (hw : A.HasWeights e) :
    ∃ p : A.Reduced K, ∀ q, q = p := by
  have hs := A.locus_iff.mpr (A.table2_higgsless hw)
  have h0 : ∀ g : K, g • A.origin = A.origin := fun _ => hs.elim _ _
  obtain ⟨p⟩ := A.reduced_nonempty K
  exact ⟨p,fun q => ((A.reduced_iff K h0).mpr (A.table2_higgsless hw)).elim q p⟩

end Action
end Torus
