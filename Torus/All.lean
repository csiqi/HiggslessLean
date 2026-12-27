module

public import Torus.First
public import Torus.Second
public import Torus.Graph.Criterion
public import Torus.Graph.Totals
public import Torus.Example
public import Torus.Natural
public import Torus.Ideal
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section

/-! The six concrete actions of Paper I. Each row has its own gauge
algebra and field space. We state the same property on each action
without making its meaning depend on a proposed list of vacua. -/
noncomputable section
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus

namespace Graph

theorem e7_higgsless : e7.model.Higgsless := e7.higgsless e7_good

theorem e8_higgsless : e8.model.Higgsless := e8.higgsless e8_good

theorem evenD_higgsless (k : ℕ) : (evenD k).model.Higgsless :=
  (evenD k).higgsless (evenD_good k)

end Graph

namespace PaperI
set_option maxHeartbeats 1000000

abbrev Property := ∀ {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V], Action G V → Prop

def InRow (P : Property) : Entry → Prop
  | .usp4 => P First.model
  | .su3su2 => P Second.model
  | .e7 => P Graph.e7.model
  | .e8 => P Graph.e8.model
  | .evenD k => P (Graph.evenD k).model
  | .usp8so6 => P VI.model

theorem all_higgsless (e : Entry) : InRow (fun A => A.Higgsless) e := by
  cases e with
  | usp4 => exact First.higgsless
  | su3su2 => exact Second.higgsless
  | e7 => exact Graph.e7_higgsless
  | e8 => exact Graph.e8_higgsless
  | evenD k => exact Graph.evenD_higgsless k
  | usp8so6 => exact VI.higgsless

theorem consequence (P : Property)
    (hp : ∀ {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ G] [FiniteDimensional ℝ V], ∀ A : Action G V,
        A.Higgsless → P A) (e : Entry) : InRow @P e := by
  have h := all_higgsless e
  cases e <;> simp only [InRow] at h ⊢ <;> exact hp _ h

theorem only_vacuum (e : Entry) :
    InRow (fun A => ∀ x, A.ZeroMoment x ↔ x = 0) e := by
  apply consequence
  intro G V _ _ _ _ _ _ A h x
  exact ⟨h x,by rintro rfl; intro i a; simp⟩

theorem one_point (e : Entry) :
    InRow (fun A => ∀ (K : Type) [Group K] [MulAction K A.Locus],
      ∃! _p : A.Reduced K, True) e := by
  apply consequence
  intro G V _ _ _ _ _ _ A h K _ _
  have hs := A.locus_iff.mpr h
  have h0 : ∀ g : K, g • A.origin = A.origin := fun _ => hs.elim _ _
  obtain ⟨p⟩ := A.reduced_nonempty K
  exact ⟨p,trivial,fun q _ => ((A.reduced_iff K h0).mpr h).elim q p⟩

theorem closure (e : Entry) :
    InRow (fun A => ∀ x, A.holZero x → 0 ∈ _root_.closure (A.imagOrbit x)) e := by
  apply consequence
  intro G V _ _ _ _ _ _ A h x hx
  exact A.origin_closure h hx

theorem no_witness (e : Entry) :
    InRow (fun A => ∀ {σ B : Type} [CommRing B] (c : A.Coordinates σ) (ι : B →+* ℂ),
      Function.Injective ι → ¬c.HasWitness ι) e := by
  apply consequence
  intro G V _ _ _ _ _ _ A h σ B _ c ι hι
  exact c.no_witness ι hι h

theorem no_gaussian_witness (e : Entry) :
    InRow (fun A => ∀ {σ : Type} (c : A.Coordinates σ),
      ¬c.HasWitness GaussianInt.toComplex) e := by
  apply consequence
  intro G V _ _ _ _ _ _ A h σ c
  exact c.no_witness _ GaussianInt.toComplex_injective h

/-- The polynomial ring uses the holomorphic coordinates from a real
orthonormal basis. The ideal includes their linear relations. -/
theorem invariant_nilpotent (e : Entry) :
    InRow (fun A => ∀ p, A.presentation.c.value (RingHom.id ℂ) p 0 = 0 →
      (∀ x, A.holZero x → ∀ a, (A.presentation.c.jet (RingHom.id ℂ) p x (A.ρ a x)).snd = 0) →
      IsNilpotent (Ideal.Quotient.mk A.presentation.ideal p)) e := by
  apply consequence
  intro G V _ _ _ _ _ _ A h
  exact A.presentation.nilpotent h

end PaperI
end Torus
