module

public import Torus.Polynomial

@[expose] public section

/-! A natural family of functions on a space of coordinates is already
a polynomial. Evaluating on the universal tuple produces that polynomial.
We can consequently test infinitesimal invariance over the dual numbers,
even when the proposed witness has entries in a smaller ring. -/
noncomputable section
open MvPolynomial TrivSqZeroExt
namespace Torus

structure NaturalFunction (B σ : Type) [CommRing B] where
  run : ∀ {S : Type} [CommRing S], (B →+* S) → (σ → S) → S
  natural : ∀ {S T : Type} [CommRing S] [CommRing T]
    (j : B →+* S) (z : σ → S) (φ : S →+* T),
    φ (run j z) = run (φ.comp j) (φ ∘ z)

namespace NaturalFunction
variable {B σ : Type} [CommRing B] (F : NaturalFunction B σ)

def polynomial : MvPolynomial σ B := F.run C X

theorem evaluation {S : Type} [CommRing S] (j : B →+* S) (z : σ → S) :
    eval₂Hom j z F.polynomial = F.run j z := by
  have e : (eval₂Hom j z).comp C = j := RingHom.ext fun b => eval₂Hom_C _ _ _
  have g : (eval₂Hom j z) ∘ X = z := funext fun i => eval₂Hom_X' _ _ _
  exact (F.natural C X (eval₂Hom j z)).trans (by rw [e,g])

def PositiveDegree : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ {S : Type} [CommRing S] (j : B →+* S) (z : σ → S) (t : S),
    F.run j (fun i => t * z i) = t^n * F.run j z

theorem at_zero (h : F.PositiveDegree) {S : Type} [CommRing S] (j : B →+* S) :
    F.run j 0 = 0 := by
  obtain ⟨n,hn,h⟩ := h
  have he := h j 0 0
  simpa [zero_pow hn.ne', Pi.zero_def] using he

end NaturalFunction

namespace Action.Coordinates
variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
  {σ B : Type} [CommRing B] {A : Action G V}
  (c : A.Coordinates σ) (ι : B →+* ℂ)

set_option linter.unusedSectionVars false

def Invariant (F : NaturalFunction B σ) : Prop :=
  ∀ x, A.holZero x → ∀ a,
    (F.run ((inlHom ℂ ℂ).comp ι) (c.tangent x (A.ρ a x))).snd = 0

theorem natural_vanish (h : A.Higgsless) (F : NaturalFunction B σ)
    (hd : F.PositiveDegree) (hi : c.Invariant ι F)
    {x : V} (hx : A.holZero x) : F.run ι (c.point x) = 0 := by
  have hv := c.polynomial_constant ι h F.polynomial (fun z hz a => by
    rw [jet,F.evaluation]
    exact hi z hz a) hx
  have hz : c.point 0 = 0 := funext fun i => map_zero (c.coord i)
  rw [value,value,F.evaluation,F.evaluation,hz] at hv
  exact hv.trans (F.at_zero hd ι)

def HasWitness : Prop := ∃ (F : NaturalFunction B σ) (z : σ → B) (x : V),
  A.holZero x ∧ ι ∘ z = c.point x ∧ F.PositiveDegree ∧ c.Invariant ι F ∧
    F.run (RingHom.id B) z ≠ 0

theorem no_witness (hι : Function.Injective ι) (h : A.Higgsless) : ¬c.HasWitness ι := by
  rintro ⟨F,z,x,hx,hz,hd,hi,hn⟩
  apply hn
  apply hι
  rw [F.natural,RingHom.comp_id,hz,c.natural_vanish ι h F hd hi hx,map_zero]

end Action.Coordinates
end Torus
