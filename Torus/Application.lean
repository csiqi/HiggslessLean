module

public import Torus.Spectrum
public import Torus.Table

@[expose] public section

/-! Transfer from Cartan weights to the common real moment-map zero set. -/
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

/-- Structural input about the representation. Use one real slot per
real coordinate in both the adjoint and the matter spectrum. At the
intersections of the matter weight hyperplanes, their neutral-slot counts
must be the weight multiplicities of the indicated row of Table 2.
No inequality, stabilizer statement or moment-map condition is assumed. -/
def HasWeights (e : Entry) : Prop :=
  ∀ H, A.Cartan H →
    ∃ (g : Spectrum A.br H) (v : Spectrum A.ρ H),
      ∀ T, T ≤ H → A.close H T = T →
        ∃ p : Counts T, Restricted e p ∧ v.zeros T = 4*p.hyper ∧ g.zeros T = p.central

theorem table2_test {e : Entry} (hw : A.HasWeights e) : A.Test := by
  apply A.test_iff_flats.mpr
  intro H hc T ht hflat
  obtain ⟨g,v,h⟩ := hw H hc
  obtain ⟨p,hp,hv,hg⟩ := h T ht hflat
  have hb := restricted_bound hp
  have hm := v.dimension ht (A.fixed T) (fun _ => Iff.rfl)
  have hn := g.dimension ht (A.cent T) (fun _ => Iff.rfl)
  omega

/-- Geometric conclusion for any action realizing the specified spectra. -/
theorem table2_higgsless {e : Entry} (hw : A.HasWeights e) : A.Higgsless :=
  A.zero_of_test (A.table2_test hw)

/-- The maximum excess is attained and equals zero. Factor four clears
quaternionic dimensions, so no divisibility hypothesis is required. -/
def excess (T : Submodule ℝ G) : ℤ := (finrank ℝ (A.fixed T) : ℤ) +
    4*(finrank ℝ T : ℤ) - 4*(finrank ℝ (A.cent T) : ℤ)

theorem attains_nonneg : ∃ T, A.Abelian T ∧ 0 ≤ A.excess T := by
  obtain ⟨T,ht,_,he⟩ := A.max_stabilizer (0 : V)
  have hz : (A.orb T 0).ker = ⊤ := by
    apply LinearMap.ker_eq_top.mpr
    ext a
    change A.ρ a.val 0 = 0
    exact map_zero _
  rw [hz,finrank_top] at he
  exact ⟨T,ht,by unfold excess; omega⟩

theorem max_zero_iff :
    A.Higgsless ↔ IsGreatest {d : ℤ | ∃ T, A.Abelian T ∧ A.excess T = d} 0 := by
  rw [A.higgsless_iff]
  constructor
  · intro h
    obtain ⟨T,ht,he⟩ := A.attains_nonneg
    constructor
    · have hb := h T ht
      exact ⟨T,ht,by unfold excess at *; omega⟩
    · rintro _ ⟨U,hu,rfl⟩
      have hb := h U hu
      show A.excess U ≤ 0
      unfold excess; omega
  · intro h T ht
    have hb : A.excess T ≤ 0 := h.2 ⟨T,ht,rfl⟩
    unfold excess at hb
    omega

theorem table2_max_zero {e : Entry} (hw : A.HasWeights e) :
    IsGreatest {d : ℤ | ∃ T, A.Abelian T ∧ A.excess T = d} 0 :=
  A.max_zero_iff.mp (A.table2_higgsless hw)

end Action
end Torus
