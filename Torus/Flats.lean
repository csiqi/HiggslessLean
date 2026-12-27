module

public import Torus.Criterion

@[expose] public section

/-! Enlarge a test subspace inside a Cartan without changing its fixed space.
For a diagonal action, this closes the subspace under the vanishing matter weights. -/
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

def Cartan (H : Submodule ℝ G) : Prop :=
  A.Abelian H ∧ ∀ U, A.Abelian U → H ≤ U → H = U

theorem cartan_extension {T : Submodule ℝ G} (h : A.Abelian T) :
    ∃ H, A.Cartan H ∧ T ≤ H := by
  let D := {n : ℕ | ∃ H, A.Abelian H ∧ T ≤ H ∧ finrank ℝ H = n}
  have hn : D.Nonempty := ⟨_,T,h,le_rfl,rfl⟩
  have hb : BddAbove D := by
    refine ⟨finrank ℝ G,?_⟩
    rintro _ ⟨U,_,_,rfl⟩
    exact U.finrank_le
  obtain ⟨H,hc,ht,hd⟩ := Nat.sSup_mem hn hb
  refine ⟨H,⟨hc,?_⟩,ht⟩
  intro U hu he
  apply Submodule.eq_of_le_of_finrank_le he
  rw [hd]
  exact le_csSup hb ⟨U,hu,ht.trans he,rfl⟩

def close (H T : Submodule ℝ G) : Submodule ℝ G where
  carrier := {t | t ∈ H ∧ ∀ x ∈ A.fixed T, A.ρ t x = 0}
  zero_mem' := ⟨H.zero_mem,by intros; simp⟩
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨H.add_mem ha hb, fun x hx => by simp [ea x hx,eb x hx]⟩
  smul_mem' := by
    rintro r a ⟨ha,ea⟩
    exact ⟨H.smul_mem r ha, fun x hx => by simp [ea x hx]⟩

theorem close_le (H T : Submodule ℝ G) : A.close H T ≤ H := fun _ h => h.1

theorem le_close {H T : Submodule ℝ G} (h : T ≤ H) : T ≤ A.close H T :=
  fun t ht => ⟨h ht, fun _ hx => hx t ht⟩

theorem fixed_close {H T : Submodule ℝ G} (h : T ≤ H) :
    A.fixed (A.close H T) = A.fixed T :=
  le_antisymm (fun _ hx a ha => hx a (A.le_close h ha)) (fun x hx _ ha => ha.2 x hx)

theorem close_idem {H T : Submodule ℝ G} (h : T ≤ H) :
    A.close H (A.close H T) = A.close H T := by
  refine le_antisymm ?_ (A.le_close (A.close_le _ _))
  intro t ht
  refine ⟨ht.1,?_⟩
  intro x hx
  exact ht.2 x (by rw [A.fixed_close h]; exact hx)

def FlatTest := ∀ H, A.Cartan H → ∀ T, T ≤ H → A.close H T = T →
    finrank ℝ (A.fixed T) + 4 * finrank ℝ T ≤ 4 * finrank ℝ (A.cent T)

theorem test_iff_flats : A.Test ↔ A.FlatTest := by
  constructor
  · intro h H hH T ht _
    exact h T (fun _ ha _ hb => hH.1 (ht ha) _ (ht hb))
  · intro h T ht
    obtain ⟨H,hH,hle⟩ := A.cartan_extension ht
    have hb := h H hH _ (A.close_le H T) (A.close_idem hle)
    rw [A.fixed_close hle] at hb
    have hr := Submodule.finrank_mono (A.le_close hle)
    have hc : A.cent (A.close H T) ≤ A.cent T :=
      fun _ ha b hb => ha b (A.le_close hle hb)
    have hc' := Submodule.finrank_mono hc
    omega

theorem higgsless_iff_flats : A.Higgsless ↔ A.FlatTest :=
  A.higgsless_iff.trans A.test_iff_flats

end Action
end Torus
