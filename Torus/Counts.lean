module

public import Torus.Base

@[expose] public section

/-! Dimension counts and the span of the restricted defining characters. -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

def δ (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def supportSpace (l : List W) := span ℝ {a | a ∈ l}
def crk (l : List W) : ℤ := finrank ℝ (supportSpace l)

structure Counts (W : Type) where
  labels : List W
  hyper : ℤ
  central : ℤ

def Counts.safe (p : Counts W) := crk p.labels + p.hyper ≤ p.central

theorem known {l : List W} {a : W} (h : a ∈ l) : a ∈ supportSpace l :=
  Submodule.subset_span (show a ∈ {x | x ∈ l} from h)

@[simp] theorem crk_nil : crk ([] : List W) = 0 := by
  have he : {a : W | a ∈ ([] : List W)} = ∅ := by ext; simp
  unfold crk supportSpace
  rw [he,span_empty,finrank_bot]
  rfl

theorem crk_step (a : W) (l : List W) : crk (a :: l) ≤ crk l + 1 := by
  have e : supportSpace (a :: l) = (ℝ ∙ a) ⊔ supportSpace l := by
    have h : {x | x ∈ a :: l} = insert a {x | x ∈ l} := by ext; simp
    rw [supportSpace,h,span_insert]; rfl
  have he : finrank ℝ (ℝ ∙ a) ≤ 1 := by
    by_cases ha : a = 0
    · rw [Submodule.span_singleton_eq_bot.mpr ha,finrank_bot]; decide
    · rw [finrank_span_singleton ha]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ a) (supportSpace l)
  unfold crk
  rw [e]
  omega

theorem crk_zero_step {a : W} {l : List W} (h : a ∈ supportSpace l) :
    crk (a :: l) ≤ crk l := by
  apply Int.ofNat_le.mpr
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h'
  · exact h
  · exact known h'

theorem crk_pivot {a : W} {l : List W} (p : Prop) [Decidable p]
    (h : ¬p → a ∈ supportSpace l) :
    crk (a :: l) ≤ crk l + δ p := by
  unfold δ
  split
  · exact crk_step a l
  · rename_i he; rw [add_zero]; exact crk_zero_step (h he)

theorem crk_first (a : W) [Decidable (a ≠ 0)] : crk [a] ≤ δ (a ≠ 0) := by
  have h : ¬a ≠ 0 → a ∈ supportSpace ([] : List W) := by
    intro hn
    rw [not_not.mp hn]
    exact Submodule.zero_mem _
  simpa using crk_pivot _ h

end Torus
