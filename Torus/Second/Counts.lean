module

public import Torus.Second.Blocks

@[expose] public section

/-! The matrix count includes both zero weights of the adjoint. Sorting
three restricted diagonal entries lets us invoke the A₂ estimate, with
no genericity assumption on the entries. -/
noncomputable section
open Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Second

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
section Algebra
variable {W : Type} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

def neutral (a b d c : W) : ℤ :=
  2*δ (c=0) + pairZeros (a-b) c + pairZeros (b-d) c + pairZeros (a-d) c

def vectors (a b d c : W) : ℤ :=
  3 + 2*(δ (a=b) + δ (b=d) + δ (a=d) + δ (c=0))

theorem slot_card {n : ℕ} [NeZero n] (w : Fin n → W) (c : W) :
    (finrank ℝ (block w c) : ℤ) =
      2*∑ i, ∑ j, δ ((i,j) ≠ (0,0) ∧ w i - w j + c = 0) := by
  rw [block_dim, Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_prod_type]
  rfl

theorem sign_pair (a b c : W) :
    δ (a-b+c=0) + δ (b-a+c=0) = pairZeros (a-b) c := by
  unfold pairZeros δ
  have e : b-a+c = 0 ↔ a-b=c := by grind
  simp only [e]
  exact add_comm _ _

theorem block_three (w : Fin 3 → W) (c : W) :
    (finrank ℝ (block w c) : ℤ) = 2*neutral (w 0) (w 1) (w 2) c := by
  rw [slot_card]
  simp only [Fin.sum_univ_three]
  rw [neutral,←sign_pair,←sign_pair,←sign_pair]
  by_cases hc : c = 0 <;> simp [δ,hc] <;> ring

theorem compact_three (w : Fin 3 → W) :
    (finrank ℝ (compactBlock w) : ℤ) =
    2 + 2*(δ (w 0 = w 1) + δ (w 1 = w 2) + δ (w 0 = w 2)) := by
  have h := block_three w 0
  rw [← double_compact] at h
  simp only [neutral,pairZeros,δ,sub_eq_zero,add_zero,ite_true] at h ⊢
  omega

theorem compact_two (w : Fin 2 → W) (hw : w 1 = -w 0) :
    (finrank ℝ (compactBlock w) : ℤ) = 1 + 2*δ (w 0 = 0) := by
  have h := slot_card w 0
  rw [← double_compact] at h
  have h1 : w 0 = w 1 ↔ w 0 = 0 := by grind
  have h2 : w 1 = w 0 ↔ w 0 = 0 := by grind
  simp only [Fin.sum_univ_two] at h
  simp [δ,sub_eq_zero,h1,h2] at h ⊢
  by_cases h0 : w 0 = 0 <;> simp [h0] at h ⊢ <;> omega

theorem neg_shift (a b d c : W) : neutral a b d (-c) = neutral a b d c := by
  have h (x : W) : pairZeros x (-c) = pairZeros x c := by unfold pairZeros δ; grind
  simp only [neutral,h,δ,neg_eq_zero]

theorem swap_sign (a b c : W) : pairZeros (a-b) c = pairZeros (b-a) c := by
  rw [← sign_pair, ← sign_pair, add_comm]
end Algebra

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def separate (a b d c : W) := ∀ t, ⟪a,t⟫ = ⟪b,t⟫ → ⟪b,t⟫ = ⟪d,t⟫ → ⟪c,t⟫ = 0 → t = 0

section Ordered
variable [LinearOrder W] [IsOrderedAddMonoid W] {a b d c : W}

def good (a b d c : W) :=
  separate a b d c → (finrank ℝ W : ℤ) + neutral a b d c ≤ vectors a b d c

theorem good_ordered (hab : b ≤ a) (hbd : d ≤ b) (hc : 0 ≤ c) : good a b d c := by
  intro hs
  have hr : Separates [c,b-d,a-b] := by
    intro t ht
    apply hs t
    · simpa only [inner_sub_left,sub_eq_zero] using ht (a-b) (by simp)
    · simpa only [inner_sub_left,sub_eq_zero] using ht (b-d) (by simp)
    · exact ht c (by simp)
  have h := safe_II (sub_nonneg.mpr hab) (sub_nonneg.mpr hbd) hc
  simp only [Counts.safe, caseII,rank_of_separates hr,sub_add_sub_cancel,δ,sub_eq_zero] at h
  simpa only [neutral,vectors,δ] using h

theorem flip_first (h : good a b d c) : good b a d c := by
  intro hs
  have he := h (fun t h₁ h₂ h₃ => hs t h₁.symm (h₁.trans h₂) h₃)
  have ez : δ (a=b) = δ (b=a) := by unfold δ; grind
  unfold neutral vectors at he ⊢
  rw [swap_sign a b,ez] at he
  linarith

theorem flip_last (h : good a b d c) : good a d b c := by
  intro hs
  have he := h (fun t h₁ h₂ h₃ => hs t (h₁.trans h₂) h₂.symm h₃)
  have ez : δ (b=d) = δ (d=b) := by unfold δ; grind
  unfold neutral vectors at he ⊢
  rw [swap_sign b d,ez] at he
  linarith

theorem good_positive (a b d : W) (hc : 0 ≤ c) : good a b d c := by
  have step (p q r : W) (hp : q ≤ p) : good p q r c := by
    rcases le_total r q with h|h
    · exact good_ordered hp h hc
    rcases le_total r p with k|k
    · exact flip_last (good_ordered k h hc)
    · exact flip_last (flip_first (good_ordered k hp hc))
  rcases le_total b a with h|h
  · exact step _ _ _ h
  · exact flip_first (step _ _ _ h)

theorem good_all (a b d c : W) : good a b d c := by
  rcases le_total 0 c with hc|hc
  · exact good_positive _ _ _ hc
  intro hs
  have he := good_positive a b d (neg_nonneg.mpr hc)
    (fun t h₁ h₂ h₃ => hs t h₁ h₂ (by simpa using h₃))
  rw [neg_shift] at he
  simpa only [vectors,δ,neg_eq_zero] using he

end Ordered

theorem estimate (x : Fin 3 → W) (y : Fin 2 → W) (hy : y 1 = -y 0)
    (hs : separate (x 0) (x 1) (x 2) (y 0)) :
    (finrank ℝ (block x (y 0)) : ℤ) + finrank ℝ (block x (y 1)) + 4*(finrank ℝ W : ℤ) ≤
      4*((finrank ℝ (compactBlock x) : ℤ) + finrank ℝ (compactBlock y)) := by
  let := lexOrder W
  let := lexCompat W
  have h := good_all _ _ _ _ hs
  rw [hy, block_three, block_three, neg_shift, compact_three, compact_two y hy]
  unfold vectors at h
  linarith

end Torus.Second
