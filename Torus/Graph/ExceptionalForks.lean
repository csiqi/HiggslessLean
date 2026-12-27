module

public import Torus.Graph.Advance

@[expose] public section

/-! Why can we omit the marks from the affine E tests? If there were
no nonzero vacuum, the corrected rank would decrease along the longest
arm, ending at a value of at least two. This gives a lower bound at the
fork. Concavity along the shorter arms supplies the remaining marks. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

theorem level_min (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (i : N) :
    2 ≤ d.level i := by
  have h := hr i
  unfold level ranks
  split at h <;> split <;> first | contradiction | omega

theorem mark_of_level {i : N} {n : ℕ} (h : (n : ℤ)+1 ≤ d.level i) : n ≤ d.rank i := by
  unfold level ranks at h
  split at h <;> omega

theorem level_one (hb : d.Balanced d.ranks) {i j : N} {e : L} (he : d.Joins e i j) :
    d.level j ≤ 2*d.level i := by
  classical
  have h := Advance.one d (b := d.ranks) (fun _ => ⟨Int.natCast_nonneg _,le_rfl⟩) he
  rw [Balanced.at_node d hb] at h
  unfold level
  rw [he.opposite]
  cases hs : d.sp i <;> simp [hs] at h ⊢ <;> omega

theorem level_two (hb : d.Balanced d.ranks) {i j k : N} {e f : L} (he : d.Joins e i j)
    (hf : d.Joins f i k) (hne : e ≠ f) : d.level j + d.level k ≤ 2*d.level i := by
  classical
  have h := Advance.two d (b := d.ranks) (fun _ => ⟨Int.natCast_nonneg _,le_rfl⟩) he hf hne
  rw [Balanced.at_node d hb] at h
  unfold level
  rw [he.opposite,hf.opposite]
  cases hs : d.sp i <;> simp [hs] at h ⊢ <;> omega

theorem cycle_vacuum (k : ℕ) (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    (h : d.HasShape (affineA k)) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  exact d.affineA_vacuum k ⟨f,g,hf,hg,fun _ => d.mark_of_level (d.level_min hr _),he⟩

theorem forkE6_vacuum (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (h : d.HasShape affineE6) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  by_cases hd : d.model.Higgsless
  · apply d.affineE6_vacuum
    refine ⟨f,g,hf,hg,?_,he⟩
    have e₀ : d.Joins (g 0) (f 0) (f 1) := he 0
    have e₁ : d.Joins (g 1) (f 1) (f 2) := he 1
    have e₂ : d.Joins (g 2) (f 0) (f 3) := he 2
    have e₃ : d.Joins (g 3) (f 3) (f 4) := he 3
    have e₄ : d.Joins (g 4) (f 0) (f 5) := he 4
    have e₅ : d.Joins (g 5) (f 5) (f 6) := he 5
    have h₀ := d.fork_decrease hd hb hr e₀ e₂ e₄ (hg.ne (by decide)) (hg.ne (by decide))
      (hg.ne (by decide))
    have h₁ := d.level_two hb e₀.symm e₁ (hg.ne (by decide))
    have h₂ := d.level_min hr (f 2)
    have h₃ := d.level_two hb e₂.symm e₃ (hg.ne (by decide))
    have h₄ := d.level_min hr (f 4)
    have h₅ := d.level_two hb e₄.symm e₅ (hg.ne (by decide))
    have h₆ := d.level_min hr (f 6)
    intro i
    apply d.mark_of_level
    fin_cases i <;> norm_num [affineE6] <;> omega
  · exact d.has_vacuum (mt d.criterion.mpr hd)

theorem forkE7_vacuum (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (h : d.HasShape affineE7) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  by_cases hd : d.model.Higgsless
  · apply d.affineE7_vacuum
    refine ⟨f,g,hf,hg,?_,he⟩
    have e₀ : d.Joins (g 0) (f 0) (f 1) := he 0
    have e₁ : d.Joins (g 1) (f 1) (f 2) := he 1
    have e₂ : d.Joins (g 2) (f 2) (f 3) := he 2
    have e₃ : d.Joins (g 3) (f 0) (f 4) := he 3
    have e₄ : d.Joins (g 4) (f 4) (f 5) := he 4
    have e₅ : d.Joins (g 5) (f 5) (f 6) := he 5
    have e₆ : d.Joins (g 6) (f 0) (f 7) := he 6
    have h₀ := d.fork_decrease hd hb hr e₀ e₃ e₆ (hg.ne (by decide)) (hg.ne (by decide))
      (hg.ne (by decide))
    have h₁ := d.level_two hb e₀.symm e₁ (hg.ne (by decide))
    have h₂ := d.level_two hb e₁.symm e₂ (hg.ne (by decide))
    have h₃ := d.level_min hr (f 3)
    have h₄ := d.level_two hb e₃.symm e₄ (hg.ne (by decide))
    have h₅ := d.level_two hb e₄.symm e₅ (hg.ne (by decide))
    have h₆ := d.level_min hr (f 6)
    have h₇ := d.level_one hb e₆.symm
    intro i
    apply d.mark_of_level
    fin_cases i <;> norm_num [affineE7] <;> omega
  · exact d.has_vacuum (mt d.criterion.mpr hd)

theorem forkE8_vacuum (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (h : d.HasShape affineE8) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  by_cases hd : d.model.Higgsless
  · apply d.affineE8_vacuum
    refine ⟨f,g,hf,hg,?_,he⟩
    have e₀ : d.Joins (g 0) (f 0) (f 1) := he 0
    have e₁ : d.Joins (g 1) (f 1) (f 2) := he 1
    have e₂ : d.Joins (g 2) (f 2) (f 3) := he 2
    have e₃ : d.Joins (g 3) (f 3) (f 4) := he 3
    have e₄ : d.Joins (g 4) (f 4) (f 5) := he 4
    have e₅ : d.Joins (g 5) (f 0) (f 6) := he 5
    have e₆ : d.Joins (g 6) (f 6) (f 7) := he 6
    have e₇ : d.Joins (g 7) (f 0) (f 8) := he 7
    have h₀ := d.fork_decrease hd hb hr e₀ e₅ e₇ (hg.ne (by decide)) (hg.ne (by decide))
      (hg.ne (by decide))
    have h₁ := d.level_two hb e₀.symm e₁ (hg.ne (by decide))
    have h₂ := d.level_two hb e₁.symm e₂ (hg.ne (by decide))
    have h₃ := d.level_two hb e₂.symm e₃ (hg.ne (by decide))
    have h₄ := d.level_two hb e₃.symm e₄ (hg.ne (by decide))
    have h₅ := d.level_min hr (f 5)
    have h₆ := d.level_two hb e₅.symm e₆ (hg.ne (by decide))
    have h₇ := d.level_one hb e₆.symm
    have h₈ := d.level_one hb e₇.symm
    intro i
    apply d.mark_of_level
    fin_cases i <;> norm_num [affineE8] <;> omega
  · exact d.has_vacuum (mt d.criterion.mpr hd)

/-- We require only the shape. In particular, extra edges are allowed. -/
def HasAffine : Prop :=
  (∃ k, d.HasShape (affineA k)) ∨ (∃ k, d.HasShape (affineD k)) ∨
  d.HasShape affineE6 ∨ d.HasShape affineE7 ∨ d.HasShape affineE8

theorem affine_vacuum (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (h : d.HasAffine) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  rcases h with ⟨k,h⟩|⟨k,h⟩|h|h|h
  · exact d.cycle_vacuum k hr h
  · exact d.fork_vacuum k hb hr h
  · exact d.forkE6_vacuum hb hr h
  · exact d.forkE7_vacuum hb hr h
  · exact d.forkE8_vacuum hb hr h

end Torus.Graph.Diagram
