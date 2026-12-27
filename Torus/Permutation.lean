module

public import Torus.Restriction
public import Torus.Raw

@[expose] public section
/-! A relabeling of the defining weight vectors induces a relabeling
of the corresponding monomials, even when their charges coincide. -/
noncomputable section
namespace Torus.VI

variable {W : Type} [AddCommGroup W] {x y x' y' : List W}

theorem signed_perm (h : x.Perm y) : (signed x).Perm (signed y) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a _ ih => exact ih.cons (-a) |>.cons a
  | swap a b l =>
    exact (List.perm_append_comm (l₁ := [b,-b]) (l₂ := [a,-a])).append_right (signed l)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem tensor_perm (h : x.Perm x') (g : y.Perm y') : (tensor x y).Perm (tensor x' y') :=
  g.flatMap fun b _ => h.map (· + b)

theorem wedge2_perm (h : x.Perm y) : (wedge2 x).Perm (wedge2 y) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a h ih => exact (h.map (a + ·)).append ih
  | swap a b l =>
    simp only [wedge2,List.map_cons,List.cons_append,← List.append_assoc,add_comm b a]
    exact (List.perm_append_comm.append_right _).cons _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sym2_perm (h : x.Perm y) : (sym2 x).Perm (sym2 y) :=
  (h.map _).append (wedge2_perm h)

theorem wedge3_perm (h : x.Perm y) : (wedge3 x).Perm (wedge3 y) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a h ih => exact ((wedge2_perm h).map (a + ·)).append ih
  | swap a b l =>
    simp only [wedge3, wedge2, List.map_append, List.map_map, Function.comp_def,
      add_left_comm b a, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable [LinearOrder W] [IsOrderedAddMonoid W]

theorem signed_abs (x : List W) : (signed x).Perm (signed (x.map abs)) := by
  induction x with
  | nil => exact List.Perm.refl _
  | cons a x ih =>
    simp only [List.map_cons,signed]
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_nonneg h]
      exact (ih.cons _).cons _
    · rw [abs_of_neg h,neg_neg]
      exact ((ih.cons _).cons _).trans (.swap _ _ _)

omit [AddCommGroup W] [IsOrderedAddMonoid W] in
theorem freq_perm (h : x.Perm y) (w : W) : freq x w = freq y w :=
  (h.map fun a => δ (a=w)).sum_eq

theorem sort_four (x : List W) (hx : x.length = 4) :
    ∃ (a b c d : W), 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ (x.map abs).Perm [d,c,b,a] := by
  let le : W → W → Bool := fun a b => decide (b ≤ a)
  have h := List.pairwise_mergeSort (le := le) (by simp [le]; grind)
    (by simp [le]; grind) (x.map abs)
  have hp := (List.mergeSort_perm (x.map abs) le).symm
  obtain ⟨d,c,b,a,he⟩ := List.length_eq_four.mp
    (show ((x.map abs).mergeSort le).length = 4 by simp [hx])
  rw [he] at h hp
  have hm := hp.mem_iff.mpr (show a ∈ [d,c,b,a] by simp)
  obtain ⟨w,_,hw⟩ := List.mem_map.mp hm
  simp only [le, List.pairwise_cons, List.mem_cons, decide_eq_true_eq] at h
  exact ⟨a,b,c,d,hw ▸ abs_nonneg w, h.2.2.1 _ (Or.inl rfl), h.2.1 _ (Or.inl rfl),
    h.1 _ (Or.inl rfl), hp⟩

variable [Module ℝ W] [FiniteDimensional ℝ W]

theorem rank_normalize (h : (x.map abs).Perm x') (y : List W) :
    crk (x ++ y) ≤ crk (y.map abs ++ x') := by
  apply Int.ofNat_le.mpr
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  intro w hw
  have hm : |w| ∈ y.map abs ++ x' := by
    rcases List.mem_append.mp hw with hl | hr
    · exact List.mem_append_right _ (h.mem_iff.mp (List.mem_map_of_mem hl))
    · exact List.mem_append_left _ (List.mem_map_of_mem hr)
  have hk := known hm
  rcases le_or_gt 0 w with hn | hn
  · rwa [abs_of_nonneg hn] at hk
  · rw [abs_of_neg hn] at hk
    simpa using Submodule.neg_mem _ hk

end Torus.VI
