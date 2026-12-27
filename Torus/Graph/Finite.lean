module

public import Torus.Graph.Criterion

@[expose] public section

/-! Each vertex contributes rank + 1 possible multiplicities to the
test. Two useful obstructions emerge without running the enumeration.
A cycle supports the constant vector one, and a four-valent vertex
supports the affine D₄ vector with a two at its center. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

abbrev Box := ∀ i, Fin (d.rank i + 1)

def entries (v : d.Box) (i : N) : ℤ := (v i).val

def FiniteBound : Prop :=
  ∀ v : d.Box,
    (0 < d.nodes (d.entries v) → d.edges (d.entries v) < d.nodes (d.entries v)) ∧
    d.sign (d.entries v) ≤ 2*(d.nodes (d.entries v) - d.edges (d.entries v))

instance [DecidableEq N] : Decidable d.FiniteBound := by
  unfold FiniteBound
  infer_instance

def check [DecidableEq N] : Bool := decide d.FiniteBound

theorem finite_iff : d.FiniteBound ↔ d.BoundedGood := by
  constructor
  · intro h
    have lift (b : N → ℤ) (hb : d.InBox b) : ∃ v : d.Box, d.entries v = b := by
      refine ⟨fun i => ⟨(b i).toNat,by have := hb i; omega⟩,?_⟩
      exact funext fun i => Int.toNat_of_nonneg (hb i).1
    constructor
    · intro b hb
      obtain ⟨v,rfl⟩ := lift b hb
      exact (h v).1
    · intro b hb
      obtain ⟨v,rfl⟩ := lift b hb
      exact (h v).2
  · intro h v
    have hv : d.InBox (d.entries v) := by
      intro i
      unfold entries
      have := (v i).isLt
      omega
    exact ⟨h.1 _ hv,h.2 _ hv⟩

theorem check_iff [DecidableEq N] : d.check = true ↔ d.model.Higgsless :=
  decide_eq_true_iff.trans (d.finite_iff.trans d.criterion.symm)

theorem check_false_iff [DecidableEq N] :
    d.check = false ↔ ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  rw [← Bool.not_eq_true,d.check_iff]
  unfold Action.Higgsless
  push Not
  rfl

variable [DecidableEq N]

def internal (s : Finset N) :=
  Finset.univ.filter (fun l => d.left l ∈ s ∧ d.right l ∈ s)

/-- Any nonempty set of positive-rank vertices with at least as many
internal edges as vertices has a nonzero vacuum. This includes parallel
edges and every diagram containing a cycle of positive-rank vertices. -/
theorem dense_vacuum (s : Finset N) (hs : 0 < s.card)
    (hr : ∀ i ∈ s, 0 < d.rank i) (he : s.card ≤ (d.internal s).card) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  let b : N → ℤ := fun i => if i ∈ s then 1 else 0
  have hb : d.InBox b := by
    intro i
    by_cases hi : i ∈ s
    · have := hr i hi
      simp only [b,ite_eq_left hi]
      omega
    · simp [b,hi]
  have hn : d.nodes b = (s.card : ℤ) := by
    simp [nodes,b,ite_pow]
  have hm : d.edges b = ((d.internal s).card : ℤ) := by
    unfold edges internal
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold b
    split_ifs <;> simp <;> grind
  apply d.has_vacuum
  intro h
  have e := h.1 b hb (by omega)
  omega

def other (i : N) (l : L) := if d.left l = i then d.right l else d.left l

/-- Four incident links suffice, even if some have the same far end.
We only need rank two at the center and rank one at each far end. -/
theorem star_vacuum (i : N) (s : Finset L) (hs : 4 ≤ s.card) (hi : 2 ≤ d.rank i)
    (hlink : ∀ l ∈ s, d.left l = i ∨ d.right l = i)
    (hr : ∀ l ∈ s, 0 < d.rank (d.other i l)) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  let u := s.image (d.other i)
  have distinct (l : L) : d.left l ≠ d.right l := by
    intro e
    have hc := d.hl l
    rw [e,d.hr] at hc
    contradiction
  have hout : i ∉ u := by
    intro h
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp h
    unfold other at he
    split at he
    · rename_i h
      exact distinct l (h.trans he.symm)
    · contradiction
  let b : N → ℤ := fun j => if j = i then 2 else if j ∈ u then 1 else 0
  have hb : d.InBox b := by
    intro j
    by_cases h : j = i
    · subst j
      simp only [b,ite_true]
      omega
    · by_cases hj : j ∈ u
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
        have := hr l hl
        simp only [b,ite_eq_right h,ite_eq_left hj]
        omega
      · simp [b,h,hj]
  have hn : d.nodes b = 4 + (u.card : ℤ) := by
    have e (j : N) : b j ^ 2 =
        (if j = i then 4 else 0) + (if j ∈ u then 1 else 0) := by
      by_cases h : j = i
      · simp [b,h,hout]
      · by_cases h' : j ∈ u <;> simp [b,h,h']
    simp [nodes,e,Finset.sum_add_distrib]
  have he : 2*(s.card : ℤ) ≤ d.edges b := by
    have h : (∑ l ∈ s, b (d.left l) * b (d.right l)) ≤ d.edges b :=
      Finset.sum_le_univ_sum_of_nonneg fun l => mul_nonneg (hb _).1 (hb _).1
    refine le_trans (le_of_eq ?_) h
    have h2 (l : L) (hl : l ∈ s) : b (d.left l) * b (d.right l) = 2 := by
      have hmem : d.other i l ∈ u := Finset.mem_image_of_mem _ hl
      have hh : b (d.other i l) = 1 := by
        have hne : d.other i l ≠ i := fun e => hout (e ▸ hmem)
        simp [b,hmem,hne]
      rcases hlink l hl with h|h
      · rw [other,ite_eq_left h] at hh
        simp [hh,h,show b i = 2 from by simp [b]]
      · have hne : d.left l ≠ i := by rw [← h]; exact distinct l
        rw [other,ite_eq_right hne] at hh
        simp [hh,h,show b i = 2 from by simp [b]]
    rw [Finset.sum_congr rfl h2,Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hu : u.card ≤ s.card := Finset.card_image_le
  apply d.has_vacuum
  intro h
  have e := h.1 b hb (by omega)
  omega

end Torus.Graph.Diagram
