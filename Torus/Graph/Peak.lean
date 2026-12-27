module

public import Torus.Graph.Forks

@[expose] public section

/-! Why must there be a fork? Pairing the balance equations with the
constant vector gives ∑ (2 − degree) (rank − ε) = 0, where ε is +1
on SO and −1 on USp. All the coefficients rank − ε are positive.
If the degrees are at most two, every degree must therefore be two,
giving enough links to support the constant vacuum obstruction. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

private def incidentAt [DecidableEq N] (i : N) :=
  Finset.univ.filter (fun l => d.left l = i ∨ d.right l = i)

private theorem degrees [DecidableEq N] (v : N → ℤ) :
    (∑ i, ((d.incidentAt i).card : ℤ) * v i) =
      ∑ l, (v (d.left l) + v (d.right l)) := by
  have h (i : N) : ((d.incidentAt i).card : ℤ) * v i =
      ∑ l, ((if d.left l = i then v i else 0) + (if d.right l = i then v i else 0)) := by
    rw [incidentAt,← Finset.sum_boole,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hn : d.left l ≠ d.right l := by
      intro e
      have k := d.hl l
      rw [e,d.hr] at k
      contradiction
    split_ifs <;> grind
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib]

private theorem weighted_degree [DecidableEq N] (hb : d.Balanced d.ranks) :
    ∑ i, (2 - ((d.incidentAt i).card : ℤ)) * (d.ranks i - if d.sp i then -1 else 1) = 0 := by
  let v := fun i => d.ranks i - if d.sp i then -1 else 1
  have he (l : L) : v (d.left l) + v (d.right l) = d.ranks (d.left l) + d.ranks (d.right l) := by
    simp [v,d.hl,d.hr]
  have h := hb (fun _ => 1)
  simp only [pair,sign,mul_one,one_mul] at h
  change ∑ i, (2 - ((d.incidentAt i).card : ℤ)) * v i = 0
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,d.degrees v,he]
  simp only [v,Finset.sum_sub_distrib]
  linarith only [h]

private theorem exists_three [Nonempty N] [DecidableEq N] (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (hd : d.model.Higgsless) :
    ∃ i, 2 < (d.incidentAt i).card := by
  by_contra! h
  have hp (i : N) : 0 < d.ranks i - if d.sp i then -1 else 1 := by
    have hi := hr i
    unfold ranks
    split_ifs at * <;> omega
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (show 0 ≤ 2 - ((d.incidentAt i).card : ℤ) by have := h i; omega)
      (hp i).le)).mp (d.weighted_degree hb)
  have hi (i : N) : ((d.incidentAt i).card : ℤ) = 2 := by
    have e := (mul_eq_zero.mp (ht i (Finset.mem_univ _))).resolve_right (hp i).ne'
    omega
  have he := d.degrees (fun _ => (1:ℤ))
  simp only [hi,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have hr' (i : N) : 0 < d.rank i := by have := hr i; split at this <;> omega
  have hu : d.internal Finset.univ = Finset.univ := by simp [internal]
  obtain ⟨x,hx,hn⟩ := d.dense_vacuum Finset.univ (by rw [Finset.card_univ]; exact Fintype.card_pos) (fun i _ => hr' i)
    (by rw [hu,Finset.card_univ,Finset.card_univ]; omega)
  exact hn (hd x hx)

theorem exists_fork [Nonempty N] (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (hd : d.model.Higgsless) :
    ∃ (i a b c : N) (e f g : L),
      d.Joins e i a ∧ d.Joins f i b ∧ d.Joins g i c ∧
      e ≠ f ∧ e ≠ g ∧ f ≠ g ∧
      (∀ l j, d.Joins l i j → l = e ∨ l = f ∨ l = g) := by
  classical
  obtain ⟨i,hi⟩ := d.exists_three hb hr hd
  have link (l : L) (hl : l ∈ d.incidentAt i) : d.left l = i ∨ d.right l = i :=
    (Finset.mem_filter.mp hl).2
  have joins (l : L) (hl : l ∈ d.incidentAt i) : ∃ j, d.Joins l i j := by
    rcases link l hl with he|he
    · exact ⟨_,Or.inl ⟨he,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨rfl,he⟩⟩
  obtain ⟨e,f,g,he,hf,hg,h₁,h₂,h₃⟩ := Finset.two_lt_card_iff.mp hi
  obtain ⟨a,ha⟩ := joins _ he
  obtain ⟨b,hb'⟩ := joins _ hf
  obtain ⟨c,hc⟩ := joins _ hg
  have hc3 : (d.incidentAt i).card = 3 := by
    by_contra h
    have hhigh := d.high_fork hb hr ha hb' hc h₁ h₂ h₃
    unfold high at hhigh
    have hri : 2 ≤ d.rank i := by split at hhigh <;> omega
    have hr' (j : N) : 0 < d.rank j := by have := hr j; split at this <;> omega
    obtain ⟨x,hx,hn⟩ := d.star_vacuum i (d.incidentAt i) (by omega) hri link
      (fun _ _ => hr' _)
    exact hn (hd x hx)
  have heq : ({e,f,g} : Finset L) = d.incidentAt i := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      simp at hl
      rcases hl with rfl|rfl|rfl <;> assumption
    · rw [hc3,Finset.card_insert_of_notMem (by simp [h₁,h₂]),Finset.card_pair h₃]
  refine ⟨i,a,b,c,e,f,g,ha,hb',hc,h₁,h₂,h₃,?_⟩
  intro l j hl
  have hm : l ∈ d.incidentAt i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.elim (fun x => Or.inl x.1) (fun x => Or.inr x.2)⟩
  simpa [← heq] using hm

end Torus.Graph.Diagram
