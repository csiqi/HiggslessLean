module

public import Torus.Graph.Affine
public import Torus.Graph.Balance

@[expose] public section

/-! Can a low rank obstruct the affine D test between two forks?
At a fork, balance forces rank at least two on USp and at least three
on SO. This stronger pair of bounds propagates along the path. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram
variable {N L P Q : Type} (d : Diagram N L)
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

def HasShape (p : Marked P Q) : Prop :=
  ∃ (f : P → N) (g : Q → L), Function.Injective f ∧ Function.Injective g ∧
    ∀ e, (d.left (g e) = f (p.left e) ∧ d.right (g e) = f (p.right e)) ∨
      (d.left (g e) = f (p.right e) ∧ d.right (g e) = f (p.left e))

def Joins (l : L) (i j : N) :=
  (d.left l = i ∧ d.right l = j) ∨ (d.left l = j ∧ d.right l = i)

theorem Joins.symm {d : Diagram N L} {l : L} {i j : N}
    (h : d.Joins l i j) : d.Joins l j i := Or.symm h

theorem Joins.opposite {d : Diagram N L} {l : L} {i j : N}
    (h : d.Joins l i j) : d.sp j = !d.sp i := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [d.hl,d.hr]

variable [Fintype N] [Fintype L]

private def contribution [DecidableEq N] (i : N) (l : L) : ℤ :=
  (if d.left l = i then d.ranks (d.right l) else 0) +
  (if d.right l = i then d.ranks (d.left l) else 0)

private theorem nonneg [DecidableEq N] (i : N) (l : L) :
    0 ≤ d.contribution i l := by
  unfold contribution ranks
  split_ifs <;> omega

private theorem contribution_eq [DecidableEq N] {l : L} {i j : N} (h : d.Joins l i j) :
    d.contribution i l = d.rank j := by
  have hn : j ≠ i := by
    have he := h.opposite
    rintro rfl
    cases hi : d.sp j <;> simp [hi] at he
  unfold contribution ranks
  rcases h with ⟨e,f⟩ | ⟨e,f⟩ <;> simp [e,f,hn]

/-- The stronger of the two alternating lower bounds at a vertex. -/
def high (i : N) := (if d.sp i then 2 else 3) ≤ d.rank i

theorem high_fork (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    {i a b c : N} {e f g : L} (he : d.Joins e i a) (hf : d.Joins f i b)
    (hg : d.Joins g i c) (h₁ : e ≠ f) (h₂ : e ≠ g) (h₃ : f ≠ g) :
    d.high i := by
  classical
  have h : (∑ l ∈ ({e,f,g} : Finset L), d.contribution i l) ≤ d.neighbors d.ranks i :=
    Finset.sum_le_univ_sum_of_nonneg (d.nonneg i)
  rw [Finset.sum_insert (by simp [h₁,h₂]), Finset.sum_pair h₃,
    d.contribution_eq he, d.contribution_eq hf,d.contribution_eq hg,
    Balanced.at_node d hb] at h
  have ha := hr a
  have hk := hr b
  have hm := hr c
  rw [he.opposite] at ha
  rw [hf.opposite] at hk
  rw [hg.opposite] at hm
  cases hi : d.sp i <;> simp only [high,ranks,hi,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false] at ha hk hm h ⊢ <;> omega

theorem high_next (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    {i a b : N} {e f : L} (he : d.Joins e i a) (hf : d.Joins f i b)
    (hne : e ≠ f) (ha : d.high a) : d.high i := by
  classical
  have h : (∑ l ∈ ({e,f} : Finset L), d.contribution i l) ≤ d.neighbors d.ranks i :=
    Finset.sum_le_univ_sum_of_nonneg (d.nonneg i)
  rw [Finset.sum_pair hne,d.contribution_eq he,d.contribution_eq hf,
    Balanced.at_node d hb] at h
  have hk := hr b
  rw [high,he.opposite] at ha
  rw [hf.opposite] at hk
  cases hi : d.sp i <;> simp only [high,ranks,hi,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false] at ha hk h ⊢ <;> omega

theorem fork_marks (k : ℕ) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    (h : d.HasShape (affineD k)) : d.Contains (affineD k) := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  refine ⟨f,g,hf,hg,?_,he⟩
  have path (i : Fin k) :
      d.Joins (g (.inl i)) (f (.inl i.castSucc)) (f (.inl i.succ)) :=
    he (.inl i)
  have left (j : Bool) :
      d.Joins (g (.inr (false,j))) (f (.inl 0)) (f (.inr (false,j))) :=
    he (.inr (false,j))
  have right (j : Bool) :
      d.Joins (g (.inr (true,j))) (f (.inl (Fin.last k))) (f (.inr (true,j))) :=
    he (.inr (true,j))
  have base : d.high (f (.inl 0)) := by
    by_cases hk : k = 0
    · have h₀ : Fin.last k = 0 := Fin.ext hk
      have h := right false
      rw [h₀] at h
      exact d.high_fork hb hr (left false) (left true) h
        (hg.ne (by simp)) (hg.ne (by simp)) (hg.ne (by simp))
    · let i : Fin k := ⟨0,by omega⟩
      have h := path i
      rw [show i.castSucc = 0 from rfl] at h
      exact d.high_fork hb hr (left false) (left true) h
        (hg.ne (by simp)) (hg.ne (by simp)) (hg.ne (by simp))
  have chain (j : Fin (k+1)) : d.high (f (.inl j)) := by
    induction j using Fin.induction with
    | zero => exact base
    | succ i ih =>
      by_cases hlast : i.val+1 = k
      · have h := right false
        rw [show Fin.last k = i.succ from Fin.ext hlast.symm] at h
        exact d.high_next hb hr (path i).symm h (hg.ne (by simp)) ih
      · let j : Fin k := ⟨i.val+1,by omega⟩
        have h := path j
        rw [show j.castSucc = i.succ from rfl] at h
        have hn : i ≠ j := by
          intro e
          have := congrArg Fin.val e
          simp [j] at this
        exact d.high_next hb hr (path i).symm h (hg.ne (by simp [hn])) ih
  rintro (i|j)
  · change 2 ≤ d.rank _
    have h := chain i
    unfold high at h
    split at h <;> omega
  · change 1 ≤ d.rank _
    have h := hr (f (.inr j))
    split at h <;> omega

theorem fork_vacuum (k : ℕ) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    (h : d.HasShape (affineD k)) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 :=
  d.affineD_vacuum k (d.fork_marks k hb hr h)

end Torus.Graph.Diagram
