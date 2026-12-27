module

public import Torus.Graph.Peak
public import Torus.Graph.Branch
public import Torus.Graph.Advance

@[expose] public section

/-! Once the three branches have been followed out to their ends,
the only balance equation still needed is the one at their center.
We order the branches by length to keep the classification symmetric. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

private theorem first_rank [DecidableEq N] {i : N} {e : L} {p : ℕ} (a : d.Branch i e p) :
    Advance.share d d.ranks i e = a.ray.rank 1 := by
  have h := a.joins 0 a.ray.size
  rw [a.first,a.root] at h
  rw [a.ranks 1 a.ray.size]
  exact Advance.share_eq d _ h

private theorem center_balance (hb : d.Balanced d.ranks) {i : N} {e f g : L} {p q r : ℕ}
    (a : d.Branch i e p) (b : d.Branch i f q) (c : d.Branch i g r)
    (h₁ : e ≠ f) (h₂ : e ≠ g) (h₃ : f ≠ g)
    (hall : ∀ l k, d.Joins l i k → l = e ∨ l = f ∨ l = g) :
    a.ray.rank 1 + b.ray.rank 1 + c.ray.rank 1 = 2*d.ranks i - 2*d.polarity i := by
  classical
  have h : d.neighbors d.ranks i = a.ray.rank 1 + b.ray.rank 1 + c.ray.rank 1 := by
    change (∑ l, Advance.share d d.ranks i l) = _
    rw [← Finset.sum_subset (Finset.subset_univ {e,f,g}) ?_,
      Finset.sum_insert (by simp [h₁,h₂]),Finset.sum_pair h₃,
      first_rank d a, first_rank d b, first_rank d c,add_assoc]
    intro l _ hl
    by_contra hn
    obtain ⟨v,hv⟩ := Advance.share_exists d d.ranks l i hn
    exact hl (by simpa using hall l v hv)
  rw [← h,Balanced.at_node d hb,polarity]
  split <;> ring

theorem center [Nonempty N] (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (hd : d.model.Higgsless)
    (hbranch : ∀ {i j : N} {e : L}, d.Joins e i j → d.level j < d.level i →
      ∃ p, Nonempty (d.Branch i e p)) :
    ∃ (i : N) (e f g : L) (p q r : ℕ) (a : d.Branch i e p) (b : d.Branch i f q)
      (c : d.Branch i g r),
      p ≤ q ∧ q ≤ r ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g ∧
      (∀ l k, d.Joins l i k → l = e ∨ l = f ∨ l = g) ∧
      a.ray.rank 1 + b.ray.rank 1 + c.ray.rank 1 = 2*d.ranks i - 2*d.polarity i := by
  obtain ⟨i,j,k,m,e,f,g,he,hf,hg,h₁,h₂,h₃,hall⟩ := d.exists_fork hb hr hd
  obtain ⟨p,⟨a⟩⟩ := hbranch he (d.fork_decrease hd hb hr he hf hg h₁ h₂ h₃)
  obtain ⟨q,⟨b⟩⟩ := hbranch hf (d.fork_decrease hd hb hr hf he hg h₁.symm h₃ h₂)
  obtain ⟨r,⟨c⟩⟩ := hbranch hg (d.fork_decrease hd hb hr hg he hf h₂.symm h₃.symm h₁)
  have h := d.center_balance hb a b c h₁ h₂ h₃ hall
  rcases le_total p q with hp|hp
  · rcases le_total q r with hq|hq
    · exact ⟨i,e,f,g,p,q,r,a,b,c,hp,hq,h₁,h₂,h₃,hall,h⟩
    rcases le_total p r with hl|hl
    · exact ⟨i,e,g,f,p,r,q,a,c,b,hl,hq,h₂,h₁,h₃.symm,
        fun l t ht => by have := hall l t ht; grind,by omega⟩
    · exact ⟨i,g,e,f,r,p,q,c,a,b,hl,hp,h₂.symm,h₃.symm,h₁,
        fun l t ht => by have := hall l t ht; grind,by omega⟩
  · rcases le_total p r with hq|hq
    · exact ⟨i,f,e,g,q,p,r,b,a,c,hp,hq,h₁.symm,h₃,h₂,
        fun l t ht => by have := hall l t ht; grind,by omega⟩
    rcases le_total q r with hl|hl
    · exact ⟨i,f,g,e,q,r,p,b,c,a,hl,hq,h₃,h₁.symm,h₂.symm,
        fun l t ht => by have := hall l t ht; grind,by omega⟩
    · exact ⟨i,g,f,e,r,q,p,c,b,a,hl,hp,h₃.symm,h₂.symm,h₁.symm,
        fun l t ht => by have := hall l t ht; grind,by omega⟩

end Torus.Graph.Diagram
