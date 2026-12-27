module

public import Torus.Graph.Branch
public import Torus.Graph.Advance

@[expose] public section

/-! Starting down an edge of decreasing corrected rank, we must reach a
leaf. A second fork would force the incoming edge to decrease in both
directions. At a bivalent vertex balance preserves the slope. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace Slope
variable {i j k : N} {e f : L}

def cons {α : Type} (a : α) (b : ℕ → α) : ℕ → α
  | 0 => a
  | n+1 => b n

theorem pos (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (i : N) : 0 < d.ranks i := by
  have h := hr i
  unfold ranks
  split at h <;> omega

theorem neg_polarity (h : d.Joins e i j) : d.polarity j = -d.polarity i := by
  unfold polarity
  rw [h.opposite]
  cases d.sp i <;> simp

theorem leaf (hb : d.Balanced d.ranks) (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    (he : d.Joins e i j) (hlt : d.level j < d.level i)
    (h : ¬ ∃ (f : L) (k : N), f ≠ e ∧ d.Joins f j k) :
    ∃ a : d.Branch i e 2, a.point 1 = j := by
  classical
  have ht : d.neighbors d.ranks j = d.ranks i := by
    change (∑ l, Advance.share d d.ranks j l) = _
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _) ?_,Advance.share_eq d d.ranks he.symm]
    intro f _ hf
    by_contra hz
    obtain ⟨k,hk⟩ := Advance.share_exists d _ f j hz
    exact h ⟨f,k,hf,hk⟩
  let a : Ray (d.polarity i) (d.ranks i) 2 :=
    { rank := cons (d.ranks i) (cons (d.ranks j) (fun _ => 0))
      size := le_rfl
      start := rfl
      tip := rfl
      pos := by
        intro n hn
        interval_cases n
        · exact pos d hr i
        · exact pos d hr j
      balance := by
        intro n hn
        have hn' : n = 0 := by omega
        subst n
        have hb' := Balanced.at_node d hb j
        rw [ht,he.opposite] at hb'
        cases hs : d.sp i <;> simp [cons,polarity,hs] at hb' ⊢ <;> omega }
  refine ⟨⟨a,cons i (fun _ => j),fun _ => e,rfl,rfl,?_,?_,?_,?_⟩,rfl⟩
  · intro n hn
    interval_cases n <;> rfl
  · intro n hn
    obtain rfl : n = 0 := by omega
    exact he
  · intro n hn
    obtain rfl : n = 0 := by omega
    exact hlt
  · intro n hn l k hl
    obtain rfl : n = 0 := by omega
    left
    exact of_not_not (fun hne => h ⟨l,k,hne,hl⟩)

theorem prepend [DecidableEq N] (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    (he : d.Joins e i j) (hlt : d.level j < d.level i)
    (hu : ∀ l v, l ≠ e → d.Joins l j v → f = l)
    (ht : d.neighbors d.ranks j = d.ranks i + d.ranks k)
    {p : ℕ} (b : d.Branch j f p) (hk : b.point 1 = k) :
    ∃ a : d.Branch i e (p+1), a.point 1 = j := by
  have hp := b.ray.size
  let a : Ray (d.polarity i) (d.ranks i) (p+1) :=
    { rank := cons (d.ranks i) b.ray.rank
      size := by omega
      start := rfl
      tip := b.ray.tip
      pos := by
        rintro (_ | n) hn
        · exact pos d hr i
        · exact b.ray.pos n (by omega)
      balance := by
        rintro (_ | n) hn
        · have hb' := Balanced.at_node d hb j
          rw [ht,he.opposite] at hb'
          simp only [cons, b.ray.start,b.ranks 1 (by omega),hk]
          cases hs : d.sp i <;> simp [polarity,hs] at hb' ⊢ <;> omega
        · change 2*b.ray.rank (n+1) - b.ray.rank n - b.ray.rank (n+2) = _
          rw [b.ray.balance n (by omega),neg_polarity d he,pow_succ _ (n+1)]
          ring }
  refine ⟨⟨a,cons i b.point,cons e b.link,rfl,rfl,?_,?_,?_,?_⟩,b.root⟩
  · rintro (_ | n) hn
    · rfl
    · exact b.ranks n (by omega)
  · rintro (_ | n) hn
    · simpa only [cons,b.root] using he
    · exact b.joins n (by omega)
  · rintro (_ | n) hn
    · simp only [cons,b.root]
      exact hlt
    · exact b.falls n (by omega)
  · rintro (_ | n) hn l v hl
    · simp only [cons,b.root,b.first] at hl ⊢
      by_cases h : l = e
      · exact .inl h
      · exact .inr ⟨by omega,(hu l v h hl).symm⟩
    · rcases b.covers n (by omega) l v hl with h | ⟨hh,h⟩
      · exact .inl h
      · exact .inr ⟨by omega,h⟩

theorem grow (hd : d.model.Higgsless) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    {i j : N} {e : L} (he : d.Joins e i j) (hlt : d.level j < d.level i) :
    ∃ p, ∃ a : d.Branch i e p, a.point 1 = j := by
  classical
  by_cases h : ∃ (f : L) (k : N), f ≠ e ∧ d.Joins f j k
  · obtain ⟨f,k,hne,hf⟩ := h
    have hu : ∀ l v, l ≠ e → d.Joins l j v → f = l := by
      intro l v hn hl
      by_contra h
      exact (d.fork_decrease hd hb hr he.symm hf hl hne.symm hn.symm h).not_ge hlt.le
    have ht := Advance.pair_total d he.symm hf hne hu
    have hnext : d.level k < d.level j := by
      have hb' := Balanced.at_node d hb j
      unfold level at hlt ⊢
      rw [he.symm.opposite] at hlt
      rw [hf.opposite]
      cases hs : d.sp j <;> simp [hs] at hb' hlt ⊢ <;> omega
    obtain ⟨p,b,hk⟩ := grow hd hb hr hf hnext
    exact ⟨p+1,prepend d hb hr he hlt hu ht b hk⟩
  · exact ⟨2,leaf d hb hr he hlt h⟩
termination_by (d.level i).toNat
decreasing_by
  have hj : 0 < d.level j := by
    have hh := pos d hr j
    unfold level
    split <;> omega
  omega

end Slope

theorem branch (hd : d.model.Higgsless) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    {i j : N} {e : L} (he : d.Joins e i j) (hlt : d.level j < d.level i) :
    ∃ p, Nonempty (d.Branch i e p) := by
  obtain ⟨p,a,_⟩ := Slope.grow d hd hb hr he hlt
  exact ⟨p,⟨a⟩⟩

end Torus.Graph.Diagram
