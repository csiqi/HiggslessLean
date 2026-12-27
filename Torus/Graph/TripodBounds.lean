module

public import Torus.Graph.StarTest
public import Torus.Graph.Arms
public import Torus.Graph.Fork

@[expose] public section

/-! Can the affine marks be too large for a balanced tree? The ranks on
each arm follow an affine progression after correcting for parity.
We only need the first six terms, irrespective of the length of the arm. -/
namespace Torus.Graph.Tripod
variable {s R : ℤ} {p q r : ℕ}
set_option maxHeartbeats 1800000

private theorem end_nonneg (a : Ray s R p) (i : ℕ) (hi : i ≤ p) : 0 ≤ a.rank i := by
  rcases hi.eq_or_lt with rfl|h
  · rw [a.tip]
  exact (a.pos i h).le

private theorem three_marks (a : Ray s R p) (hs : s = 1 ∨ s = -1) (hp : 3 ≤ p) :
    3 ≤ R ∧ 2 ≤ a.rank 1 ∧ 1 ≤ a.rank 2 := by
  have h := a.positive hs
  have h₂ := a.pos 2 (by omega)
  have h₃ := end_nonneg a 3 hp
  have f₂ := a.affine (j := 2) (by omega)
  have f₃ := a.affine hp
  norm_num [Ray.step] at h f₂ f₃
  omega

private theorem four_marks (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hp : p = 2) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    4 ≤ R ∧ 2 ≤ a.rank 1 ∧ 3 ≤ b.rank 1 ∧ 2 ≤ b.rank 2 ∧ 1 ≤ b.rank 3 ∧
    3 ≤ c.rank 1 ∧ 2 ≤ c.rank 2 ∧ 1 ≤ c.rank 3 := by
  have ha := a.two hp
  have hb := b.positive hs
  have hg := c.positive hs
  have hb₃ := b.pos 3 (by omega)
  have hc₃ := c.pos 3 (by omega)
  have hb₄ := end_nonneg b 4 hq
  have hc₄ := end_nonneg c 4 hr
  have fb := b.affine (j := 2) (by omega)
  have fc := c.affine (j := 2) (by omega)
  have gb := b.affine hq
  have gc := c.affine hr
  norm_num [Ray.step] at ha hb hg fb fc gb gc
  omega

private theorem six_marks (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hp : p = 2) (hq : q = 3) (hr : 6 ≤ r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    6 ≤ R ∧ 3 ≤ a.rank 1 ∧ 4 ≤ b.rank 1 ∧ 2 ≤ b.rank 2 ∧
    5 ≤ c.rank 1 ∧ 4 ≤ c.rank 2 ∧ 3 ≤ c.rank 3 ∧ 2 ≤ c.rank 4 ∧ 1 ≤ c.rank 5 := by
  have ha := a.two hp
  have hb := b.three hq
  have hg := c.positive hs
  have he := end_nonneg c 6 hr
  have fb := b.affine (j := 2) (by omega)
  have f₂ := c.affine (j := 2) (by omega)
  have f₃ := c.affine (j := 3) (by omega)
  have f₄ := c.affine (j := 4) (by omega)
  have f₅ := c.affine (j := 5) (by omega)
  have f₆ := c.affine hr
  norm_num [Ray.step] at ha hb hg fb f₂ f₃ f₄ f₅ f₆
  omega

/-- Extend the affine null root by zero along a longer arm. -/
def mark (m d : ℤ) (i : ℕ) := max (m - d * (i:ℤ)) 0

private theorem trim (u : ℕ → ℤ) {k : ℕ} (hk : k ≤ p) (hz : ∀ i, k ≤ i → u i = 0) :
    node p u = node k u ∧ edge p u = edge k u := by
  have h : Finset.range (k-1) ⊆ Finset.range (p-1) :=
    Finset.range_mono (by omega)
  constructor
  · apply Eq.symm
    apply Finset.sum_subset h
    intro i _ hi
    rw [Finset.mem_range] at hi
    simp [hz (i+1) (by omega)]
  · apply Eq.symm
    apply Finset.sum_subset h
    intro i _ hi
    rw [Finset.mem_range] at hi
    simp [hz (i+1) (by omega)]

private theorem fits {m d : ℤ} {k : ℕ} (a : Ray s R p)
    (h : ∀ i, 0 < i → i < k → m - d * (i:ℤ) ≤ a.rank i)
    (hz : ∀ i : ℕ, k ≤ i → m - d * (i:ℤ) ≤ 0) : Fits p a.rank (mark m d) := by
  intro i hi hip
  have hi' := a.pos i hip
  unfold mark
  rcases lt_or_ge i k with he|he
  · have := h i hi he; omega
  · have := hz i he; omega

private theorem not333 (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) :
    ¬ Pass p q r s R a.rank b.rank c.rank := by
  intro test
  obtain ⟨hm,ha,ha'⟩ := three_marks a hs hp
  obtain ⟨_,hb,hb'⟩ := three_marks b hs hq
  obtain ⟨_,hc,hc'⟩ := three_marks c hs hr
  have e := test 3 (mark 3 1) (mark 3 1) (mark 3 1) rfl rfl rfl (by decide) hm
    (fits (k:=3) a (by intro i h l; interval_cases i <;> norm_num <;> omega) (by intros; omega))
    (fits (k:=3) b (by intro i h l; interval_cases i <;> norm_num <;> omega) (by intros; omega))
    (fits (k:=3) c (by intro i h l; interval_cases i <;> norm_num <;> omega) (by intros; omega))
  have ht {n : ℕ} (hn : 3 ≤ n) := trim (mark 3 1) hn (by unfold mark; intros; omega)
  have f := e.1
  rw [(ht hp).1,(ht hq).1,(ht hr).1,(ht hp).2,(ht hq).2,(ht hr).2] at f
  exact absurd f (by decide)

private theorem not244 (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hp : p = 2) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    ¬ Pass p q r s R a.rank b.rank c.rank := by
  intro test
  obtain ⟨hm,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := four_marks a b c hs hp hq hr hc
  have e := test 4 (mark 4 2) (mark 4 1) (mark 4 1) rfl rfl rfl (by decide) hm
    (fits (k:=2) a (by intro i h l; interval_cases i ; norm_num ; omega) (by intros; omega))
    (fits (k:=4) b (by intro i h l; interval_cases i <;> norm_num <;> omega) (by intros; omega))
    (fits (k:=4) c (by intro i h l; interval_cases i <;> norm_num <;> omega) (by intros; omega))
  have ht {n : ℕ} (hn : 4 ≤ n) := trim (mark 4 1) hn (by unfold mark; intros; omega)
  have f := e.1
  rw [hp,(ht hq).1,(ht hr).1,(ht hq).2,(ht hr).2] at f
  exact absurd f (by decide)

private theorem not236 (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hp : p = 2) (hq : q = 3) (hr : 6 ≤ r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    ¬ Pass p q r s R a.rank b.rank c.rank := by
  intro test
  obtain ⟨hm,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := six_marks a b c hs hp hq hr hc
  have e := test 6 (mark 6 3) (mark 6 2) (mark 6 1) rfl rfl rfl (by decide) hm
    (fits (k:=2) a (by intro i h l; interval_cases i ; norm_num ; omega) (by intros; omega))
    (fits (k:=3) b (by intro i h l; interval_cases i <;> norm_num <;> omega) (by intros; omega))
    (fits (k:=6) c (by intro i h l; interval_cases i <;> norm_num <;> omega) (by intros; omega))
  have ht := trim (mark 6 1) hr (by unfold mark; intros; omega)
  have f := e.1
  rw [hp,hq,ht.1,ht.2] at f
  exact absurd f (by decide)

/-- The half-dimensions in the three quivers of Paper I.
The last entry on the long arm of D has index r−1. -/
def Listed (a : Ray s R p) (b : Ray s R q) (c : Ray s R r) : Prop :=
    s = -1 ∧
    ((p = 2 ∧ q = 2 ∧ Even r ∧ R = (r:ℤ) ∧
      2*a.rank 1 = R+2 ∧ 2*b.rank 1 = R+2 ∧
      ∀ j, j ≤ r → 2*c.rank j = 2*R+1 - 2*(j:ℤ) - (-1:ℤ)^j) ∨
     (p = 2 ∧ q = 3 ∧ r = 4 ∧ R = 8 ∧ a.rank 1 = 5 ∧
      b.rank 1 = 6 ∧ b.rank 2 = 2 ∧ c.rank 1 = 7 ∧ c.rank 2 = 4 ∧ c.rank 3 = 3) ∨
     (p = 2 ∧ q = 3 ∧ r = 5 ∧ R = 14 ∧ a.rank 1 = 8 ∧
      b.rank 1 = 10 ∧ b.rank 2 = 4 ∧ c.rank 1 = 12 ∧ c.rank 2 = 8 ∧
      c.rank 3 = 6 ∧ c.rank 4 = 2))

theorem pass_iff (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (hs : s = 1 ∨ s = -1) (hpq : p ≤ q) (hqr : q ≤ r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    Pass p q r s R a.rank b.rank c.rank ↔ Listed a b c := by
  have h := a.size
  constructor
  · intro test
    apply a.profiles b c hs hpq hqr _ hc
    have hp : p = 2 := by
      by_contra hn
      exact not333 a b c hs (by omega) (by omega) (by omega) test
    have hq : q ≤ 3 := by
      by_contra hn
      exact not244 a b c hs hp (by omega) (by omega) hc test
    rcases eq_or_lt_of_le hq with e|e
    · have hr : r ≤ 5 := by
        by_contra hn
        exact not236 a b c hs hp e (by omega) hc test
      rw [hp,e]
      omega
    · have e' : q = 2 := by omega
      rw [hp,e']
      omega
  · rintro ⟨he,hf⟩ t u v w hu hv hw _ _ _ _ _
    have shape : (p=2 ∧ q=2 ∧ Even r ∧ 2 ≤ r) ∨ (p=2 ∧ q=3 ∧ r=4) ∨
        (p=2 ∧ q=3 ∧ r=5) := by
      rcases hf with ⟨a₁,a₂,a₃,_⟩|⟨b₁,b₂,b₃,_⟩|⟨c₁,c₂,c₃,_⟩
      · exact .inl ⟨a₁,a₂,a₃,c.size⟩
      · exact .inr (.inl ⟨b₁,b₂,b₃⟩)
      · exact .inr (.inr ⟨c₁,c₂,c₃⟩)
    obtain ⟨l,k⟩ := good shape t u v w hu hv hw
    exact ⟨l,by rw [he]; linarith only [k]⟩

end Torus.Graph.Tripod
