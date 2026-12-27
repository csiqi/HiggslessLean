module

public import Torus.Base

@[expose] public section

/-! What does balance leave on a finite Dynkin tree? The local equations
become affine after we subtract the alternating sign from twice the rank.
We can then read the allowed arm lengths from the central equation. -/
namespace Torus.Graph

/-- A path starting at the center of rank R. The vertex at index p is a
fictitious zero beyond the leaf, so the arm has p−1 edges. The sign s is
+1 at an orthogonal center and −1 at a symplectic center. -/
structure Ray (s R : ℤ) (p : ℕ) where
  rank : ℕ → ℤ
  size : 2 ≤ p
  start : rank 0 = R
  tip : rank p = 0
  pos : ∀ j, j < p → 0 < rank j
  balance : ∀ j, j+1 < p →
    2*rank (j+1) - rank j - rank (j+2) = 2*s*(-1:ℤ)^(j+1)

namespace Ray
variable {s R : ℤ} {p q r : ℕ} (a : Ray s R p)
set_option maxHeartbeats 600000

def step : ℤ := 2*R - 2*s - 2*a.rank 1

theorem affine {j : ℕ} (hj : j ≤ p) :
    2*a.rank j - s*(-1:ℤ)^j = 2*R - s - (j:ℤ)*a.step := by
  induction j using Nat.twoStepInduction with
  | zero => simp [a.start]
  | one => simp [step]; ring
  | more j h₀ h₁ =>
    have e := a.balance j (by omega)
    have h := h₀ (by omega)
    have k := h₁ (by omega)
    rw [pow_succ] at e k
    rw [pow_succ, pow_succ]
    push_cast at k ⊢
    linarith only [e,h,k]

theorem endpoint : (p:ℤ)*a.step = 2*R - s + s*(-1:ℤ)^p := by
  have h := a.affine (j := p) le_rfl
  rw [a.tip] at h
  linarith

theorem terminal : a.step = 2*a.rank (p-1) + 2*s*(-1:ℤ)^p := by
  have h := a.affine (j := p-1) (by omega)
  have k : 1 ≤ p := by have := a.size; omega
  have e : (-1:ℤ)^p = (-1:ℤ)^(p-1) * (-1) := by
    rw [←pow_succ,Nat.sub_add_cancel k]
  have f := a.endpoint
  rw [Int.ofNat_sub k, Nat.cast_one] at h
  rw [e] at f ⊢
  linarith only [h,f]

include a in
theorem center_pos : 0 < R := by
  rw [← a.start]
  exact a.pos _ (by have := a.size; omega)

theorem positive (hs : s = 1 ∨ s = -1) : 0 < a.step := by
  have hh := a.pos 1 (by have := a.size; omega)
  have hc := a.center_pos
  have ht := a.pos (p-1) (by have := a.size; omega)
  have h := a.terminal
  have he := a.endpoint
  have st : a.step = 2*R - 2*s - 2*a.rank 1 := rfl
  rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ p with hp|hp
  all_goals
    rw [hp] at h he
    first | omega | apply pos_of_mul_pos_right (a := (p:ℤ)) _ (by positivity); omega

theorem two (hp : p = 2) : a.step = R := by
  have he := a.endpoint
  subst p
  norm_num at he
  omega

theorem three (hp : p = 3) : 3*a.step = 2*R - 2*s := by
  have he := a.endpoint
  subst p
  norm_num at he
  omega

theorem four (hp : p = 4) : 2*a.step = R := by
  have he := a.endpoint
  subst p
  norm_num at he
  omega

theorem five (hp : p = 5) : 5*a.step = 2*R - 2*s := by
  have he := a.endpoint
  subst p
  norm_num at he
  omega

/-- On a linear chain the two positive decrements would have to sum to
zero at any interior vertex. -/
theorem no_chain (b : Ray s R q) (hs : s = 1 ∨ s = -1)
    (hc : a.rank 1 + b.rank 1 = 2*R - 2*s) : False := by
  have h := a.positive hs
  have k := b.positive hs
  unfold step at h k
  omega

theorem no_leaf (hs : s = 1 ∨ s = -1) (hc : a.rank 1 = 2*R - 2*s) : False := by
  have h := a.positive hs
  have k := a.center_pos
  unfold step at h
  omega

theorem no_isolated (hs : s = 1 ∨ s = -1) (hr : 0 < R)
    (hso : s = 1 → 2 ≤ R) (hc : 0 = 2*R - 2*s) : False := by
  omega

theorem sum_steps (b : Ray s R q) (c : Ray s R r)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    a.step + b.step + c.step = 2*R - 2*s := by
  unfold step
  omega

/-- A long arm with decrement two ends in a zero symplectic rank if
its denominator is odd and the center is symplectic. -/
theorem even_of_two (hs : s = -1) (ha : a.step = 2) : Even p ∧ R = (p:ℤ) := by
  rcases Nat.even_or_odd p with hp | hp
  · have h := a.endpoint
    rw [hp.neg_one_pow,ha] at h
    exact ⟨hp,by omega⟩
  · have h := a.terminal
    have k := a.pos (p-1) (by have := a.size; omega)
    rw [hp.neg_one_pow,ha] at h
    omega

theorem finite_shape (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hf : p*q*r < q*r + p*r + p*q) :
    p = 2 ∧ (q = 2 ∨ (q = 3 ∧ (r = 3 ∨ r = 4 ∨ r = 5))) := by
  have hp' : p = 2 := by
    by_contra h
    have h₁ : 3*(q*r) ≤ p*q*r := by
      rw [mul_assoc p q r]
      exact Nat.mul_le_mul_right _ (by omega)
    have h₂ := Nat.mul_le_mul_right r hpq
    have h₃ := Nat.mul_le_mul_left p hqr
    omega
  subst p
  have hq : q ≤ 3 := by
    by_contra h
    have h' : 4 ≤ q := by omega
    have h₁ := Nat.mul_le_mul_left q (h'.trans hqr)
    have h₂ := Nat.mul_le_mul_right r h'
    rw [mul_assoc 2 q r] at hf
    omega
  rcases (show q = 2 ∨ q = 3 from by omega) with h | h
  · exact ⟨rfl,.inl h⟩
  · subst q
    omega

/-- Sorted finite trivalent diagrams with positive integral ranks. -/
theorem classify (b : Ray s R q) (c : Ray s R r) (hs : s = 1 ∨ s = -1)
    (hpq : p ≤ q) (hqr : q ≤ r) (hf : p*q*r < q*r + p*r + p*q)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    s = -1 ∧ ((p = 2 ∧ q = 2 ∧ Even r ∧ R = (r:ℤ)) ∨
      (p = 2 ∧ q = 3 ∧ r = 4 ∧ R = 8) ∨
      (p = 2 ∧ q = 3 ∧ r = 5 ∧ R = 14)) := by
  obtain ⟨hp,hq⟩ := finite_shape a.size hpq hqr hf
  have ha := a.two hp
  have h := a.sum_steps b c hc
  have hr := a.center_pos
  rcases hq with hq | ⟨hq,k⟩
  · have hb := b.two hq
    have hpos := c.positive hs
    have h₁ : s = -1 := by omega
    exact ⟨h₁,.inl ⟨hp,hq,c.even_of_two h₁ (by omega)⟩⟩
  · have hb := b.three hq
    rcases k with h₃ | h₄ | h₅
    · have he := c.three h₃
      have h₁ : s = -1 := by omega
      have h₂ := (c.even_of_two h₁ (by omega)).2
      omega
    · have he := c.four h₄
      exact ⟨by omega,.inr (.inl ⟨hp,hq,h₄,by omega⟩)⟩
    · have he := c.five h₅
      exact ⟨by omega,.inr (.inr ⟨hp,hq,h₅,by omega⟩)⟩

/-- The center and the length already determine every rank on an arm. -/
theorem unique (b : Ray s R p) {j : ℕ} (hj : j ≤ p) : a.rank j = b.rank j := by
  have hp : (p:ℤ) ≠ 0 := by have := a.size; omega
  have e : a.step = b.step := mul_left_cancel₀ hp (a.endpoint.trans b.endpoint.symm)
  have h := a.affine hj
  rw [e] at h
  have k := b.affine hj
  omega

/-- The three lists start at the neighbors of the central symplectic
vertex. In type D the parity correction gives equal adjacent ranks along
the long arm when we start at its far end. -/
theorem profiles (b : Ray s R q) (c : Ray s R r) (hs : s = 1 ∨ s = -1)
    (hpq : p ≤ q) (hqr : q ≤ r) (hf : p*q*r < q*r + p*r + p*q)
    (hc : a.rank 1 + b.rank 1 + c.rank 1 = 2*R - 2*s) :
    s = -1 ∧
    ((p = 2 ∧ q = 2 ∧ Even r ∧ R = (r:ℤ) ∧
      2*a.rank 1 = R+2 ∧ 2*b.rank 1 = R+2 ∧
      ∀ j, j ≤ r → 2*c.rank j = 2*R+1 - 2*(j:ℤ) - (-1:ℤ)^j) ∨
     (p = 2 ∧ q = 3 ∧ r = 4 ∧ R = 8 ∧ a.rank 1 = 5 ∧
      b.rank 1 = 6 ∧ b.rank 2 = 2 ∧ c.rank 1 = 7 ∧ c.rank 2 = 4 ∧ c.rank 3 = 3) ∨
     (p = 2 ∧ q = 3 ∧ r = 5 ∧ R = 14 ∧ a.rank 1 = 8 ∧
      b.rank 1 = 10 ∧ b.rank 2 = 4 ∧ c.rank 1 = 12 ∧ c.rank 2 = 8 ∧
      c.rank 3 = 6 ∧ c.rank 4 = 2)) := by
  obtain ⟨h₁,h⟩ := a.classify b c hs hpq hqr hf hc
  refine ⟨h₁,?_⟩
  subst s
  rcases h with ⟨hp,hq,he,hr⟩ | ⟨hp,hq,hr,hR⟩ | ⟨hp,hq,hr,hR⟩
  · have ha := a.two hp
    have hb := b.two hq
    have e : c.step = 2 := by have := a.sum_steps b c hc; omega
    unfold step at ha hb
    refine .inl ⟨hp,hq,he,hr,by omega,by omega,?_⟩
    intro j hj
    have h := c.affine hj
    rw [e] at h
    omega
  · have ha := a.two hp
    have hb := b.three hq
    have he := c.four hr
    have b₂ := b.affine (j := 2) (by omega)
    have c₂ := c.affine (j := 2) (by omega)
    have c₃ := c.affine (j := 3) (by omega)
    unfold step at ha hb he b₂ c₂ c₃
    norm_num at b₂ c₂ c₃
    exact .inr (.inl (by omega))
  · have ha := a.two hp
    have hb := b.three hq
    have he := c.five hr
    have b₂ := b.affine (j := 2) (by omega)
    have c₂ := c.affine (j := 2) (by omega)
    have c₃ := c.affine (j := 3) (by omega)
    have c₄ := c.affine (j := 4) (by omega)
    unfold step at ha hb he b₂ c₂ c₃ c₄
    norm_num at b₂ c₂ c₃ c₄
    exact .inr (.inr (by omega))

end Ray
end Torus.Graph
