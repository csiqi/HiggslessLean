module

public import Torus.Application

@[expose] public section

/-! Regression checks against the unbroken gauge and matter dimensions
in Table 2. Here all defining characters restrict to zero. -/
namespace Torus
namespace Checks

def totals {W : Type} (p : Counts W) : ℤ × ℤ := (p.hyper,p.central)

theorem rowI : totals (caseI (0:ℤ) 0) = (8,10) := by decide
theorem rowII : totals (caseII (0:ℤ) 0 0) = (8,11) := by decide
theorem rowIII : totals (E.graph.counts ⟨8,7,4,3,0,6,2,5⟩ ([] : List (ℤ × E))) =
    (392,399) := by decide
theorem rowIV : totals (E.graph.counts ⟨14,12,8,6,2,10,4,8⟩ ([] : List (ℤ × E))) =
    (1232,1240) := by decide
theorem rowVI : totals (VI.raw (0:ℤ) 0 0 0 [0,0,0]) = (48,51) := by decide

/-- The Cartan data before restriction. The widely separated entries
exclude accidental equalities. -/
theorem regularI : totals (caseI (1:ℤ) 4) = (0,2) := by decide
theorem regularII : totals (caseII (1:ℤ) 4 16) = (0,3) := by decide
theorem regularVI : totals (VI.raw (1:ℤ) 4 16 64 [256,1024,4096]) = (0,7) := by decide

def arm : ℕ → ℤ → ℤ → D
  | 0, _, f => .fork f f
  | q+1, p, f => .step p p (arm q (p+2) f)

theorem arm_counts (q : ℕ) (p f : ℤ) (h : 2*f = p+2*(q:ℤ)) :
    (arm q p f).pairs = q ∧ (arm q p f).head = p ∧ (arm q p f).sign = 2*f ∧
    (arm q p f).cost = 4*(q:ℤ) ∧
    3*(arm q p f).nodes = 6*f^2 + 6*(q:ℤ)*p^2 + 12*p*q*(q-1:ℤ) +
      4*(q:ℤ)*(q-1:ℤ)*(2*q-1:ℤ) := by
  induction q generalizing p with
  | zero =>
    simp only [arm,D.pairs,D.head,D.sign,D.fork_cost,D.nodes,Nat.cast_zero]
    refine ⟨trivial,by omega,by ring,by ring,by ring⟩
  | succ q ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih (p+2) (by omega)
    simp only [arm,D.pairs,D.sign,D.step_cost,D.nodes,Nat.cast_succ,h1,h2,h3,h4]
    refine ⟨trivial,rfl,by ring,by ring,?_⟩
    linarith only [h5]

/-- Both symbolic dimension polynomials for n = 4 + 2k, with denominators
cleared. The half-dimensions on the chain are 2,2,4,4,...,2k+2,2k+2. -/
theorem rowV (k : ℕ) :
    let n := 4 + 2*(k:ℤ)
    let a := arm (k+1) 2 (k+2)
    let p := D.graph.counts a ([] : List (ℤ × D))
    a.pairs = k+1 ∧ 3*p.hyper = n*(n-2)*(2*n+1) ∧
    3*p.central = n*(n-1)*(2*n-1) ∧ p.central - p.hyper = n := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := arm_counts (k+1) 2 (k+2) (by omega)
  unfold D.cost at h4
  rw [h2] at h4
  simp only [Tree.counts,D.graph,h1,h3,List.map_nil,List.sum_nil,add_zero]
  simp only [Nat.cast_succ] at h4 h5
  exact ⟨trivial,by linarith only [h4,h5], by linarith only [h5], by linarith only [h4]⟩

end Checks
end Torus
