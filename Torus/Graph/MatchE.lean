module

public import Torus.Graph.Classification
public import Torus.Graph.Isomorphism
public import Torus.Graph.Families

@[expose] public section

/-! We identify the two exceptional solutions with the explicit matrix
diagrams. The arms of a star are ordered from shortest to longest,
whereas the numbering of the exceptional diagrams starts on the long arm. -/
namespace Torus.Graph.Tripod

set_option maxHeartbeats 1000000

private def links7 : Link 2 3 4 → Fin 6 :=
  Sum.elim ![5] (Sum.elim ![3,4] ![0,1,2])

private def nodes7 (i : Vertex 2 3 4) : Fin 7 := i.elim 0 (fun j => (links7 j).succ)

private def links8 : Link 2 3 5 → Fin 7 :=
  Sum.elim ![6] (Sum.elim ![4,5] ![0,1,2,3])

private def nodes8 (i : Vertex 2 3 5) : Fin 8 := i.elim 0 (fun j => (links8 j).succ)

private theorem match7 (a b c : ℕ → ℤ)
    (ha : a 1 = 5) (hb₁ : b 1 = 6) (hb₂ : b 2 = 2)
    (hc₁ : c 1 = 7) (hc₂ : c 2 = 4) (hc₃ : c 3 = 3) :
    (star 2 3 4 (-1) 8 a b c).Isomorphic e7 := by
  refine ⟨Equiv.ofBijective nodes7 (by decide), Equiv.ofBijective links7 (by decide), ?_, ?_, ?_⟩
  · change ∀ i, e7.sp (nodes7 i) = color (-1) i
    decide
  · change ∀ i, e7.rank (nodes7 i) = (vector 2 3 4 8 a b c i).toNat
    rintro (_|j|j|j)
    · rfl
    all_goals
      fin_cases j <;> simp [nodes7,links7,e7,vector,ha,hb₁,hb₂,hc₁,hc₂,hc₃]
  · change ∀ l, e7.Joins (links7 l) (nodes7 (if tint (-1) (level l) then parent l else some l))
      (nodes7 (if tint (-1) (level l) then some l else parent l))
    unfold Diagram.Joins
    decide

private theorem match8 (a b c : ℕ → ℤ)
    (ha : a 1 = 8) (hb₁ : b 1 = 10) (hb₂ : b 2 = 4)
    (hc₁ : c 1 = 12) (hc₂ : c 2 = 8) (hc₃ : c 3 = 6) (hc₄ : c 4 = 2) :
    (star 2 3 5 (-1) 14 a b c).Isomorphic e8 := by
  refine ⟨Equiv.ofBijective nodes8 (by decide), Equiv.ofBijective links8 (by decide), ?_, ?_, ?_⟩
  · change ∀ i, e8.sp (nodes8 i) = color (-1) i
    decide
  · change ∀ i, e8.rank (nodes8 i) = (vector 2 3 5 14 a b c i).toNat
    rintro (_|j|j|j)
    · rfl
    all_goals
      fin_cases j <;> simp [nodes8,links8,e8,vector,ha,hb₁,hb₂,hc₁,hc₂,hc₃,hc₄]
  · change ∀ l, e8.Joins (links8 l) (nodes8 (if tint (-1) (level l) then parent l else some l))
      (nodes8 (if tint (-1) (level l) then some l else parent l))
    unfold Diagram.Joins
    decide

theorem matchE {s R : ℤ} {p q r : ℕ}
    (a : Ray s R p) (b : Ray s R q) (c : Ray s R r) (h : Listed a b c) (hq : q = 3) :
    (star p q r s R a.rank b.rank c.rank).Isomorphic e7 ∨
    (star p q r s R a.rank b.rank c.rank).Isomorphic e8 := by
  rcases h with ⟨rfl,h|h|h⟩
  · have := h.2.1
    omega
  · obtain ⟨rfl,rfl,rfl,rfl,ha,hb₁,hb₂,hc₁,hc₂,hc₃⟩ := h
    exact Or.inl (match7 _ _ _ ha hb₁ hb₂ hc₁ hc₂ hc₃)
  · obtain ⟨rfl,rfl,rfl,rfl,ha,hb₁,hb₂,hc₁,hc₂,hc₃,hc₄⟩ := h
    exact Or.inr (match8 _ _ _ ha hb₁ hb₂ hc₁ hc₂ hc₃ hc₄)

end Torus.Graph.Tripod
