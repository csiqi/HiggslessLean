module

public import Torus.Graph.Classification
public import Torus.Graph.Isomorphism
public import Torus.Graph.Families

@[expose] public section

/-! The two short arms of a D diagram end at the two orthogonal prongs.
On the remaining arm we reverse the numbering, pairing each orthogonal
vertex with the symplectic vertex one step closer to the fork. -/
namespace Torus.Graph.Tripod

namespace DMatch
variable {k : ℕ}

private abbrev V (k : ℕ) := Vertex 2 2 (2*k+2)
private abbrev E (k : ℕ) := Link 2 2 (2*k+2)

private def vertex : V k → DNode k
  | none => .inl (Fin.last k, true)
  | some (.inl _) => .inr false
  | some (.inr (.inl _)) => .inr true
  | some (.inr (.inr j)) =>
    .inl (⟨k - (j.val+1)/2, by omega⟩, decide (j.val % 2 = 1))

private def link : E k → DLink k
  | .inl _ => .inr false
  | .inr (.inl _) => .inr true
  | .inr (.inr j) => if h : j.val % 2 = 0
      then .inl (.inl ⟨k - j.val/2, by omega⟩)
      else .inl (.inr ⟨k - j.val/2 - 1, by omega⟩)

private theorem vertex_bijective : Function.Bijective (vertex (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (_|i|i|i) (_|j|j|j) h <;>
      simp [vertex,Fin.ext_iff,decide_eq_decide] at h ⊢ <;> omega
  · simp [V,Vertex,Link,DNode]
    omega

private theorem link_bijective : Function.Bijective (link (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|i|i) (j|j|j) h <;> simp [link,Fin.ext_iff] at h ⊢
    all_goals split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega
  · simp [E,Link,DLink]
    omega

private theorem parity (j : ℕ) : tint (-1) (j+1) = decide (j % 2 = 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tint, ih, Bool.eq_iff_iff]
    simp
    omega

private theorem short (i : Fin (2-1)) : i = 0 := by
  apply Fin.ext
  change i.val = 0
  omega

private theorem sp (i : V k) : (evenD k).sp (vertex i) = color (-1) i := by
  rcases i with _|i|i|i
  · rfl
  · rw [short i]
    rfl
  · rw [short i]
    rfl
  · exact (parity i.val).symm

private theorem rank (a b c : ℕ → ℤ)
    (ha : 2*a 1 = ((2*k+2 : ℕ):ℤ)+2) (hb : 2*b 1 = ((2*k+2 : ℕ):ℤ)+2)
    (hc : ∀ j, j ≤ 2*k+2 → 2*c j = 2*((2*k+2 : ℕ):ℤ)+1 - 2*(j:ℤ) - (-1:ℤ)^j)
    (i : V k) : (evenD k).rank (vertex i) =
      (vector 2 2 (2*k+2) (↑(2*k+2 : ℕ)) a b c i).toNat := by
  rcases i with _|i|i|i
  · simp [vertex,evenD,vector]
    omega
  · rw [short i]
    change k+2 = (a 1).toNat
    omega
  · rw [short i]
    change k+2 = (b 1).toNat
    omega
  · change 2*(k - (i.val+1)/2 + 1) = (c (i.val+1)).toNat
    have h := hc (i.val+1) (by omega)
    rcases Nat.even_or_odd (i.val+1) with he|ho
    · rw [he.neg_one_pow] at h
      rw [Nat.even_iff] at he
      omega
    · rw [ho.neg_one_pow] at h
      rw [Nat.odd_iff] at ho
      omega

private theorem joins (l : E k) :
    (evenD k).Joins (link l) (vertex (parent l)) (vertex (some l)) := by
  rcases l with i|i|i
  · rw [short i]
    exact Or.inl ⟨rfl,rfl⟩
  · rw [short i]
    exact Or.inl ⟨rfl,rfl⟩
  · by_cases hz : i.val = 0
    · apply Or.inl
      simp [parent,prev,hz,vertex,link,evenD,Fin.ext_iff]
    · by_cases he : i.val % 2 = 0
      · apply Or.inl
        simp [parent,prev,hz,vertex,link,he,evenD,Fin.ext_iff]
        omega
      · apply Or.inr
        simp [parent,prev,hz,vertex,link,he,evenD,Fin.ext_iff]
        omega

private theorem iso (a b c : ℕ → ℤ)
    (ha : 2*a 1 = ((2*k+2 : ℕ):ℤ)+2) (hb : 2*b 1 = ((2*k+2 : ℕ):ℤ)+2)
    (hc : ∀ j, j ≤ 2*k+2 → 2*c j = 2*((2*k+2 : ℕ):ℤ)+1 - 2*(j:ℤ) - (-1:ℤ)^j) :
    (star 2 2 (2*k+2) (-1) (↑(2*k+2 : ℕ)) a b c).Isomorphic (evenD k) := by
  refine ⟨Equiv.ofBijective vertex vertex_bijective, Equiv.ofBijective link link_bijective,
    sp, rank a b c ha hb hc, fun l => ?_⟩
  simp only [Equiv.ofBijective_apply,star]
  split
  · exact joins l
  · exact (joins l).symm

end DMatch

theorem matchD {s R : ℤ} {p q r : ℕ} (a : Ray s R p) (b : Ray s R q) (c : Ray s R r)
    (h : Listed a b c) (hq : q = 2) :
    ∃ k, (star p q r s R a.rank b.rank c.rank).Isomorphic (evenD k) := by
  obtain ⟨rfl,hl⟩ := h
  rcases hl with ⟨rfl,_,he,rfl,ha,hb,hc⟩ | ⟨_,hq',_⟩ | ⟨_,hq',_⟩
  · subst q
    obtain ⟨k,hk⟩ : ∃ k, r = 2*k + 2 := by
      have := c.size
      rw [Nat.even_iff] at he
      exact ⟨r/2-1,by omega⟩
    subst r
    exact ⟨k,DMatch.iso a.rank b.rank c.rank ha hb hc⟩
  · omega
  · omega

end Torus.Graph.Tripod
