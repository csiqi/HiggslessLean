module
public import Torus.Graph.Paths
public import Torus.Graph.Isomorphism

@[expose] public section

/-! Reconstructing a connected diagram from the three arms of one fork.
An incident link is either the previous link or the next link on its arm.
Connectedness therefore makes the union of the three arms exhaustive. -/
namespace Torus.Graph.Diagram.Branch
open Tripod
set_option maxHeartbeats 1350000
variable {N L : Type} {d : Diagram N L} {i : N} {e f g : L} {p q r : ℕ}
  (a : d.Branch i e p) (b : d.Branch i f q) (c : d.Branch i g r)

def vertex : Vertex p q r → N
  | none => i
  | some (.inl n) => a.point (n.val+1)
  | some (.inr (.inl n)) => b.point (n.val+1)
  | some (.inr (.inr n)) => c.point (n.val+1)

def arrow : Tripod.Link p q r → L
  | .inl n => a.link n.val
  | .inr (.inl n) => b.link n.val
  | .inr (.inr n) => c.link n.val

abbrev tree := star p q r (d.polarity i) (d.ranks i) a.ray.rank b.ray.rank c.ray.rank

theorem vertex_injective (h₁ : e ≠ f) (h₂ : e ≠ g) (h₃ : f ≠ g) :
    Function.Injective (vertex a b c) := by
  rintro (_|n|n|n) (_|m|m|m) h
  all_goals simp only [vertex] at h
  · rfl
  · exact (a.lower m.val (by omega) h.symm).elim
  · exact (b.lower m.val (by omega) h.symm).elim
  · exact (c.lower m.val (by omega) h.symm).elim
  · exact (a.lower n.val (by omega) h).elim
  · have := Fin.ext (a.coincide a n.val m.val (by omega) (by omega) h).1
    rw [this]
  · exact (h₁ (a.coincide b n.val m.val (by omega) (by omega) h).2).elim
  · exact (h₂ (a.coincide c n.val m.val (by omega) (by omega) h).2).elim
  · exact (b.lower n.val (by omega) h).elim
  · exact (h₁ (a.coincide b m.val n.val (by omega) (by omega) h.symm).2).elim
  · have := Fin.ext (b.coincide b n.val m.val (by omega) (by omega) h).1
    rw [this]
  · exact (h₃ (b.coincide c n.val m.val (by omega) (by omega) h).2).elim
  · exact (c.lower n.val (by omega) h).elim
  · exact (h₂ (a.coincide c m.val n.val (by omega) (by omega) h.symm).2).elim
  · exact (h₃ (b.coincide c m.val n.val (by omega) (by omega) h.symm).2).elim
  · have := Fin.ext (c.coincide c n.val m.val (by omega) (by omega) h).1
    rw [this]

private theorem parent_point {J : Type} (a : d.Branch i e p) (embed : Fin (p-1) → J)
    (F : Option J → N) (hf : F none = i) (hh : ∀ n, F (some (embed n)) = a.point (n.val+1))
    (n : Fin (p-1)) : F (prev embed n) = a.point n.val := by
  unfold prev
  split
  · rename_i h
    rw [hf,h,a.root]
  · rw [hh]
    simp only
    congr 1
    omega

theorem endpoints (l : Tripod.Link p q r) :
    d.Joins (arrow a b c l) (vertex a b c (parent l)) (vertex a b c (some l)) ∧
    d.level (vertex a b c (some l)) < d.level (vertex a b c (parent l)) := by
  rcases l with n|n|n
  · change d.Joins (a.link n.val) (vertex a b c (prev Sum.inl n)) (a.point (n.val+1)) ∧
      d.level (a.point (n.val+1)) < d.level (vertex a b c (prev Sum.inl n))
    rw [parent_point a Sum.inl (vertex a b c) rfl (fun _ => rfl)]
    exact ⟨a.joins _ (by omega),a.down _ (by omega)⟩
  · have h : vertex a b c (parent (.inr (.inl n))) = b.point n.val :=
      parent_point b (fun j => Sum.inr (Sum.inl j)) (vertex a b c) rfl (fun _ => rfl) n
    rw [h]
    exact ⟨b.joins n.val (by omega),b.down n.val (by omega)⟩
  · have h : vertex a b c (parent (.inr (.inr n))) = c.point n.val :=
      parent_point c (fun j => Sum.inr (Sum.inr j)) (vertex a b c) rfl (fun _ => rfl) n
    rw [h]
    exact ⟨c.joins n.val (by omega),c.down n.val (by omega)⟩

theorem arrow_injective (hf : Function.Injective (vertex a b c)) :
    Function.Injective (arrow a b c) := by
  intro l m he
  obtain ⟨hl,dl⟩ := endpoints a b c l
  obtain ⟨hm,dm⟩ := endpoints a b c m
  rw [he] at hl
  exact Option.some.inj (hf (hl.descends hm dl dm))

theorem colors (x : Vertex p q r) : d.sp (vertex a b c x) = (tree a b c).sp x := by
  rcases x with _|n|n|n
  · change d.sp i = tint (d.polarity i) 0
    cases h : d.sp i <;> simp [tint,polarity,h]
  · exact a.tint_point (n.val+1) (by omega)
  · exact b.tint_point (n.val+1) (by omega)
  · exact c.tint_point (n.val+1) (by omega)

theorem half_dim (x : Vertex p q r) : d.rank (vertex a b c x) = (tree a b c).rank x := by
  rcases x with _|n|n|n
  · change d.rank i = (d.ranks i).toNat
    simp [Diagram.ranks]
  · change d.rank (a.point (n.val+1)) = (a.ray.rank (n.val+1)).toNat
    rw [a.ranks _ (by omega)]; simp [Diagram.ranks]
  · change d.rank (b.point (n.val+1)) = (b.ray.rank (n.val+1)).toNat
    rw [b.ranks _ (by omega)]; simp [Diagram.ranks]
  · change d.rank (c.point (n.val+1)) = (c.ray.rank (n.val+1)).toNat
    rw [c.ranks _ (by omega)]; simp [Diagram.ranks]

theorem reconstruct (hc : d.Connected) (h₁ : e ≠ f) (h₂ : e ≠ g) (h₃ : f ≠ g)
    (h : ∀ l k, d.Joins l i k → l = e ∨ l = f ∨ l = g) :
    (tree a b c).Isomorphic d := by
  have hf := vertex_injective a b c h₁ h₂ h₃
  apply (tree a b c).iso_of_local d (vertex a b c) (arrow a b c) hc hf
    (arrow_injective a b c hf) (colors a b c) (half_dim a b c)
  · intro l
    have hl := (endpoints a b c l).1
    simp only [tree,Tripod.star]
    split
    · exact hl
    · exact hl.symm
  · rintro (_|n|n|n) l k hk
    · rcases h l k hk with rfl|rfl|rfl
      · exact ⟨.inl ⟨0,by have := a.ray.size; omega⟩,a.first⟩
      · exact ⟨.inr (.inl ⟨0,by have := b.ray.size; omega⟩),b.first⟩
      · exact ⟨.inr (.inr ⟨0,by have := c.ray.size; omega⟩),c.first⟩
    · rcases a.covers n.val (by omega) l k hk with h|⟨_,h⟩
      · exact ⟨.inl n,h.symm⟩
      · exact ⟨.inl ⟨n.val+1,by omega⟩,h.symm⟩
    · rcases b.covers n.val (by omega) l k hk with h|⟨_,h⟩
      · exact ⟨.inr (.inl n),h.symm⟩
      · exact ⟨.inr (.inl ⟨n.val+1,by omega⟩),h.symm⟩
    · rcases c.covers n.val (by omega) l k hk with h|⟨_,h⟩
      · exact ⟨.inr (.inr n),h.symm⟩
      · exact ⟨.inr (.inr ⟨n.val+1,by omega⟩),h.symm⟩

end Torus.Graph.Diagram.Branch
