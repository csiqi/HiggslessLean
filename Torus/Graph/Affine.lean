module

public import Torus.Graph.Finite

@[expose] public section

/-! A marked subdiagram is enough to obstruct Higgslessness if its
quadratic form is nonpositive. We extend the marks by zero. Additional
edges can only decrease the value of the quadratic form. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph

set_option maxHeartbeats 900000
variable {N L P Q : Type}

structure Marked (P Q : Type) where
  left : Q → P
  right : Q → P
  mark : P → ℕ

namespace Marked

def sq [Fintype P] (p : Marked P Q) := ∑ i, (p.mark i : ℤ)^2
def links [Fintype Q] (p : Marked P Q) :=
  ∑ e, (p.mark (p.left e) : ℤ) * (p.mark (p.right e) : ℤ)

def Obstructs [Fintype P] [Fintype Q] (p : Marked P Q) :=
  0 < p.sq ∧ p.sq ≤ p.links

end Marked

namespace Diagram

/-- Vertices and links both embed injectively. The order of the endpoints
does not matter. The ranks must accommodate all marks simultaneously. -/
def Contains (d : Diagram N L) (p : Marked P Q) : Prop :=
  ∃ (f : P → N) (g : Q → L), Function.Injective f ∧ Function.Injective g ∧
    (∀ i, p.mark i ≤ d.rank (f i)) ∧
    ∀ e, (d.left (g e) = f (p.left e) ∧ d.right (g e) = f (p.right e)) ∨
      (d.left (g e) = f (p.right e) ∧ d.right (g e) = f (p.left e))

variable (d : Diagram N L) [Fintype N] [Fintype L]

theorem marked_vacuum [Fintype P] [Fintype Q] {p : Marked P Q}
    (h : d.Contains p) (hp : p.Obstructs) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  classical
  obtain ⟨f,g,hf,hg,hr,he⟩ := h
  let b := Function.extend f (fun i => (p.mark i : ℤ)) (fun _ => 0)
  have hb (i) : b (f i) = p.mark i := hf.extend_apply _ _ i
  have hz (j : N) (hj : ¬ ∃ i, f i = j) : b j = 0 := Function.extend_apply' _ _ _ hj
  have hbox : d.InBox b := by
    intro j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [hb]
      exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (hr i)⟩
    · rw [hz j hj]
      exact ⟨le_rfl,Int.natCast_nonneg _⟩
  have hn : d.nodes b = p.sq := by
    unfold nodes Marked.sq
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_]
    · rw [Finset.sum_image hf.injOn]
      simp_rw [hb]
    · intro j _ hj
      rw [hz j (by simpa using hj),zero_pow (by decide : 2 ≠ 0)]
  have hl : p.links ≤ d.edges b := by
    have hu : (∑ l ∈ Finset.univ.image g, b (d.left l) * b (d.right l)) ≤ d.edges b :=
      Finset.sum_le_univ_sum_of_nonneg fun l => mul_nonneg (hbox _).1 (hbox _).1
    rw [Finset.sum_image hg.injOn] at hu
    refine le_trans (le_of_eq ?_) hu
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases he e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,hb,hb]
    rw [mul_comm]
  apply d.has_vacuum
  intro hd
  exact (hd.1 b hbox (hn.symm ▸ hp.1)).not_ge (hn.trans_le (hp.2.trans hl))

end Diagram

/-- A cycle of length k+2. The case k=0 means two parallel links. -/
def affineA (k : ℕ) : Marked (Fin (k+2)) (Fin (k+2)) where
  left := id
  right i := i + 1
  mark _ := 1

/-- In affine D_(k+4) the path of vertices marked two has k links.
Each end has two leaves marked one. At k=0 the two ends coincide. -/
def affineD (k : ℕ) : Marked (Fin (k+1) ⊕ (Bool × Bool)) (Fin k ⊕ (Bool × Bool)) where
  left := Sum.elim (fun i => .inl i.castSucc)
    (fun p => .inl (if p.1 then Fin.last k else 0))
  right := Sum.elim (fun i => .inl i.succ) Sum.inr
  mark := Sum.elim (fun _ => 2) (fun _ => 1)

/-- The three arms have lengths 2,2,2. -/
def affineE6 : Marked (Fin 7) (Fin 6) where
  left := ![0,1,0,3,0,5]
  right := ![1,2,3,4,5,6]
  mark := ![3,2,1,2,1,2,1]

/-- The three arms have lengths 3,3,1. -/
def affineE7 : Marked (Fin 8) (Fin 7) where
  left := ![0,1,2,0,4,5,0]
  right := ![1,2,3,4,5,6,7]
  mark := ![4,3,2,1,3,2,1,2]

/-- The three arms have lengths 5,2,1. -/
def affineE8 : Marked (Fin 9) (Fin 8) where
  left := ![0,1,2,3,4,0,6,0]
  right := ![1,2,3,4,5,6,7,8]
  mark := ![6,5,4,3,2,1,4,2,3]

theorem affineA_obstructs (k : ℕ) : (affineA k).Obstructs := by
  simp [Marked.Obstructs,Marked.sq,Marked.links,affineA]
  omega

theorem affineD_obstructs (k : ℕ) : (affineD k).Obstructs := by
  simp [Marked.Obstructs,Marked.sq,Marked.links,affineD,Fintype.sum_sum_type]
  omega

theorem affineE6_obstructs : affineE6.Obstructs := by
  norm_num [Marked.Obstructs,Marked.sq,Marked.links,affineE6,Fin.sum_univ_succ]

theorem affineE7_obstructs : affineE7.Obstructs := by
  norm_num [Marked.Obstructs,Marked.sq,Marked.links,affineE7,Fin.sum_univ_succ]

theorem affineE8_obstructs : affineE8.Obstructs := by
  norm_num [Marked.Obstructs,Marked.sq,Marked.links,affineE8,Fin.sum_univ_succ]

namespace Diagram
variable (d : Diagram N L) [Fintype N] [Fintype L]

theorem affineA_vacuum (k : ℕ) (h : d.Contains (affineA k)) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 :=
  d.marked_vacuum h (affineA_obstructs k)

theorem affineD_vacuum (k : ℕ) (h : d.Contains (affineD k)) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 :=
  d.marked_vacuum h (affineD_obstructs k)

theorem affineE6_vacuum (h : d.Contains affineE6) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 :=
  d.marked_vacuum h affineE6_obstructs

theorem affineE7_vacuum (h : d.Contains affineE7) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 :=
  d.marked_vacuum h affineE7_obstructs

theorem affineE8_vacuum (h : d.Contains affineE8) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 :=
  d.marked_vacuum h affineE8_obstructs

end Diagram
end Torus.Graph
