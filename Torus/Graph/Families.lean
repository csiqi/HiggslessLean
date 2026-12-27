module

public import Torus.Graph.Balance
public import Torus.Checks

@[expose] public section

/-! The exceptional diagrams start at the trivalent vertex, then follow
the long, medium and short arms. For even D we walk in the opposite
direction, from the outer orthogonal end toward the fork. All vertex
labels count pairs of defining coordinates. -/
namespace Torus.Graph
open Diagram
set_option maxHeartbeats 1200000

def e7 : Diagram (Fin 7) (Fin 6) where
  sp := ![true,false,true,false,false,true,false]
  rank := ![8,7,4,3,6,2,5]
  left := ![0,2,2,0,5,0]
  right := ![1,1,3,4,4,6]
  hl := by decide
  hr := by decide

def e8 : Diagram (Fin 8) (Fin 7) where
  sp := ![true,false,true,false,true,false,true,false]
  rank := ![14,12,8,6,2,10,4,8]
  left := ![0,2,2,4,0,6,0]
  right := ![1,1,3,3,5,5,7]
  hl := by decide
  hr := by decide

private theorem e7_counts (b : Fin 7 → ℤ) :
    let a : E := ⟨b 0,b 1,b 2,b 3,0,b 4,b 5,b 6⟩
    e7.nodes b = a.nodes ∧ e7.edges b = a.edges ∧ e7.sign b = a.sign := by
  simp [nodes,edges,sign,e7,E.nodes,E.edges,E.sign,Fin.sum_univ_succ]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem e8_counts (b : Fin 8 → ℤ) :
    let a : E := ⟨b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7⟩
    e8.nodes b = a.nodes ∧ e8.edges b = a.edges ∧ e8.sign b = a.sign := by
  simp [nodes,edges,sign,e8,E.nodes,E.edges,E.sign,Fin.sum_univ_succ]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem e7_good : e7.Good := by
  constructor
  · intro b
    obtain ⟨hn,he,_⟩ := e7_counts b
    rw [hn,he]
    exact E.pos _
  · intro b
    obtain ⟨hn,he,hs⟩ := e7_counts b
    rw [hn,he,hs]
    exact E.bound _

theorem e8_good : e8.Good := by
  constructor
  · intro b
    obtain ⟨hn,he,_⟩ := e8_counts b
    rw [hn,he]
    exact E.pos _
  · intro b
    obtain ⟨hn,he,hs⟩ := e8_counts b
    rw [hn,he,hs]
    exact E.bound _

theorem e7_balanced : e7.Balanced e7.ranks := by
  intro b
  simp [pair,ranks,sign,e7,Fin.sum_univ_succ]
  ring

theorem e8_balanced : e8.Balanced e8.ranks := by
  intro b
  simp [pair,ranks,sign,e8,Fin.sum_univ_succ]
  ring

abbrev DNode (k : ℕ) := (Fin (k+1) × Bool) ⊕ Bool
abbrev DLink (k : ℕ) := (Fin (k+1) ⊕ Fin k) ⊕ Bool

/-- The chain contains k+1 orthogonal-symplectic pairs. The remaining
two vertices are the orthogonal prongs, also when the diagram is D₄. -/
def evenD (k : ℕ) : Diagram (DNode k) (DLink k) where
  sp := Sum.elim Prod.snd (fun _ => false)
  rank := Sum.elim (fun p => 2*(p.1.val+1)) (fun _ => k+2)
  left := Sum.elim
    (Sum.elim (fun i => .inl (i,true)) (fun j => .inl (j.castSucc,true)))
    (fun _ => .inl (Fin.last k,true))
  right := Sum.elim
    (Sum.elim (fun i => .inl (i,false)) (fun j => .inl (j.succ,false))) Sum.inr
  hl := by rintro ((_|_)|_) <;> rfl
  hr := by rintro ((_|_)|_) <;> rfl

namespace Arm

def tail {k : ℕ} (b : DNode (k+1) → ℤ) : DNode k → ℤ :=
  Sum.elim (fun p => b (.inl (p.1.succ,p.2))) (fun j => b (.inr j))

def encode : (k : ℕ) → (DNode k → ℤ) → D
  | 0,b => D.step (b (.inl (0,false))) (b (.inl (0,true)))
      (.fork (b (.inr false)) (b (.inr true)))
  | k+1,b => D.step (b (.inl (0,false))) (b (.inl (0,true))) (encode k (tail b))

theorem head (k : ℕ) (b : DNode k → ℤ) :
    (encode k b).head = b (.inl (0,false)) := by
  cases k <;> rfl

theorem counts (k : ℕ) (b : DNode k → ℤ) :
    (evenD k).nodes b = (encode k b).nodes ∧
    (evenD k).edges b = (encode k b).edges ∧
    (evenD k).sign b = (encode k b).sign := by
  induction k with
  | zero =>
    simp [evenD,nodes,edges,sign,encode,D.nodes,D.edges,D.sign,D.head,
      Fintype.sum_sum_type,Fintype.sum_prod_type]
    refine ⟨?_,?_,?_⟩ <;> ring
  | succ k ih =>
    obtain ⟨hn,he,hs⟩ := ih (tail b)
    rw [encode,D.nodes,D.edges,D.sign,head,← hn,← he,← hs]
    simp only [evenD,nodes,edges,sign,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,tail]
    constructor
    · rw [Fin.sum_univ_succ]
      ring
    constructor
    · rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n := k) (f := fun j =>
        b (.inl (j.castSucc,true)) * b (.inl (j.succ,false)))]
      simp [Fin.succ_last]
      ring
    · rw [Fin.sum_univ_succ]
      simp only [ite_true,Bool.false_eq_true,ite_false]
      ring

end Arm

theorem evenD_good (k : ℕ) : (evenD k).Good := by
  constructor
  · intro b
    obtain ⟨hn,he,_⟩ := Arm.counts k b
    rw [hn,he]
    exact D.pos _
  · intro b
    obtain ⟨hn,he,hs⟩ := Arm.counts k b
    rw [hn,he,hs]
    exact D.bound _

namespace Arm

/-- The outermost pair has half-dimension p, and the two prongs have
half-dimension f. Removing a pair increases p by two. -/
def weights (k : ℕ) (p f : ℤ) : DNode k → ℤ :=
  Sum.elim (fun i => p + 2*(i.1.val : ℤ)) (fun _ => f)

theorem pairing (k : ℕ) (p f : ℤ) (h : 2*f = p + 2*(k:ℤ) + 2) (b : DNode k → ℤ) :
    (evenD k).pair (weights k p f) b =
      2*(evenD k).sign b + (p-2) * b (.inl (0,false)) := by
  induction k generalizing p with
  | zero =>
    simp [evenD,pair,sign,weights,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Nat.cast_zero] at h
    linear_combination (b (.inr false) + b (.inr true) - b (.inl (0,true)))*h
  | succ k ih =>
    have hh := ih (p+2) (by omega) (tail b)
    have he : tail (weights (k+1) p f) = weights k (p+2) f := by
      funext i
      rcases i with ⟨i,c⟩|c
      · simp [tail,weights]
        ring
      · rfl
    rw [← he] at hh
    simp only [evenD,pair,sign,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,tail,ite_true,Bool.false_eq_true,ite_false] at hh ⊢
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n := k+1),Fin.sum_univ_succ (n := k+1)]
    rw [Fin.sum_univ_succ (n := k) (f := fun j =>
      weights (k+1) p f (.inl (j.castSucc,true)) * b (.inl (j.succ,false)) +
      b (.inl (j.castSucc,true)) * weights (k+1) p f (.inl (j.succ,false)))]
    simp [weights,Fin.succ_last] at hh ⊢
    linarith only [hh]

theorem ranks_eq (k : ℕ) : (evenD k).ranks = weights k 2 (k+2) := by
  funext i
  rcases i with ⟨i,c⟩|c
  · simp [ranks,evenD,weights]
    ring
  · simp [ranks,evenD,weights]

theorem encode_weights (k : ℕ) (p f : ℤ) :
    encode k (weights k p f) = Checks.arm (k+1) p f := by
  induction k generalizing p with
  | zero => simp [weights,encode,Checks.arm]
  | succ k ih =>
    have he : tail (weights (k+1) p f) = weights k (p+2) f := by
      funext i
      rcases i with ⟨i,c⟩|c
      · simp [tail,weights]
        ring
      · rfl
    rw [encode,he,ih]
    conv_rhs => rw [Checks.arm]
    simp [weights]

end Arm

theorem evenD_balanced (k : ℕ) : (evenD k).Balanced (evenD k).ranks := by
  intro b
  rw [Arm.ranks_eq,Arm.pairing k 2 _ (by omega),sub_self,zero_mul,add_zero]

end Torus.Graph
