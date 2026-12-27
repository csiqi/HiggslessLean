module

public import Torus.Graph.Basic

@[expose] public section

/-! We pair the balance equations with an arbitrary integral vector.
The same quadratic form that controls the charged blocks then gives
uniqueness of the balanced ranks. -/
namespace Torus.Graph.Diagram
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

def ranks (i : N) : ℤ := d.rank i

def pair (a b : N → ℤ) :=
  2*(∑ i, a i * b i) -
    ∑ l, (a (d.left l) * b (d.right l) + b (d.left l) * a (d.right l))

def Balanced (a : N → ℤ) : Prop := ∀ b, d.pair a b = 2*d.sign b

def neighbors [DecidableEq N] (a : N → ℤ) (i : N) : ℤ :=
  ∑ l, ((if d.left l = i then a (d.right l) else 0) +
         (if d.right l = i then a (d.left l) else 0))

theorem Balanced.at_node [DecidableEq N] {a : N → ℤ} (h : d.Balanced a) (i : N) :
    d.neighbors a i = 2*a i + (if d.sp i then 2 else -2) := by
  let b : N → ℤ := fun j => if j = i then 1 else 0
  have hn : (∑ j, a j * b j) = a i := by simp [b]
  have he : (∑ l, (a (d.left l) * b (d.right l) + b (d.left l) * a (d.right l))) =
      d.neighbors a i := by
    unfold neighbors
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [b,add_comm]
  have hs : d.sign b = if d.sp i then -1 else 1 := by
    unfold sign
    rw [Finset.sum_eq_single i]
    · simp [b]
    · intro j _ hj
      simp [b,hj]
    · simp
  have eq := h b
  rw [pair,hn,he,hs] at eq
  split <;> split at eq <;> first | contradiction | omega

theorem pair_sub (a b c : N → ℤ) :
    d.pair (a-b) c = d.pair a c - d.pair b c := by
  unfold pair
  simp only [Pi.sub_apply,sub_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem pair_self (a : N → ℤ) : d.pair a a = 2*(d.nodes a - d.edges a) := by
  simp only [pair,nodes,edges,pow_two,Finset.sum_add_distrib]
  ring

theorem balanced_unique (hd : d.Good) {a b : N → ℤ}
    (ha : d.Balanced a) (hb : d.Balanced b) : a = b := by
  have h : 2 * (d.nodes (a-b) - d.edges (a-b)) = 0 := by
    rw [← d.pair_self,d.pair_sub,ha,hb,sub_self]
  funext i
  by_contra hne
  have hi : 0 < d.nodes (a-b) := by
    have hne' : (a-b) i ≠ 0 := sub_ne_zero.mpr hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hne')
      (Finset.single_le_sum (f := fun j => (a-b) j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ _))
  linarith only [hd.1 _ hi,h]

end Torus.Graph.Diagram
