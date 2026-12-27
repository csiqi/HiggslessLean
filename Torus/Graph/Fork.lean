module

public import Torus.Graph.Tripod

@[expose] public section

/-! The two short arms of an even D diagram form the fork. Starting
from its central vertex we adjoin two vertices at a time, so each
step preserves the alternating signs. -/
namespace Torus.Graph.Tripod

private def arm (a b : ℤ) (w : ℕ → ℤ) : ℕ → D
  | 0 => D.step (w 1) (w 0) (D.fork a b)
  | k+1 => D.step (w (2*k+3)) (w (2*k+2)) (arm a b w k)

private theorem arm_head (a b : ℤ) (w : ℕ → ℤ) (k : ℕ) :
    (arm a b w k).head = w (2*k+1) := by
  cases k <;> simp [arm,D.head,Nat.mul_succ]

private theorem arm_data (a b : ℤ) (w : ℕ → ℤ) (k : ℕ) :
    (arm a b w k).nodes = w 0 ^ 2 + a ^ 2 + b ^ 2 + node (2*k+2) w ∧
    (arm a b w k).edges = w 0 * a + w 0 * b + edge (2*k+2) w ∧
    (arm a b w k).sign = -w 0 + a + b + signs (2*k+2) w := by
  induction k with
  | zero =>
    norm_num [arm,D.nodes,D.edges,D.sign,D.head,node,edge,signs]
    constructor
    · ring
    constructor <;> ring
  | succ k ih =>
    obtain ⟨hn,he,hs⟩ := ih
    have even : (-1:ℤ)^(2*k) = 1 := by rw [pow_mul]; simp
    simp only [arm,D.nodes,D.edges,D.sign,arm_head,hn,he,hs,Nat.mul_succ,
      node,edge,signs,show ∀ n : ℕ, n+2-1 = n+1 by intro n; omega]
    norm_num [Finset.sum_range_succ,pow_succ,even]
    constructor
    · ring
    constructor <;> ring

theorem good {p q r : ℕ}
    (h : (p=2 ∧ q=2 ∧ Even r ∧ 2 ≤ r) ∨ (p=2 ∧ q=3 ∧ r=4) ∨ (p=2 ∧ q=3 ∧ r=5))
    (t : ℤ) (u v w : ℕ → ℤ) (hu : u 0 = t) (hv : v 0 = t) (hw : w 0 = t) :
    let n := t^2 + node p u + node q v + node r w
    let e := edge p u + edge q v + edge r w
    (0 < n → e < n) ∧ -t + signs p u + signs q v + signs r w ≤ 2*(n-e) := by
  dsimp only
  rcases h with ⟨rfl,rfl,⟨k,hk⟩,h⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · obtain ⟨m,rfl⟩ : ∃ m, r = 2*m+2 := ⟨k-1,by omega⟩
    let d := arm (u 1) (v 1) w m
    have hp : 0 < d.nodes → d.edges < d.nodes := D.pos d
    have hb : d.sign ≤ 2*(d.nodes - d.edges) := D.bound d
    obtain ⟨hn,he,hs⟩ := arm_data (u 1) (v 1) w m
    dsimp only [d] at hp hb
    rw [hn,he,hw] at hp
    rw [hn,he,hs,hw] at hb
    simpa only [node,edge,signs,show 2-1 = 1 by decide,Finset.sum_range_one,
      Nat.zero_add,hu,hv,pow_zero,one_mul] using And.intro hp hb
  · let z : E := ⟨t,w 1,w 2,w 3,0,v 1,v 2,u 1⟩
    have hp : 0 < z.nodes → z.edges < z.nodes := E.pos z
    have hb : z.sign ≤ 2*(z.nodes - z.edges) := E.bound z
    norm_num [node,edge,signs,Finset.sum_range_succ,hu,hv,hw,E.nodes,E.edges,E.sign,z] at hp hb ⊢
    exact ⟨fun hn => by linarith only [hp (by linarith only [hn])],by linarith only [hb]⟩
  · let z : E := ⟨t,w 1,w 2,w 3,w 4,v 1,v 2,u 1⟩
    have hp : 0 < z.nodes → z.edges < z.nodes := E.pos z
    have hb : z.sign ≤ 2*(z.nodes - z.edges) := E.bound z
    norm_num [node,edge,signs,Finset.sum_range_succ,hu,hv,hw,E.nodes,E.edges,E.sign,z] at hp hb ⊢
    exact ⟨fun hn => by linarith only [hp (by linarith only [hn])],by linarith only [hb]⟩

end Torus.Graph.Tripod
