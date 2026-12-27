module

public import Torus.Graph.Basic

@[expose] public section

/-! The two quadratic bounds descend along subdiagrams, even if
the subdiagram has a different rank assignment. Reversing the colors
changes the sign of the linear term, which we can absorb by negating
the test vector. -/
namespace Torus.Graph.Diagram

set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {N L P Q : Type} (d : Diagram N L) (e : Diagram P Q)

def Embeds : Prop :=
  ∃ (f : N → P) (g : L → Q), Function.Injective f ∧ Function.Injective g ∧
    ((∀ i, e.sp (f i) = d.sp i) ∨ (∀ i, e.sp (f i) = !d.sp i)) ∧
    ∀ l, (e.left (g l) = f (d.left l) ∧ e.right (g l) = f (d.right l)) ∨
      (e.left (g l) = f (d.right l) ∧ e.right (g l) = f (d.left l))

def relabel (r : N → ℕ) (flip : Bool) : Diagram N L where
  sp i := if flip then !d.sp i else d.sp i
  rank := r
  left := if flip then d.right else d.left
  right := if flip then d.left else d.right
  hl := by intro l; cases flip <;> simp [d.hr,d.hl]
  hr := by intro l; cases flip <;> simp [d.hr,d.hl]

theorem relabel_embeds (r : N → ℕ) (flip : Bool) : (d.relabel r flip).Embeds d := by
  refine ⟨id,id,Function.injective_id,Function.injective_id,?_,?_⟩
  · cases flip
    · exact Or.inl fun _ => rfl
    · exact Or.inr fun _ => by simp [relabel]
  · intro l
    cases flip
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

variable [Fintype N] [Fintype L] [Fintype P] [Fintype Q]

private theorem extend_nonneg (h : d.Embeds e) (b : N → ℤ) (hb : ∀ i, 0 ≤ b i) :
    ∃ c : P → ℤ, e.nodes c = d.nodes b ∧ d.edges b ≤ e.edges c ∧
      (e.sign c = d.sign b ∨ e.sign c = -d.sign b) := by
  classical
  obtain ⟨f,g,hf,hg,hs,he⟩ := h
  let c := Function.extend f b (fun _ => 0)
  have hc (i) : c (f i) = b i := hf.extend_apply _ _ i
  have hz (j : P) (hj : ¬ ∃ i, f i = j) : c j = 0 := Function.extend_apply' _ _ _ hj
  have hn (j : P) : 0 ≤ c j := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [hc]
      exact hb _
    · rw [hz j hj]
  refine ⟨c,?_,?_,?_⟩
  · unfold nodes
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_]
    · rw [Finset.sum_image hf.injOn]
      simp_rw [hc]
    · intro j _ hj
      rw [hz j (by simpa using hj),zero_pow (by decide : 2 ≠ 0)]
  · have hu : (∑ l ∈ Finset.univ.image g, c (e.left l) * c (e.right l)) ≤ e.edges c :=
      Finset.sum_le_univ_sum_of_nonneg fun l => mul_nonneg (hn _) (hn _)
    rw [Finset.sum_image hg.injOn] at hu
    refine le_trans (le_of_eq ?_) hu
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases he l with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,hc,hc]
    rw [mul_comm]
  · have eq : e.sign c = ∑ i, if e.sp (f i) then -b i else b i := by
      unfold sign
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_]
      · rw [Finset.sum_image hf.injOn]
        simp_rw [hc]
      · intro j _ hj
        simp [hz j (by simpa using hj)]
    rcases hs with hs|hs
    · left; rw [eq,sign]; simp_rw [hs]
    · right
      rw [eq,sign,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs i]
      cases d.sp i <;> simp

private theorem nonneg_bounds (h : d.Embeds e) (he : e.Good)
    (b : N → ℤ) (hb : ∀ i, 0 ≤ b i) :
    (0 < d.nodes b → d.edges b < d.nodes b) ∧
      d.sign b ≤ 2*(d.nodes b - d.edges b) ∧
      -d.sign b ≤ 2*(d.nodes b - d.edges b) := by
  obtain ⟨c,hn,hl,hs⟩ := d.extend_nonneg e h b hb
  have hm : e.sign (-c) = - e.sign c := by
    rw [sign,sign,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases e.sp i <;> simp
  have h₂ := he.2 c
  have h₃ := he.2 (-c)
  rw [hm,show e.nodes (-c) = e.nodes c by simp [nodes],
      show e.edges (-c) = e.edges c by simp [edges]] at h₃
  have h₁ := he.1 c
  rcases hs with hs|hs <;> omega

/-- Extra edges increase the edge sum on nonnegative vectors. To preserve
the signed bound for an arbitrary vector, separate its positive and
negative parts. Their mixed terms in the edge sum are nonpositive. -/
theorem good_of_embeds (h : d.Embeds e) (he : e.Good) : d.Good := by
  constructor
  · intro b hb
    let a := fun i => |b i|
    have hn : d.nodes a = d.nodes b := by simp [nodes,a]
    have hl : d.edges b ≤ d.edges a := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [show a (d.left l) * a (d.right l) = |b (d.left l) * b (d.right l)| by
        rw [abs_mul]]
      exact le_abs_self _
    have hu := (d.nonneg_bounds e h he a (fun _ => abs_nonneg _)).1
    omega
  · intro b
    let p := fun i => max (b i) 0
    let q := fun i => max (-b i) 0
    have hp (i) : 0 ≤ p i := le_max_right _ _
    have hq (i) : 0 ≤ q i := le_max_right _ _
    have diff (i) : b i = p i - q i := by unfold p q; omega
    have hn : d.nodes b = d.nodes p + d.nodes q := by
      rw [nodes,nodes,nodes,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (b i) with hi|hi
      · simp [p,q,max_eq_left hi,max_eq_right (neg_nonpos.mpr hi)]
      · simp [p,q,max_eq_right hi,max_eq_left (neg_nonneg.mpr hi)]
    have hs : d.sign b = d.sign p - d.sign q := by
      rw [sign,sign,sign,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diff i]
      split <;> ring
    have hl : d.edges b ≤ d.edges p + d.edges q := by
      rw [edges,edges,edges,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [diff (d.left l),diff (d.right l)]
      linarith only [mul_nonneg (hp (d.left l)) (hq (d.right l)),
        mul_nonneg (hq (d.left l)) (hp (d.right l))]
    linarith only [hn,hs,hl,(d.nonneg_bounds e h he p hp).2.1,
      (d.nonneg_bounds e h he q hq).2.2]

theorem relabel_good (h : d.Good) (r : N → ℕ) (flip : Bool) : (d.relabel r flip).Good :=
  (d.relabel r flip).good_of_embeds d (d.relabel_embeds r flip) h

end Torus.Graph.Diagram
