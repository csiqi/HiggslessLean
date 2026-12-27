module

public import Torus.Graph.Basic
public import Torus.Characters

@[expose] public section

/-! For each positive restricted character, collect its multiplicities
at all vertices into a single vector. A nonzero vector costs at least
one unit of the quadratic form. This pays for at most one Cartan
direction. The zero character contributes a separate signed bound. -/

noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Torus.Graph.Diagram
open VI
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]

def InBox (b : N → ℤ) := ∀ i, 0 ≤ b i ∧ b i ≤ (d.rank i : ℤ)

def BoundedGood : Prop :=
  (∀ b, d.InBox b → 0 < d.nodes b → d.edges b < d.nodes b) ∧
  (∀ b, d.InBox b → d.sign b ≤ 2*(d.nodes b - d.edges b))

theorem bounded_of_good (h : d.Good) : d.BoundedGood :=
  ⟨fun b _ => h.1 b, fun b _ => h.2 b⟩

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [LinearOrder W] [IsOrderedAddMonoid W]

def mult (y : N → List W) (w : W) (i : N) := freq (y i) w

theorem freq_count (l : List W) (w : W) : freq l w = (l.count w : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = w <;> simp [h,δ,ih,add_comm]

theorem mult_box (y : N → List W) (hlen : ∀ i, (y i).length = d.rank i)
    (w : W) : d.InBox (mult y w) := by
  intro i
  refine ⟨freq_nonneg _ _,?_⟩
  rw [mult,freq_count,← hlen]
  exact Int.ofNat_le.mpr List.count_le_length

private theorem same_split (x y : List W) {s : Finset W} (hs : 0 ∉ s)
    (hy : ∀ t ∈ y, t ∈ insert (0 : W) s) :
    samePairs x y = freq x 0 * freq y 0 + ∑ t ∈ s, freq x t * freq y t := by
  rw [samePairs,integrate _ _ _ hy,Finset.sum_insert hs]

theorem gauge_count (y : N → List W) {s : Finset W} (hs : 0 ∉ s)
    (hy : ∀ i t, t ∈ y i → t ∈ insert (0 : W) s)
    (hn : ∀ i t, t ∈ y i → 0 ≤ t) :
    (∑ i, freq ((if d.sp i then sym2 else wedge2) (signed (y i))) 0) =
      2*d.nodes (mult y 0) - d.sign (mult y 0) +
      ∑ w ∈ s, d.nodes (mult y w) := by
  unfold nodes sign mult
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_comm (s := s),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pow_two]
  cases h : d.sp i
  · simp only [Bool.false_eq_true,ite_false]
    rw [wedge2_zero _ (hn i), roots_eq, same_split _ _ hs (hy i)]
    ring
  · simp only [ite_true]
    rw [sym2_zero _ (hn i), roots_eq, same_split _ _ hs (hy i)]
    ring

theorem matter_count (y : N → List W) {s : Finset W} (hs : 0 ∉ s)
    (hy : ∀ i t, t ∈ y i → t ∈ insert (0 : W) s)
    (hn : ∀ i t, t ∈ y i → 0 ≤ t) :
    (∑ l, freq (tensor (signed (y (d.left l))) (signed (y (d.right l)))) 0) =
      2 * (2*d.edges (mult y 0) + ∑ w ∈ s, d.edges (mult y w)) := by
  unfold edges mult
  rw [Finset.mul_sum,Finset.sum_comm (s := s),← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tensor_zero _ _ (hn _) (hn _), bifund_eq, same_split _ _ hs (hy _)]
  ring

theorem rank_bound (x : ∀ i, Fin (d.rank i) → W)
    (sep : ∀ t : W, (∀ i j, ⟪x i j,t⟫ = 0) → t = 0)
    (s : Finset W) (hs : ∀ i j, |x i j| ∈ insert (0:W) s) :
    (finrank ℝ W : ℤ) ≤ (s.card : ℤ) := by
  have h : span ℝ (s : Set W) = ⊤ := by
    apply orthogonal_eq_bot_iff.mp
    refine eq_bot_iff.mpr ?_
    intro t ht
    apply sep t
    intro i j
    have he : ⟪|x i j|,t⟫ = 0 := by
      rcases Finset.mem_insert.mp (hs i j) with hz | hm
      · rw [hz,inner_zero_left]
      · exact (mem_orthogonal _ _).mp ht _ (subset_span (show |x i j| ∈ (s : Set W) from hm))
    rcases le_total 0 (x i j) with hn|hn
    · rwa [abs_of_nonneg hn] at he
    · rwa [abs_of_nonpos hn,inner_neg_left,neg_eq_zero] at he
  have he := finrank_span_le_card (R := ℝ) (s : Set W)
  rw [h,finrank_top,Finset.toFinset_coe] at he
  exact Int.ofNat_le.mpr he

theorem estimate_bounded (hd : d.BoundedGood)
    (x : ∀ i, Fin (d.rank i) → W)
    (sep : ∀ t : W, (∀ i j, ⟪x i j,t⟫ = 0) → t = 0) :
    2*(finrank ℝ W : ℤ) +
      (∑ l, freq (tensor (signed (List.ofFn (x (d.left l))))
        (signed (List.ofFn (x (d.right l))))) 0) ≤
    2*(∑ i, freq ((if d.sp i then sym2 else wedge2) (signed (List.ofFn (x i)))) 0) := by
  let y := fun i => (List.ofFn (x i)).map abs
  let all := Finset.univ.biUnion fun i => (y i).toFinset
  let s := all.erase 0
  have hs : 0 ∉ s := Finset.notMem_erase _ _
  have hn (i t) (h : t ∈ y i) : 0 ≤ t := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact abs_nonneg _
  have hy (i t) (h : t ∈ y i) : t ∈ insert (0:W) s := by
    by_cases ht : t = 0
    · simp [ht]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ht,Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr h⟩⟩)
  have hb := d.mult_box y (by simp [y])
  have hr := d.rank_bound x sep s (fun i j => hy i _
    (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  have hm (w) (hw : w ∈ s) : 1 + d.edges (mult y w) ≤ d.nodes (mult y w) := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hw).2
    have hp : 0 < mult y w i := by
      rw [mult,freq_count]
      exact Int.natCast_pos.mpr (List.count_pos_iff.mpr (List.mem_toFinset.mp hi))
    have hpos : 0 < d.nodes (mult y w) :=
      lt_of_lt_of_le (pow_pos hp 2)
        (Finset.single_le_sum (f := fun j => (mult y w j)^2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
    linarith only [hd.1 _ (hb w) hpos]
  have ht := Finset.sum_le_sum hm
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  have h1 (i : N) :
      freq ((if d.sp i then sym2 else wedge2) (signed (List.ofFn (x i)))) 0 =
      freq ((if d.sp i then sym2 else wedge2) (signed (y i))) 0 := by
    have h : (signed (List.ofFn (x i))).Perm (signed (y i)) := signed_abs _
    split
    · exact freq_perm (sym2_perm h) _
    · exact freq_perm (wedge2_perm h) _
  have h2 (l : L) :
      freq (tensor (signed (List.ofFn (x (d.left l))))
        (signed (List.ofFn (x (d.right l))))) 0 =
      freq (tensor (signed (y (d.left l))) (signed (y (d.right l)))) 0 :=
    freq_perm (tensor_perm (signed_abs _) (signed_abs _)) _
  simp_rw [h1,h2]
  rw [d.matter_count y hs hy hn,d.gauge_count y hs hy hn]
  linarith only [hr,ht,hd.2 _ (hb 0)]

theorem estimate (hd : d.Good)
    (x : ∀ i, Fin (d.rank i) → W)
    (sep : ∀ t : W, (∀ i j, ⟪x i j,t⟫ = 0) → t = 0) :
    2*(finrank ℝ W : ℤ) +
      (∑ l, freq (tensor (signed (List.ofFn (x (d.left l))))
        (signed (List.ofFn (x (d.right l))))) 0) ≤
    2*(∑ i, freq ((if d.sp i then sym2 else wedge2) (signed (List.ofFn (x i)))) 0) :=
  d.estimate_bounded (d.bounded_of_good hd) x sep

end Torus.Graph.Diagram
