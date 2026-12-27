module

public import Torus.Graph.Estimate

@[expose] public section

/-! To test necessity, put the proposed multiplicities on one common
charge, either zero or a single nonzero charge. Give every unused
coordinate its own independent charge. Its one-dimensional centralizer
exactly cancels its contribution to the rank. -/
noncomputable section
open Module
open scoped RealInnerProductSpace
namespace Torus.Graph.Diagram
open VI
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]

namespace Witness

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [LinearOrder W] [IsOrderedAddMonoid W]

private theorem basis (J : Type) [Fintype J] (E : OrthonormalBasis J ℝ W) :
    ∃ e : J → W, Function.Injective e ∧ (∀ j, e j ≠ 0) ∧
      (∀ j, 0 ≤ e j) ∧ (∀ t : W, (∀ j, ⟪e j,t⟫ = 0) → t = 0) := by
  classical
  let e := fun j => |E j|
  have hz (j : J) (t : W) : ⟪e j,t⟫ = 0 ↔ ⟪E j,t⟫ = 0 := by
    unfold e
    rcases le_total 0 (E j) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,inner_neg_left,neg_eq_zero]
  have hn (i : J) : ⟪e i,E i⟫ ≠ 0 := by simp [hz]
  refine ⟨e,?_,?_,fun _ => abs_nonneg _,?_⟩
  · intro i j hij
    by_contra h
    apply hn j
    rw [← hij,hz,E.inner_eq_ite,ite_eq_right h]
  · intro j h
    apply hn j
    rw [h,inner_zero_left]
  · intro t ht
    apply E.repr.injective
    apply PiLp.ext
    intro i
    rw [E.repr_apply_apply,map_zero]
    exact (hz i t).mp (ht i)

def All : Prop :=
  ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [LinearOrder W] [IsOrderedAddMonoid W]
    (x : ∀ i, Fin (d.rank i) → W), (∀ t : W, (∀ i j, ⟪x i j,t⟫ = 0) → t = 0) →
    2*(finrank ℝ W : ℤ) +
      (∑ l, freq (tensor (signed (List.ofFn (x (d.left l))))
        (signed (List.ofFn (x (d.right l))))) 0) ≤
    2*(∑ i, freq ((if d.sp i then sym2 else wedge2) (signed (List.ofFn (x i)))) 0)

private theorem list_bound (hall : All d) {J : Type} [Fintype J]
    (e : J → W) (hinj : Function.Injective e) (hnz : ∀ j, e j ≠ 0)
    (hpos : ∀ j, 0 ≤ e j) (hsep : ∀ t : W, (∀ j, ⟪e j,t⟫ = 0) → t = 0)
    (y : N → List W) (hlen : ∀ i, (y i).length = d.rank i)
    (hsub : ∀ i t, t ∈ y i → t = 0 ∨ ∃ j, e j = t)
    (hcover : ∀ j, ∃ i, e j ∈ y i) :
    (finrank ℝ W : ℤ) + 2*d.edges (mult y 0) + (∑ j, d.edges (mult y (e j))) ≤
      2*d.nodes (mult y 0) - d.sign (mult y 0) + ∑ j, d.nodes (mult y (e j)) := by
  let x (i) (j : Fin (d.rank i)) := (y i).get (Fin.cast (hlen i).symm j)
  have he (i) : List.ofFn (x i) = y i := by
    rw [show List.ofFn (x i) = List.ofFn (y i).get from
      (List.ofFn_congr (hlen i) (y i).get).symm,List.ofFn_get]
  have h := hall x (by
    intro t ht
    apply hsep t
    intro j
    obtain ⟨i,hij⟩ := hcover j
    rw [← he i] at hij
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp hij
    rw [← hk,ht])
  let s := Finset.univ.image e
  have hs : 0 ∉ s := by simp [s,hnz]
  have hy (i t) (h : t ∈ y i) : t ∈ insert (0:W) s := by
    simpa [s] using hsub i t h
  have hn (i t) (h : t ∈ y i) : 0 ≤ t := by
    rcases hsub i t h with rfl | ⟨j,rfl⟩
    · exact le_rfl
    · exact hpos _
  simp_rw [he] at h
  rw [d.matter_count y hs hy hn,d.gauge_count y hs hy hn,
      Finset.sum_image hinj.injOn,Finset.sum_image hinj.injOn] at h
  omega

private theorem unit_count [DecidableEq N] (k : N) :
    let b : N → ℤ := fun i => if i = k then 1 else 0
    d.nodes b = 1 ∧ d.edges b = 0 := by
  constructor
  · simp [nodes,ite_pow]
  · apply Finset.sum_eq_zero
    intro l _
    by_cases h : d.left l = k
    · have he : d.right l ≠ k := by
        intro h'
        have c := d.hr l
        rw [h', ← h,d.hl] at c
        contradiction
      simp [he]
    · simp [h]

private theorem right_count [DecidableEq N] {r : N → ℕ} {k : ℕ}
    (e : Fin k ⊕ (Σ i, Fin (r i)) → W) (hinj : Function.Injective e)
    (z : W) (hz : ∀ j, z ≠ e (.inr j))
    (b : N → ℤ) (t : Σ i, Fin (r i)) :
    mult (fun i => List.replicate (b i).toNat z ++
      List.ofFn (fun j => e (.inr ⟨i,j⟩))) (e (.inr t)) =
      fun i => if i = t.1 then 1 else 0 := by
  funext i
  rw [mult, freq_count,List.count_append,List.count_replicate]
  simp only [beq_iff_eq,hz,ite_false,zero_add]
  rcases t with ⟨l,j⟩
  change _ = if i = l then 1 else 0
  by_cases h : i = l
  · subst i
    have inj : Function.Injective (fun a : Fin (r l) => e (.inr ⟨l,a⟩)) := by
      intro a c he
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hinj he))).2
    rw [List.count_eq_one_of_mem (List.nodup_ofFn.mpr inj) (List.mem_ofFn.mpr ⟨j,rfl⟩)]
    simp
  · have hne : e (.inr ⟨l,j⟩) ∉ List.ofFn (fun a : Fin (r i) => e (.inr ⟨i,a⟩)) := by
      intro hm
      obtain ⟨a,ha⟩ := List.mem_ofFn.mp hm
      exact h (Sigma.mk.inj (Sum.inr.inj (hinj ha))).1
    rw [List.count_eq_zero.mpr hne]
    simp [h]

private theorem leading_count (z w : W) (b : ℤ) (hb : 0 ≤ b)
    (l : List W) (hl : w ∉ l) :
    freq (List.replicate b.toNat z ++ l) w = if z = w then b else 0 := by
  rw [freq_count,List.count_append,List.count_eq_zero.mpr hl,List.count_replicate]
  by_cases h : z = w <;> simp [h,Int.toNat_of_nonneg hb]

private theorem common_bound (hall : All d) (b : N → ℤ) (hb : d.InBox b)
    (k : ℕ) (hk : k ≤ 1) (hp : k ≠ 0 → 0 < d.nodes b) :
    (k : ℤ) + 2*d.edges (if k = 0 then b else 0) + (k : ℤ)*d.edges b ≤
      2*d.nodes (if k = 0 then b else 0) - d.sign (if k = 0 then b else 0) +
      (k : ℤ)*d.nodes b := by
  classical
  let r := fun i => d.rank i - (b i).toNat
  let J := Fin k ⊕ (Σ i, Fin (r i))
  let W := EuclideanSpace ℝ J
  let := lexOrder W
  let := lexCompat W
  obtain ⟨e,hinj,hnz,hpos,hsep⟩ := basis J (EuclideanSpace.basisFun J ℝ)
  let z : W := if h : k = 0 then 0 else e (.inl ⟨0,Nat.pos_of_ne_zero h⟩)
  have hz : ∀ j, z ≠ e (.inr j) := by
    intro j
    unfold z
    split
    · exact (hnz _).symm
    · exact hinj.ne Sum.inl_ne_inr
  have he (u : Fin k) : z = e (.inl u) := by
    unfold z
    split
    · have := u.isLt; omega
    · congr 2
      exact Fin.ext (by simp; omega)
  let y (i : N) : List W := List.replicate (b i).toNat z ++
    List.ofFn (fun j => e (.inr ⟨i,j⟩))
  have hlen (i : N) : (y i).length = d.rank i := by
    have hi := hb i
    simp only [y,List.length_append,List.length_replicate,List.length_ofFn,r]
    omega
  have hsub (i t) (h : t ∈ y i) : t = 0 ∨ ∃ j, e j = t := by
    rcases List.mem_append.mp h with hr | hr
    · rw [(List.mem_replicate.mp hr).2]
      unfold z
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨_,rfl⟩
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      exact Or.inr ⟨_,rfl⟩
  have hcover : ∀ j, ∃ i, e j ∈ y i := by
    rintro (u|⟨i,j⟩)
    · have hu := hp (by have := u.isLt; omega)
      obtain ⟨i,hi⟩ : ∃ i, (b i).toNat ≠ 0 := by
        by_contra! hn
        have hz (i : N) : b i = 0 := by
          have := hn i
          have := hb i
          omega
        simp [nodes,hz] at hu
      exact ⟨i,List.mem_append_left _ (List.mem_replicate.mpr ⟨hi,(he u).symm⟩)⟩
    · exact ⟨i,List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩
  have h := list_bound d hall e hinj hnz hpos hsep y hlen hsub hcover
  have hm (w : W) (hw : ∀ t, w ≠ e (.inr t)) :
      mult y w = if z = w then b else 0 := by
    funext i
    have hnot : w ∉ List.ofFn (fun j : Fin (r i) => e (.inr ⟨i,j⟩)) := by
      intro h'
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp h'
      exact hw _ hj.symm
    rw [mult]
    unfold y
    rw [leading_count z w _ (hb i).1 _ hnot]
    split <;> rfl
  have hm0 : mult y (0:W) = if k = 0 then b else 0 := by
    rw [hm 0 (fun t => (hnz _).symm)]
    by_cases h0 : k = 0
    · simp [z,h0]
    · simp [z,h0,hnz]
  have hml (u : Fin k) : mult y (e (.inl u)) = b := by
    rw [← he u,hm _ hz,ite_eq_left rfl]
  have hmr (t : Σ i, Fin (r i)) :
      d.nodes (mult y (e (.inr t))) = 1 ∧ d.edges (mult y (e (.inr t))) = 0 := by
    rw [show mult y (e (.inr t)) = _ from right_count e hinj z hz b t]
    exact unit_count d t.1
  rw [finrank_euclideanSpace,Fintype.card_sum,hm0,
    Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simp only [hml,fun t => (hmr t).1,fun t => (hmr t).2,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add] at h
  linarith only [h]

end Witness

theorem bounded_of_all (hall :
    ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [FiniteDimensional ℝ W] [LinearOrder W] [IsOrderedAddMonoid W]
      (x : ∀ i, Fin (d.rank i) → W), (∀ t : W, (∀ i j, ⟪x i j,t⟫ = 0) → t = 0) →
      2*(finrank ℝ W : ℤ) +
        (∑ l, freq (tensor (signed (List.ofFn (x (d.left l))))
          (signed (List.ofFn (x (d.right l))))) 0) ≤
      2*(∑ i, freq ((if d.sp i then sym2 else wedge2) (signed (List.ofFn (x i)))) 0)) :
    d.BoundedGood := by
  constructor
  · intro b hb hp
    have h := Witness.common_bound d hall b hb 1 le_rfl (fun _ => hp)
    simp [nodes,edges,sign] at h
    unfold nodes edges
    omega
  · intro b hb
    have h := Witness.common_bound d hall b hb 0 (by decide) (by simp)
    simp only [ite_true, Nat.cast_zero, zero_mul, zero_add, add_zero] at h
    linarith only [h]

end Torus.Graph.Diagram
