module

public import Torus.Graph.Forks

@[expose] public section

/-! Along any edge leaving a fork in a balanced Higgsless diagram, the
rank corrected for the color must decrease. To see this we start a test
vector with a two at the fork and a one on each of two branches. Its
quadratic form is at most two. If the corrected rank fails to decrease
along a third branch, we can continue adding twos indefinitely. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

def level (i : N) : ℤ := d.ranks i + if d.sp i then 1 else 0

theorem Joins.distinct {d : Diagram N L} {l : L} {i j : N}
    (h : d.Joins l i j) : i ≠ j := by
  have he := h.opposite
  rintro rfl
  cases hi : d.sp i <;> simp [hi] at he

namespace Advance
variable [DecidableEq N] {b : N → ℤ} {i j k : N} {e f g : L}

def share (b : N → ℤ) (i : N) (l : L) :=
  (if d.left l = i then b (d.right l) else 0) +
  (if d.right l = i then b (d.left l) else 0)

theorem share_nonneg (hb : d.InBox b) (i : N) (l : L) : 0 ≤ share d b i l := by
  have h := (hb (d.left l)).1
  have k := (hb (d.right l)).1
  unfold share
  split_ifs <;> omega

theorem share_eq (b : N → ℤ) (h : d.Joins e i j) : share d b i e = b j := by
  have hn := h.distinct.symm
  rcases h with ⟨e,f⟩ | ⟨e,f⟩ <;> simp [share,e,f,hn]

theorem one (hb : d.InBox b) (he : d.Joins e i j) :
    b j ≤ d.neighbors b i := by
  rw [← share_eq d b he]
  exact Finset.single_le_sum (f := share d b i) (fun l _ => share_nonneg d hb i l)
    (Finset.mem_univ e)

theorem two (hb : d.InBox b) (he : d.Joins e i j) (hf : d.Joins f i k) (hne : e ≠ f) :
    b j + b k ≤ d.neighbors b i := by
  classical
  rw [← share_eq d b he,← share_eq d b hf,← Finset.sum_pair hne]
  exact Finset.sum_le_univ_sum_of_nonneg (share_nonneg d hb i)

theorem three (hb : d.InBox b) (he : d.Joins e i j) (hf : d.Joins f i k)
    {l : N} (hg : d.Joins g i l) (h₁ : e ≠ f) (h₂ : e ≠ g) (h₃ : f ≠ g) :
    b j + (b k + b l) ≤ d.neighbors b i := by
  classical
  have h : (∑ z ∈ ({e,f,g} : Finset L), share d b i z) ≤ d.neighbors b i :=
    Finset.sum_le_univ_sum_of_nonneg (share_nonneg d hb i)
  rwa [Finset.sum_insert (by simp [h₁,h₂]), Finset.sum_pair h₃,
    share_eq d b he, share_eq d b hf, share_eq d b hg] at h

def cost (b : N → ℤ) := d.nodes b - d.edges b

def addAt (b : N → ℤ) (i : N) (v : ℤ) (j : N) := b j + if j = i then v else 0

theorem add_box (hb : d.InBox b) (hi : b i = 0) {v : ℤ} (hv : 0 ≤ v)
    (hr : v ≤ d.ranks i) : d.InBox (addAt b i v) := by
  intro j
  by_cases e : j = i
  · subst j
    simp only [addAt,hi,ite_true,zero_add]
    exact ⟨hv,hr⟩
  · simpa only [addAt,ite_eq_right e,add_zero] using hb j

theorem add_cost (hi : b i = 0) (v : ℤ) :
    cost d (addAt b i v) = cost d b + v^2 - v*d.neighbors b i := by
  have hn (j : N) : addAt b i v j ^ 2 = b j ^ 2 + if j = i then v^2 else 0 := by
    by_cases e : j = i
    · subst j; simp [addAt,hi]
    · simp [addAt,e]
  have he (l : L) : addAt b i v (d.left l) * addAt b i v (d.right l) =
      b (d.left l) * b (d.right l) + v * share d b i l := by
    have hn : d.left l ≠ d.right l := by
      intro h
      have ht := d.hl l
      rw [h,d.hr] at ht
      contradiction
    unfold addAt share
    split_ifs <;> grind
  simp only [cost,nodes,edges,hn,he,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,← Finset.mul_sum]
  change _ - (_ + v*d.neighbors b i) = _
  ring

theorem spare (hd : d.BoundedGood) (hb : d.InBox b) (hi : b i = 0)
    (hr : 1 ≤ d.ranks i) : d.neighbors b i ≤ cost d b := by
  have h : 0 < d.nodes (addAt b i 1) := by
    have he : addAt b i 1 i = 1 := by simp [addAt,hi]
    have le : addAt b i 1 i ^ 2 ≤ d.nodes (addAt b i 1) :=
      Finset.single_le_sum (f := fun j => addAt b i 1 j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [he,one_pow] at le
    omega
  have h' : 0 < cost d (addAt b i 1) :=
    sub_pos.mpr (hd.1 _ (add_box d hb hi (by decide) hr) h)
  rw [add_cost d hi,one_pow,one_mul] at h'
  omega

/-- A mark two with a budget of two can face at most one edge to an
unmarked vertex. The argument also excludes parallel edges. -/
theorem unique (hd : d.BoundedGood) (hb : d.InBox b)
    (hr : ∀ i, 1 ≤ d.ranks i) (hc : cost d b ≤ 2) (hi : b i = 2)
    (he : d.Joins e i j) (hf : d.Joins f i k) (hj : b j = 0) (hk : b k = 0) :
    e = f := by
  by_contra hne
  by_cases h : j = k
  · subst k
    have ht := two d hb he.symm hf.symm hne
    have hs := spare d hd hb hj (hr j)
    omega
  have ht := one d hb he.symm
  have h' := add_box d hb hj (by decide) (hr j)
  have h₁ : addAt b j 1 k = 0 := by simp [addAt,hk,Ne.symm h]
  have h₂ : addAt b j 1 i = 2 := by simp [addAt,hi,he.distinct]
  have hl := one d h' hf.symm
  have hs := spare d hd h' h₁ (hr k)
  rw [add_cost d hj,one_pow,one_mul] at hs
  omega

theorem share_exists (b : N → ℤ) (l : L) (i : N) (h : share d b i l ≠ 0) :
    ∃ j, d.Joins l i j := by
  by_cases h₁ : d.left l = i
  · exact ⟨d.right l,.inl ⟨h₁,rfl⟩⟩
  by_cases h₂ : d.right l = i
  · exact ⟨d.left l,.inr ⟨rfl,h₂⟩⟩
  simp [share,h₁,h₂] at h

theorem outgoing (he : d.Joins e i j) (ht : d.ranks j < d.neighbors d.ranks i) :
    ∃ (f : L) (k : N), f ≠ e ∧ d.Joins f i k := by
  by_contra h
  apply ht.ne
  symm
  change (∑ l,share d d.ranks i l) = _
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _) ?_,share_eq d d.ranks he]
  intro f _ hf
  by_contra hz
  obtain ⟨k,hk⟩ := share_exists d _ f i hz
  exact h ⟨f,k,hf,hk⟩

theorem pair_total (he : d.Joins e i j) (hf : d.Joins f i k) (hne : f ≠ e)
    (hu : ∀ l v, l ≠ e → d.Joins l i v → f = l) :
    d.neighbors d.ranks i = d.ranks j + d.ranks k := by
  classical
  change (∑ l,share d d.ranks i l) = _
  rw [← Finset.sum_subset (Finset.subset_univ {e,f}) ?_,
    Finset.sum_pair hne.symm,share_eq d d.ranks he,share_eq d d.ranks hf]
  intro l _ hl
  by_contra hz
  obtain ⟨v,hv⟩ := share_exists d _ l i hz
  have h : l ≠ e := fun he => hl (by simp [he])
  exact hl (by rw [← hu l v h hv]; simp)

theorem level_le {b : N → ℤ} {i j : N} {e : L} (hd : d.BoundedGood) (hbal : d.Balanced d.ranks)
    (hr : ∀ i, 1 ≤ d.ranks i) (hb : d.InBox b) (hc : cost d b ≤ 2)
    (he : d.Joins e i j) (hi : b i = 0) (hj : b j = 2)
    (hhi : 3 ≤ d.level i) (hme : d.level j ≤ d.level i) : False := by
  have hri : 2 ≤ d.ranks i := by
    unfold level at hhi
    split at hhi <;> omega
  have hti := Balanced.at_node d hbal i
  have hle : d.ranks j < d.neighbors d.ranks i := by
    have hp := hr j
    unfold level at hme
    rw [he.opposite] at hme
    cases h : d.sp i <;> simp only [h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false] at hti hme <;> omega
  have hnew (l : L) (v : N) (hne : l ≠ e) (hl : d.Joins l i v) : b v = 0 := by
    have ht := two d hb he hl hne.symm
    have hs := spare d hd hb hi (hr i)
    have hv := (hb v).1
    omega
  obtain ⟨f,k,hf,hk⟩ := outgoing d he hle
  let c := addAt b i 2
  have hbc : d.InBox c := add_box d hb hi (by decide) hri
  have hcc : cost d c ≤ 2 := by
    have ht := one d hb he
    rw [show c = addAt b i 2 from rfl,add_cost d hi]
    omega
  have hci : c i = 2 := by simp [c,addAt,hi]
  have hcnew (l : L) (v : N) (hne : l ≠ e) (hl : d.Joins l i v) : c v = 0 := by
    simp [c,addAt,hnew l v hne hl,hl.distinct.symm]
  have hck := hcnew f k hf hk
  have hs := pair_total d he hk hf (fun l v hn hl =>
    unique d hd hbc hr hcc hci hk hl hck (hcnew l v hn hl))
  have hnext : d.level i ≤ d.level k := by
    unfold level at hme ⊢
    rw [he.opposite] at hme
    rw [hk.opposite]
    cases h : d.sp i <;> simp only [h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false] at hti hme ⊢ <;> omega
  exact level_le hd hbal hr hbc hcc hk.symm hck hci (hhi.trans hnext) hnext
termination_by (∑ v, (d.ranks v - b v)).toNat
decreasing_by
  have h₁ : 0 ≤ ∑ v, (d.ranks v - c v) :=
    Finset.sum_nonneg fun v _ => sub_nonneg.mpr (hbc v).2
  have h₂ : (∑ v, (d.ranks v - c v)) = (∑ v, (d.ranks v - b v)) - 2 := by
    simp only [c,addAt,←sub_sub,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true]
  change (∑ v, (d.ranks v - c v)).toNat < (∑ v, (d.ranks v - b v)).toNat
  rw [Int.toNat_lt_toNat (by omega)]
  omega

theorem start (i : N) (v : ℤ) (hh : 0 ≤ v) (hr : v ≤ d.ranks i) :
    d.InBox (addAt 0 i v) ∧ cost d (addAt 0 i v) = v^2 := by
  have hz : d.InBox 0 := fun _ => ⟨le_rfl,Int.natCast_nonneg _⟩
  refine ⟨add_box d hz rfl hh hr,?_⟩
  rw [add_cost d (b := 0) (i := i) rfl]
  simp [cost,nodes,edges,neighbors]

theorem distinct (hd : d.BoundedGood) (hr : ∀ i, 1 ≤ d.ranks i)
    (he : d.Joins e i j) (hf : d.Joins f i k) (hne : e ≠ f) : j ≠ k := by
  rintro rfl
  obtain ⟨hb,hc⟩ := start d i 1 (by decide) (hr i)
  have h₁ := two d hb he.symm hf.symm hne
  have h₂ := spare d hd hb (i := j) (by simp [addAt,he.distinct.symm]) (hr j)
  simp only [addAt,ite_true,Pi.zero_apply,zero_add] at h₁ h₂ hc
  omega

end Advance
open Advance

theorem fork_decrease (hd : d.model.Higgsless) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i)
    {i j k l : N} {e f g : L} (he : d.Joins e i j) (hf : d.Joins f i k)
    (hg : d.Joins g i l) (h₁ : e ≠ f) (h₂ : e ≠ g) (h₃ : f ≠ g) :
    d.level j < d.level i := by
  classical
  have hd' := d.criterion.mp hd
  have h := d.high_fork hb hr he hf hg h₁ h₂ h₃
  have hhi : 3 ≤ d.level i := by
    unfold high at h
    unfold level ranks
    split at h <;> split <;> first | contradiction | omega
  have hi : 2 ≤ d.ranks i := by unfold level at hhi; split at hhi <;> omega
  have hp (v : N) : 1 ≤ d.ranks v := by
    have ht := hr v
    unfold ranks
    split at ht <;> omega
  have hjk := Advance.distinct d hd' hp he hf h₁
  have hjl := Advance.distinct d hd' hp he hg h₂
  have hkl := Advance.distinct d hd' hp hf hg h₃
  let b := addAt 0 i 2
  let c := addAt b k 1
  let a := addAt c l 1
  obtain ⟨hbb,hbc⟩ := start d i 2 (by decide) hi
  have hbk : b k = 0 := by simp [b,addAt,hf.distinct.symm]
  have hcb : d.InBox c := add_box d hbb hbk (by decide) (hp k)
  have hcl : c l = 0 := by simp [c,b,addAt,hg.distinct.symm,hkl.symm]
  have hab : d.InBox a := add_box d hcb hcl (by decide) (hp l)
  have haj : a j = 0 := by simp [a,c,b,addAt,he.distinct.symm,hjk,hjl]
  have hbi : b i = 2 := by simp [b,addAt]
  have hci : c i = 2 := by simp [c,addAt,hf.distinct,hbi]
  have hai : a i = 2 := by simp [a,addAt,hg.distinct,hci]
  have hac : cost d a ≤ 2 := by
    have ht := one d hbb hf.symm
    have hs := one d hcb hg.symm
    change cost d b = _ at hbc
    change b i ≤ d.neighbors b k at ht
    rw [show a = addAt c l 1 from rfl,add_cost d hcl]
    have hcc : cost d c = _ := add_cost d hbk 1
    omega
  exact lt_of_not_ge fun hm => level_le d hd' hb hp hab hac he.symm haj hai (hhi.trans hm) hm

end Torus.Graph.Diagram
