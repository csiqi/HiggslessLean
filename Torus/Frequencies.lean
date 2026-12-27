module

public import Torus.Large

@[expose] public section

/-! Raw character lists. Compute tensor-product neutralities directly and
then regroup by character. -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable [LinearOrder W] [IsOrderedAddMonoid W]
namespace VI

def freq (x : List W) (t : W) : ℤ := (x.map fun a => δ (a=t)).sum

@[simp] theorem freq_nil (t : W) : freq [] t = 0 := by simp [freq]
@[simp] theorem freq_cons (a : W) (l : List W) (t : W) :
    freq (a::l) t = δ (a=t) + freq l t := by simp [freq]

theorem freq_nonneg (x : List W) (t : W) : 0 ≤ freq x t := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [freq_cons]; unfold δ; split <;> omega

theorem freq_mem {x : List W} {t : W} (hn : freq x t ≠ 0) : t ∈ x := by
  induction x with
  | nil => simp at hn
  | cons a x ih =>
    rw [freq_cons] at hn
    by_cases h : a = t
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [δ,h] using hn))

theorem integrate (f : W → ℤ) (x : List W) (s : Finset W) (h : ∀ a ∈ x, a ∈ s) :
    (x.map f).sum = ∑ t ∈ s, f t * freq x t := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have ha := h a (by simp)
    rw [List.map_cons,List.sum_cons,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    simp only [freq_cons,mul_add,Finset.sum_add_distrib,δ,mul_ite,mul_one,mul_zero]
    simp [ha]

/-- Ordered pairs of matching coordinates. -/
def samePairs (x y : List W) : ℤ := (y.map (freq x)).sum

/-- Charge up to one rank per new coordinate. Repetitions are harmless. -/
def charge (x : List W) (t : W) := δ (t ≠ 0 ∧ freq x t = 0)
def paid (x y : List W) := (y.map (charge x)).sum

theorem rank_raw (x y : List W) : crk (y ++ x) ≤ crk x + paid x y := by
  induction y with
  | nil => simp [paid]
  | cons a y ih =>
    have he : crk (a::(y ++ x)) ≤ crk (y ++ x) + charge x a := by
      apply crk_pivot
      intro hp
      by_cases ha : a = 0
      · rw [ha]; exact Submodule.zero_mem _
      · exact known (List.mem_append_right _ (freq_mem (fun e => hp ⟨ha,e⟩)))
    simp only [paid,List.map_cons,List.sum_cons,List.cons_append] at *
    omega

def fee (m : ℤ) := m*m - m^2/4

/-- Sum the net cost for each nonzero character. -/
def bill (s : Finset W) (x : List W) :=
  ∑ t ∈ s, if t=0 then (0:ℤ) else fee (freq x t)

theorem bill_cons (s : Finset W) (a : W) (x : List W) (ha : a ∈ s) :
    bill s (a::x) = bill s x +
      if a=0 then 0 else fee (freq x a + 1) - fee (freq x a) := by
  let d := if a=0 then 0 else fee (freq x a + 1) - fee (freq x a)
  have hd : (∑ t ∈ s, if a=t then d else 0) = d := by simp [ha]
  change bill s (a::x) = bill s x + d
  unfold bill
  rw [←hd,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : a=t
  · subst t
    by_cases h : a=0
    · simp [h,d]
    · simp [h,d,δ,add_comm]
  · simp [he,δ]

theorem budget (s : Finset W) (x y : List W) (hs : (0:W) ∈ s)
    (hx : ∀ a ∈ x, a ∈ s) (hy : ∀ a ∈ y, a ∈ s) :
    let z := freq x 0
    let u := freq y 0
    paid x y + samePairs x y + z*u - (samePairs y y + u*u - u) +
      bill s x + z*(z+1) - z*(z+1)/2 ≤ samePairs x x + z := by
  let z := freq x 0
  let u := freq y 0
  have step (t : W) :
      charge x t * freq y t + freq x t * freq y t - freq y t * freq y t +
      (if t=0 then 0 else fee (freq x t)) ≤
      freq x t * freq x t + if t=0 then z*u-u*u-z*z else 0 := by
    by_cases ht : t=0
    · simp [ht,charge,δ,z,u]
    · by_cases h : freq x t = 0
      · simp [ht,charge,δ,h,fee]
        linarith only [consecutive (-freq y t)]
      · simp only [charge,δ,h,ht,not_false_eq_true,ne_eq,and_false,ite_false,zero_mul,
          zero_add,add_zero,fee]
        linarith only [match_one (freq x t) (freq y t)]
  have hb := Finset.sum_le_sum (s := s) (fun t _ => step t)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    hs,ite_true,← integrate _ _ _ hx,← integrate _ _ _ hy] at hb
  have he := zeros z u
  change _ + _ + z*u - (_ + u*u - u) + _ + z*(z+1) - z*(z+1)/2 ≤ _ + z
  unfold samePairs paid bill
  linarith only [hb,he]

end VI
end Torus
