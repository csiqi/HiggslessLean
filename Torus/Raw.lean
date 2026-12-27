module

public import Torus.Frequencies

@[expose] public section

/-! Explicit root counts in defining coordinates, including all repeated
and zero weights in the (8,6). -/
noncomputable section
open Module Submodule
namespace Torus
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable [LinearOrder W] [IsOrderedAddMonoid W]
namespace VI
/-- The two positive roots through a pair of nonnegative coordinates
vanish respectively at equality and when both are zero. -/
def roots : List W → ℤ
  | [] => 0
  | a::x => freq x a + δ (a=0)*freq x 0 + roots x

def bifund (x : List W) : List W → ℤ
  | [] => 0
  | a::y => freq x a + δ (a=0)*freq x 0 + bifund x y

theorem bifund_eq (x y : List W) : bifund x y = samePairs x y + freq x 0*freq y 0 := by
  induction y with
  | nil => simp [bifund,samePairs]
  | cons a l ih =>
    rw [bifund,ih,freq_cons]
    simp only [samePairs,List.map_cons,List.sum_cons]
    ring

theorem pairs_cons (a : W) (x y : List W) :
    samePairs (a::x) y = freq y a + samePairs x y := by
  induction y with
  | nil => simp [samePairs]
  | cons b l ih =>
    simp only [samePairs,List.map_cons,List.sum_cons,freq_cons] at *
    have e : δ (a=b) = δ (b=a) := by unfold δ; grind
    linarith

theorem roots_eq (x : List W) : (x.length : ℤ) + 2*roots x =
    samePairs x x + freq x 0*freq x 0 - freq x 0 := by
  induction x with
  | nil => simp [roots,samePairs]
  | cons a x ih =>
    have e : samePairs (a::x) (a::x) = 1 + 2*freq x a + samePairs x x := by
      rw [pairs_cons,freq_cons]
      simp only [samePairs,List.map_cons,List.sum_cons,δ,ite_true]
      ring
    rw [e,roots,freq_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have em : δ (a=0)*δ (a=0) = δ (a=0) := by unfold δ; split <;> simp
    linarith only [em,ih]

set_option maxHeartbeats 4000000 in
theorem collect {a b c d : W} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d)
    (s : Finset W) (h : ∀ x ∈ [d,c,b,a], x ∈ s) :
    freq [d,c,b,a] 0 = zcount a b c d ∧
    bill s [d,c,b,a] = dot (mult a b c d) (mult a b c d) - allowance (mult a b c d) := by
  have hn : bill s [] = 0 := by simp [bill,fee]
  rw [bill_cons _ _ _ (h d (by simp)),bill_cons _ _ _ (h c (by simp)),
    bill_cons _ _ _ (h b (by simp)),bill_cons _ _ _ (h a (by simp)), hn]
  simp only [freq_cons,freq_nil,add_zero]
  by_cases h0 : a = 0 <;> by_cases h1 : b = a <;>
    by_cases h2 : c = b <;> by_cases h3 : d = c
  all_goals
    simp only [zcount,mult,allowance,dot,h0,h1,h2,h3,δ,ne_eq,not_true_eq_false,
      not_false_eq_true,ite_true,ite_false,fee]
    norm_num
  all_goals grind (splits := 20)

/-- One entry per positive pair of defining coordinates of the SO node,
including entries restricting to zero. Length three gives SO(6). -/
def raw (a b c d : W) (y : List W) : Counts W :=
  let x := [d,c,b,a]
  { labels := y ++ x
    hyper := primitive a b c d + bifund x y
    central := (x.length : ℤ) + 2*roots x + 2*freq x 0 + ((y.length : ℤ) + 2*roots y) }

theorem safe_raw {a b c d : W} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d)
    (y : List W) : (raw a b c d y).safe := by
  let x := [d,c,b,a]
  let s := insert 0 (x ++ y).toFinset
  have hx : ∀ a ∈ x, a ∈ s := by intro t ht; simp [s,ht]
  have hy : ∀ a ∈ y, a ∈ s := by intro t ht; simp [s,ht]
  have he := budget s x y (by simp [s]) hx hy
  obtain ⟨hz,hm⟩ := collect ha hb hc hd s hx
  change freq x 0 = _ at hz
  change bill s x = _ at hm
  change crk (y ++ x) + (primitive a b c d + bifund x y) ≤
    (x.length : ℤ) + 2*roots x + 2*freq x 0 + ((y.length : ℤ) + 2*roots y)
  rw [bifund_eq,roots_eq,roots_eq,hz]
  dsimp only at he
  rw [hz,hm] at he
  have hr : crk x ≤ pivots a b c d := rank_estimate a b c d
  linarith only [hr,rank_raw x y,core ha hb hc hd,he]

end VI
end Torus
