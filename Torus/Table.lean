module

public import Torus.Small
public import Torus.Raw
public import Torus.EvenD
public import Torus.Exceptional

@[expose] public section

/-! The six entries of Table 2 in arXiv:2607.08813v2. These formulas also
cover patterns outside the physical rank cutoffs. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Torus

section Order
variable (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
@[instance_reducible] def lexOrder : LinearOrder W :=
  let e := (finBasis ℝ W).equivFun
  LinearOrder.lift' (fun a => toLex (e a)) (toLex.injective.comp e.injective)
theorem lexCompat : letI := lexOrder W; IsOrderedAddMonoid W := by
  let := lexOrder W
  let e := (finBasis ℝ W).equivFun
  refine {add_le_add_left := ?_}
  intro a b h c
  change toLex (e a) ≤ toLex (e b) at h
  change toLex (e (a+c)) ≤ toLex (e (b+c))
  rw [map_add e,map_add e]
  rcases h with he | ⟨i,hi,hlt⟩
  · exact Or.inl (by rw [show e a = e b from he])
  · exact Or.inr ⟨i, fun j hj => congrArg (· + e c j) (hi j hj), add_lt_add_left hlt (e c i)⟩

end Order

inductive Entry
  | usp4
  | su3su2
  | e7
  | e8
  | evenD (k : ℕ) -- n = 4 + 2 k
  | usp8so6
  deriving DecidableEq, Repr

section Inequality
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [LinearOrder W] [IsOrderedAddMonoid W]

/-- A pattern consists of the character data and the two counts, before
imposing any bound on their difference or on the dimension of their span. -/
inductive Pattern : Entry → Counts W → Prop
  | i (a b : W) (ha : 0 ≤ a) (hb : a ≤ b) : Pattern .usp4 (caseI a b)
  | ii (a b c : W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      Pattern .su3su2 (caseII a b c)
  | iii (a : E) (l : List (W × E)) (hn : E.graph.valid l)
      (z : a.d = 0) (zs : ∀ p ∈ l, p.2.d = 0) : Pattern .e7 (E.graph.counts a l)
  | iv (a : E) (l : List (W × E)) (hn : E.graph.valid l) :
      Pattern .e8 (E.graph.counts a l)
  | v (k : ℕ) (a : D) (l : List (W × D)) (hn : D.graph.valid l)
      (shape : a.pairs = k+1) (shapes : ∀ p ∈ l, p.2.pairs = k+1) :
      Pattern (.evenD k) (D.graph.counts a l)
  | vi (a b c d : W) (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d)
      (y : List W) (hy : y.length = 3) (hn : ∀ t ∈ y, 0 ≤ t) :
      Pattern .usp8so6 (VI.raw a b c d y)

/-- The numerical theorem. No enumeration, bound on n, or assumption of
independence between different gauge factors. -/
theorem table2_bound {e : Entry} {p : Counts W} (h : Pattern e p) : p.safe := by
  cases h with
  | i _ _ ha hb => exact safe_I ha hb
  | ii _ _ _ ha hb hc => exact safe_II ha hb hc
  | iii a l hn _ _ => exact E.safe a l hn
  | iv a l hn => exact E.safe a l hn
  | v _ a l hn _ _ => exact D.safe a l hn
  | vi _ _ _ _ ha hb hc hd y _ _ => exact VI.safe_raw ha hb hc hd y
end Inequality

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Identify restricted characters with vectors by the real inner product.
They separate points because the defining representations are faithful
at Lie algebra level. -/
def Separates (l : List W) := ∀ t : W, (∀ w ∈ l, ⟪w,t⟫ = 0) → t = 0

theorem rank_of_separates {l : List W} (hs : Separates l) :
    crk l = (finrank ℝ W : ℤ) := by
  have hs' : (supportSpace l)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    exact hs t (fun w hw => (Submodule.mem_orthogonal _ _).mp ht w (known hw))
  rw [crk,Submodule.orthogonal_eq_bot_iff.mp hs',finrank_top]

/-- Order the dual by basis coordinates. The particular choice is immaterial. -/
def Restricted (e : Entry) (p : Counts W) : Prop :=
  letI := lexOrder W
  letI := lexCompat W
  Pattern e p ∧ Separates p.labels

theorem restricted_bound {e : Entry} {p : Counts W} (h : Restricted e p) :
    (finrank ℝ W : ℤ) + p.hyper ≤ p.central := by
  let _ := lexOrder W
  let _ := lexCompat W
  have hb := table2_bound h.1
  unfold Counts.safe at hb
  rwa [rank_of_separates h.2] at hb

end Torus
