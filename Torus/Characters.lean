module

public import Torus.Permutation

@[expose] public section

/-!
We compute neutral dimensions directly from the defining characters.
The adjoints are symmetric and exterior squares, and the primitive
third exterior power loses one copy of the defining character.
-/
noncomputable section
namespace Torus.VI
set_option linter.unusedSectionVars false
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [LinearOrder W] [IsOrderedAddMonoid W]

theorem freq_append (x y : List W) (a : W) : freq (x++y) a = freq x a + freq y a := by
  simp [freq]

theorem signed_zero (x : List W) : freq (signed x) 0 = 2*freq x 0 := by
  induction x with
  | nil => simp [signed]
  | cons a l ih =>
    simp only [signed, freq_cons, ih, δ, neg_eq_zero]
    ring

/-- Neutral multiplicity after tensoring with a pair of opposite charges. -/
def shifts (a : W) (x : List W) :=
  freq (x.map (a + ·)) 0 + freq (x.map (-a + ·)) 0

theorem shifts_append (a : W) (x y : List W) :
    shifts a (x++y) = shifts a x + shifts a y := by
  simp only [shifts,List.map_append,freq_append]
  ring

theorem shifts_signed (x : List W) (hx : ∀ b ∈ x, 0 ≤ b) {a : W} (ha : 0 ≤ a) :
    shifts a (signed x) = 2*(freq x a + δ (a=0)*freq x 0) := by
  induction x with
  | nil => simp [signed, shifts]
  | cons b x ih =>
    have hb := hx b (by simp)
    have h := ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    have he : δ (a+b=0) = δ (a=0)*δ (b=0) := by
      simp only [δ,add_eq_zero_iff_of_nonneg ha hb]
      split_ifs <;> grind
    have hf : δ (-a + -b = 0) = δ (a+b=0) := by simp only [δ, ←neg_add, neg_eq_zero]
    have hg : δ (a + -b = 0) = δ (b=a) := by unfold δ; grind
    have hh : δ (-a + b = 0) = δ (b=a) := by unfold δ; grind
    simp only [shifts, signed, List.map_cons, freq_cons, hf, hg, hh, he] at h ⊢
    linarith

theorem wedge2_zero (x : List W) (hx : ∀ b ∈ x, 0 ≤ b) :
    freq (wedge2 (signed x)) 0 = (x.length : ℤ) + 2*roots x := by
  induction x with
  | nil => simp [signed,wedge2,roots]
  | cons a x ih =>
    have h : ∀ b ∈ x, 0 ≤ b := fun b hb => hx b (List.mem_cons_of_mem _ hb)
    have e := shifts_signed x h (hx a (by simp))
    unfold shifts at e
    have h0 : δ (a + -a = 0) = 1 := by simp [δ]
    simp only [signed, wedge2, freq_append, List.map_cons, freq_cons, h0, ih h,
      List.length_cons, Nat.cast_add, Nat.cast_one, roots]
    linarith

theorem sym2_zero (x : List W) (hx : ∀ b ∈ x, 0 ≤ b) :
    freq (sym2 (signed x)) 0 = (x.length : ℤ) + 2*roots x + 2*freq x 0 := by
  have hd (l : List W) : freq (l.map (fun a => a+a)) 0 = freq l 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have he : a+a=0 ↔ a=0 := by grind
      simp only [List.map_cons,freq_cons,ih,δ,he]
  rw [sym2, freq_append, hd, signed_zero, wedge2_zero x hx, add_comm]

theorem tensor_zero (x y : List W) (hx : ∀ b ∈ x, 0 ≤ b) (hy : ∀ b ∈ y, 0 ≤ b) :
    freq (tensor (signed x) (signed y)) 0 = 2*bifund x y := by
  induction y with
  | nil => simp [tensor,signed,bifund]
  | cons a y ih =>
    have h := ih (fun b hb => hy b (List.mem_cons_of_mem _ hb))
    have e := shifts_signed x hx (hy a (by simp))
    unfold shifts at e
    simp only [tensor, signed, List.flatMap_cons, freq_append, bifund,
      add_comm (b := a), add_comm (b := -a)] at h ⊢
    linarith

theorem wedge3_step (a : W) (x : List W) :
    freq (wedge3 (signed (a::x))) 0 = 2*freq x 0 + shifts a (wedge2 (signed x)) +
      freq (wedge3 (signed x)) 0 := by
  simp only [signed, wedge3, wedge2, List.map_append, freq_append, List.map_map,
    Function.comp_def, add_neg_cancel_left, shifts]
  rw [show List.map (fun u => u) (signed x) = signed x from List.map_id _, signed_zero]
  ring

def octet (a b : W) (l : List W) :=
  shifts a ((signed l).map (b + ·)) + shifts a ((signed l).map (-b + ·))

theorem octet_step (a b c : W) (l : List W) :
    octet a b (c::l) = 2 * triple c b a + octet a b l := by
  have e₁ : δ (a+(b+c)=0) = δ (c+b+a=0) := by unfold δ; grind
  have e₂ : δ (a+(b+ -c)=0) = δ (b+a=c) := by unfold δ; grind
  have e₃ : δ (a+(-b+c)=0) = δ (c+a=b) := by unfold δ; grind
  have e₄ : δ (a+(-b+ -c)=0) = δ (c+b=a) := by unfold δ; grind
  have e₅ : δ (-a+(b+c)=0) = δ (c+b=a) := by unfold δ; grind
  have e₆ : δ (-a+(b+ -c)=0) = δ (c+a=b) := by unfold δ; grind
  have e₇ : δ (-a+(-b+c)=0) = δ (b+a=c) := by unfold δ; grind
  have e₈ : δ (-a+(-b+ -c)=0) = δ (c+b+a=0) := by unfold δ; grind
  simp only [octet, signed, shifts, List.map_cons, freq_cons, e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,triple]
  ring

theorem shifts_wedge2_step (a b : W) (l : List W) :
    shifts a (wedge2 (signed (b::l))) =
      2*δ (a=0) + octet a b l + shifts a (wedge2 (signed l)) := by
  simp only [signed, wedge2, List.map_cons, shifts_append, octet]
  simp only [shifts, List.map_cons, freq_cons, add_neg_cancel, add_zero, δ, neg_eq_zero]
  ring

theorem wedge3_zero {a b c d : W} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d) :
    freq (wedge3 (signed [d,c,b,a])) 0 - freq (signed [d,c,b,a]) 0 =
    2*primitive a b c d := by
  have hz := (collect ha hb hc hd [d,c,b,a].toFinset (by simp)).1
  simp only [wedge3_step, shifts_wedge2_step, octet_step, signed_zero, primitive,
    ← hz, freq_cons, freq_nil]
  simp only [signed, wedge3, wedge2, octet, shifts, List.map_nil, freq_nil]
  ring

theorem ordered_bound {a b c d : W} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hd : c ≤ d)
    (y : List W) (hy : ∀ b ∈ y, 0 ≤ b) :
    let x := [d,c,b,a]
    2*crk (y ++ x) + freq (wedge3 (signed x)) 0 - freq (signed x) 0 +
      freq (tensor (signed x) (signed y)) 0 ≤
    2*(freq (sym2 (signed x)) 0 + freq (wedge2 (signed y)) 0) := by
  have hx : ∀ t ∈ [d,c,b,a], 0 ≤ t := by simp; grind
  dsimp only
  rw [tensor_zero _ _ hx hy, sym2_zero _ hx, wedge2_zero _ hy]
  have h := safe_raw ha hb hc hd y
  dsimp only [Counts.safe, raw] at h
  linarith only [h, wedge3_zero ha hb hc hd]

/-- The estimate holds in the original, possibly signed, unsorted
coordinates. The proof works for every even orthogonal dimension. -/
theorem character_bound (x y : List W) (hx : x.length = 4) (_hy : y.length = 3) :
    2*crk (x ++ y) + freq (wedge3 (signed x)) 0 - freq (signed x) 0 +
      freq (tensor (signed x) (signed y)) 0 ≤
    2*(freq (sym2 (signed x)) 0 + freq (wedge2 (signed y)) 0) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hp⟩ := sort_four x hx
  have hs := (signed_abs x).trans (signed_perm hp)
  have ht := signed_abs y
  have hy : ∀ t ∈ y.map abs, 0 ≤ t := by
    intro t h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact abs_nonneg w
  rw [freq_perm (wedge3_perm hs), freq_perm hs, freq_perm (tensor_perm hs ht),
    freq_perm (sym2_perm hs), freq_perm (wedge2_perm ht)]
  have h := ordered_bound ha hb hc hd _ hy
  dsimp only at h
  linarith only [h, rank_normalize hp y]

end Torus.VI
