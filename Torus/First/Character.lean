module

public import Torus.First.Dimension
public import Torus.Indexed
public import Torus.Characters

@[expose] public section

/-! We count the weights of Λ²4 ⊗ 4 in a diagonal basis and subtract
the two traces. This gives two copies of each defining weight and the
eight signed combinations of twice one coordinate and once the other. -/
noncomputable section
namespace Torus.First
open VI
set_option maxHeartbeats 1000000
variable {W : Type} [AddCommGroup W] [LinearOrder W]

def weight (x : Fin 2 → W) (t : Axes) :=
  signedAt x t.2.1 + signedAt x t.2.2 + signedAt x t.1

abbrev Neutral (x : Fin 2 → W) := {t : Coord // weight x t.val = 0}
abbrev Singles (x : Fin 2 → W) := {p : Slot // signedAt x p = 0}

theorem neutral_card (x : Fin 2 → W) :
    (Fintype.card (Neutral x) : ℤ) =
      freq (tensor (wedge2 (signed (List.ofFn x))) (signed (List.ofFn x))) 0 := by
  let l := slots 2 ×ˢ pairs (slots 2)
  have hn : l.Nodup := (slots_nodup 2).product (pairs_nodup (slots_sorted 2))
  have hm (t : Axes) : t ∈ l ↔ toLex t.2.1 < toLex t.2.2 := by
    rcases t with ⟨r,p,q⟩
    simp [l,mem_pairs_sorted (slots_sorted 2)]
  have he : l.map (weight x) = tensor (wedge2 (signed (List.ofFn x))) (signed (List.ofFn x)) := by
    rw [← slots_map, ← pairs_map]
    unfold l
    generalize pairs (slots 2) = a
    induction slots 2 with
    | nil => rfl
    | cons b s ih =>
      simp only [List.product_cons, List.map_append, List.map_cons, List.map_map, Function.comp_def,
        tensor,List.flatMap_cons] at ih ⊢
      rw [ih]
      rfl
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun t : Axes => toLex t.2.1 < toLex t.2.2) (fun t => weight x t = 0)), ← he]
  exact card_freq _ hn _ hm (weight x)

variable [Module ℝ W] [FiniteDimensional ℝ W] [IsOrderedAddMonoid W]

theorem matter_count (a b : W) :
    freq (tensor (wedge2 (signed [a,b])) (signed [a,b])) 0 - 2*freq (signed [a,b]) 0 =
      2*(caseI a b).hyper := by
  simp only [caseI,pairZeros,tensor,signed,wedge2,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
    freq_cons,freq_nil,add_neg_cancel,zero_add,add_zero,add_neg_cancel_right,
    neg_add_cancel_right]
  have dn (u : W) : δ (-u = 0) = δ (u = 0) := by simp [δ]
  have swap (u v : W) : u + v + u = u + u + v := by abel
  have move (u v : W) : u + v + v = v + v + u := by abel
  have cancel (u v : W) : -u + v + u = v := by abel
  have cancel' (u v : W) : u + v + -u = v := by abel
  have dm (u v : W) : δ (-u + -u + v = 0) = δ (u + u = v) := by unfold δ; grind
  have dp (u v : W) : δ (-u + -u + -v = 0) = δ (u + u + v = 0) := by unfold δ; grind
  have da (u v : W) : δ (u + u + -v = 0) = δ (u + u = v) := by unfold δ; grind
  rw [swap a b, swap a (-b), swap (-a) b, swap (-a) (-b), move a b, move (-a) b,
    move a (-b), move (-a) (-b)]
  simp only [cancel,cancel',dn,dp,dm,da]
  ring

theorem adjoint_count (a b : W) :
    freq (sym2 (signed [a,b])) 0 = (caseI a b).central := by
  have dn (u : W) : δ (-u + -u = 0) = δ (u = 0) := by unfold δ; grind
  have dd (u : W) : δ (u + u = 0) = δ (u = 0) := by unfold δ; grind
  have dm : δ (-a + -b = 0) = δ (a+b=0) := by unfold δ; grind
  have dp : δ (-a + b = 0) = δ (a=b) := by unfold δ; grind
  have da : δ (a + -b = 0) = δ (a=b) := by unfold δ; grind
  have dz : δ True = 1 := by simp [δ]
  simp only [caseI,pairZeros,sym2,signed,wedge2,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,freq_cons,freq_nil,add_neg_cancel,dn,dd,dm,dp,da,dz]
  ring

theorem character_bound (x : Fin 2 → W) :
    2*crk (List.ofFn x) + (Fintype.card (Neutral x) : ℤ) - 2*Fintype.card (Singles x) ≤
      2*freq (sym2 (signed (List.ofFn x))) 0 := by
  have hs : (Fintype.card (Singles x) : ℤ) = freq (signed (List.ofFn x)) 0 :=
    (signed_card x).symm
  rw [neutral_card,hs]
  obtain ⟨a,b,ha,hb,hp⟩ : ∃ a b, 0 ≤ a ∧ a ≤ b ∧ ((List.ofFn x).map abs).Perm [a,b] := by
    rw [show List.ofFn x = [x 0,x 1] by simp [List.ofFn_succ]]
    rcases le_total |x 0| |x 1| with he|he
    · exact ⟨_,_,abs_nonneg _,he,List.Perm.refl _⟩
    · exact ⟨_,_,abs_nonneg _,he,List.Perm.swap _ _ _⟩
  have hr : crk (List.ofFn x) ≤ crk [b,a] := by
    simpa using rank_normalize (hp.trans (List.Perm.swap _ _ _)) []
  have h := (signed_abs (List.ofFn x)).trans (signed_perm hp)
  rw [freq_perm (tensor_perm (wedge2_perm h) h),freq_perm h,freq_perm (sym2_perm h),adjoint_count]
  have hi := safe_I ha hb
  change crk [b,a] + (caseI a b).hyper ≤ (caseI a b).central at hi
  linarith only [hi,hr,matter_count a b]

end Torus.First
