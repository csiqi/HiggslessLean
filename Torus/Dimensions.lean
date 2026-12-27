module

public import Torus.Indexed
public import Torus.Matter
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! How many fields does the tensor model contain? We restore the
contraction of the three-form to obtain all 56 alternating components.
This gives a direct check of the size of the primitive representation. -/
noncomputable section
open Module
namespace Torus.VI

set_option maxHeartbeats 1000000

abbrev TripleSlot := {t : P × P × P // t ∈ triples (slots 4)}

theorem triple_card : Fintype.card TripleSlot = 56 := by
  have he : Finset.univ.filter (fun t => t ∈ triples (slots 4)) = (triples (slots 4)).toFinset :=
    by ext; simp
  rw [Fintype.card_subtype, he, List.toFinset_card_of_nodup (triples_nodup (slots_sorted 4))]
  decide

def lifted (f : TripleSlot → ℂ) (p q r : P) : ℂ :=
  if h : (p,q,r) ∈ triples (slots 4) then f ⟨(p,q,r),h⟩ else 0

def alternating (f : TripleSlot → ℂ) (p q r : P) : ℂ :=
  lifted f p q r + lifted f q r p + lifted f r p q -
    (lifted f q p r + lifted f p r q + lifted f r q p)

theorem alternating_alt (f : TripleSlot → ℂ) : Alt (alternating f) := by
  constructor <;> intros <;> unfold alternating <;> ring

theorem alternating_read (f : TripleSlot → ℂ) (t : TripleSlot) :
    alternating f t.val.1 t.val.2.1 t.val.2.2 = f t := by
  rcases t with ⟨⟨p,q,r⟩,ht⟩
  have hh := (mem_triples_sorted (slots_sorted 4) p q r).mp ht
  have swap (a b c : P) (h : toLex b < toLex a ∨ toLex c < toLex b) :
      lifted f a b c = 0 := by
    have hn : (a,b,c) ∉ triples (slots 4) := by
      rw [mem_triples_sorted (slots_sorted 4)]
      grind
    exact dite_eq_right hn
  have hpq := hh.2.2.2.1
  have hqr := hh.2.2.2.2
  have hpr := hpq.trans hqr
  change alternating f p q r = _
  rw [alternating,swap q r p (.inr hpr),swap r p q (.inl hpr),swap q p r (.inl hpq),
    swap p r q (.inr hqr),swap r q p (.inl hqr)]
  simp [lifted, ht]

def restore : (Matter × (P → ℂ)) →ₗ[ℂ] ((P × S → ℂ) × (TripleSlot → ℂ)) where
  toFun z := (fun i => Q z.1 i.1 i.2, fun t =>
    (Phi z.1 + tracePart z.2) t.val.1 t.val.2.1 t.val.2.2)
  map_add' := by
    intros
    apply Prod.ext <;> funext t <;> simp [tracePart, mul_add]
    ring
  map_smul' := by
    intros
    apply Prod.ext <;> funext t <;> simp [tracePart]
    ring

theorem restore_injective : Function.Injective restore := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  rintro ⟨x,v⟩ h
  change restore (x,v) = 0 at h
  have he : Phi x + tracePart v = 0 := by
    apply ((primitive_phi x).1.add (trace_alt v)).zero_of_triples
    intro p q r hh
    exact congrFun (congrArg Prod.snd h) ⟨(p,q,r), hh⟩
  have hv : v = 0 := by
    funext r
    have h₁ := congrArg (fun f => contract f r) he
    have h₂ : contract (Phi x + tracePart v) r = contract (Phi x) r + contract (tracePart v) r :=
      by simp [contract,mul_add, Finset.sum_add_distrib]
    have h₃ : contract 0 r = 0 := by simp [contract]
    change contract _ r = contract 0 r at h₁
    rw [h₂,h₃,(primitive_phi x).2,zero_add,contract_trace] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  have ht : tracePart v = 0 := by rw [hv]; funext p q r; simp [tracePart]
  rw [ht,add_zero] at he
  refine Prod.ext (matter_ext ?_ ?_) hv
  · intro p q; exact congrFun (congrArg Prod.fst h) (p,q)
  · intro p q r; rw [he]; rfl

theorem restore_surjective : Function.Surjective restore := by
  rintro ⟨q,f⟩
  let y := alternating f
  let v := fun r => contract y r / 6
  have h : Primitive (y - tracePart v) := by
    refine ⟨⟨?_,?_⟩, ?_⟩
    · intro a b c
      simp only [Pi.sub_apply]
      rw [show y a b c = - y b a c from (alternating_alt f).1 _ _ _, (trace_alt v).1 a b c]
      ring
    · intro a b c
      simp only [Pi.sub_apply]
      rw [show y a b c = - y a c b from (alternating_alt f).2 _ _ _, (trace_alt v).2 a b c]
      ring
    · intro r
      have hs : contract (y - tracePart v) r = contract y r - contract (tracePart v) r :=
        by simp [contract, mul_sub, Finset.sum_sub_distrib]
      rw [hs,contract_trace]
      unfold v
      ring
  refine ⟨(field (fun a b => q (a,b)) _ h,v),Prod.ext rfl ?_⟩
  funext t
  change ((y - tracePart v) + tracePart v) t.val.1 t.val.2.1 t.val.2.2 = f t
  rw [sub_add_cancel]
  exact alternating_read f t

theorem matter_complex_finrank : finrank ℂ Matter = 96 := by
  have h := (LinearEquiv.ofBijective restore ⟨restore_injective,restore_surjective⟩).finrank_eq
  simp only [finrank_prod, finrank_fintype_fun_eq_card, triple_card, Fintype.card_prod,
    P,S,I,Fintype.card_fin,Fintype.card_bool] at h
  omega

theorem matter_finrank : finrank ℝ Matter = 192 := by
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,matter_complex_finrank]

end Torus.VI
