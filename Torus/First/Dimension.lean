module

public import Torus.First.Model
public import Torus.PairCount

@[expose] public section

/-! The two traces give independent copies of the defining module. On
their sum the contraction matrix has determinant ten, so we can recover
both traces from an arbitrary alternating tensor. -/
noncomputable section
open Module
namespace Torus.First
open VI
set_option maxHeartbeats 1000000

/-- The order (r,p,q) puts the unpaired index first. -/
abbrev Coord := {t : Axes // toLex t.2.1 < toLex t.2.2}

theorem coord_card : Fintype.card Coord = 24 := by
  rw [Fintype.card_subtype]
  decide

theorem Alternates.zero {f : Cube} (h : Alternates f)
    (hz : ∀ p q r, toLex p < toLex q → f p q r = 0) : f = 0 := by
  funext p q r
  change f p q r = 0
  rcases lt_trichotomy (toLex p) (toLex q) with hp|hp|hp
  · exact hz _ _ _ hp
  · obtain rfl := toLex.injective hp
    exact neg_eq_self.mp (h p p r).symm
  · rw [h,hz _ _ _ hp,neg_zero]

def fill (f : Coord → ℂ) (p q r : Slot) :=
  (if h : toLex p < toLex q then f ⟨(r,p,q),h⟩ else 0) -
    (if h : toLex q < toLex p then f ⟨(r,q,p),h⟩ else 0)

theorem fill_read (f : Coord → ℂ) (t : Coord) :
    fill f t.val.2.1 t.val.2.2 t.val.1 = f t := by
  rw [fill,dite_eq_left t.property,dite_eq_right t.property.not_gt,sub_zero]

def restore : (Scalars × (Slot → ℂ) × (Slot → ℂ)) →ₗ[ℂ] (Coord → ℂ) where
  toFun z t := (entry z.1 + traces z.2.1 z.2.2) t.val.2.1 t.val.2.2 t.val.1
  map_add' := by intros; funext t; simp [traces,mul_add]; ring
  map_smul' := by intros; funext t; simp [traces]; ring

theorem restore_injective : Function.Injective restore := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  rintro ⟨x,u,v⟩ h
  change restore (x,u,v) = 0 at h
  have hx := trace_free x
  have ha : Alternates (entry x + traces u v) := by
    intro p q r
    simp only [Pi.add_apply,hx.1 p q r,traces_alt u v p q r,neg_add]
  have he := ha.zero (fun p q r hpq => congrFun h ⟨(r,p,q),hpq⟩)
  have hv (r : Slot) : u r = 0 ∧ v r = 0 := by
    have ha : contraction (entry x + traces u v) r = 0 := by rw [he]; simp [contraction]
    have hb : contraction (swapLast (entry x + traces u v)) r = 0 := by
      rw [he]; simp [contraction,swapLast]
    have he₁ : contraction (entry x + traces u v) r =
        contraction (entry x) r + contraction (traces u v) r :=
      by simp [contraction,mul_add,Finset.sum_add_distrib]
    have he₂ : contraction (swapLast (entry x + traces u v)) r =
        contraction (swapLast (entry x)) r + contraction (swapLast (traces u v)) r :=
      by simp [contraction,swapLast,mul_add,Finset.sum_add_distrib]
    rw [he₁,hx.2.1,zero_add,contraction_traces] at ha
    rw [he₂,hx.2.2,zero_add,contraction_swap_traces] at hb
    constructor
    · linear_combination (3*ha-2*hb)/10
    · linear_combination (4*hb-ha)/10
  have hu : u = 0 := funext fun r => (hv r).1
  have hw : v = 0 := funext fun r => (hv r).2
  have ht : traces u v = 0 := by rw [hu,hw]; funext p q r; simp [traces]
  rw [ht,add_zero] at he
  refine Prod.ext (ext ?_) (Prod.ext hu hw)
  intro p q r
  exact congrFun (congrFun (congrFun he p) q) r

theorem restore_surjective : Function.Surjective restore := by
  intro f
  let y := fill f
  let u := fun r => (3 * contraction y r - 2 * contraction (swapLast y) r) / 10
  let v := fun r => (4 * contraction (swapLast y) r - contraction y r) / 10
  have h : Traceless (y - traces u v) := by
    refine ⟨?_,?_,?_⟩
    · intro p q r
      simp only [Pi.sub_apply, traces_alt u v p q r, y, fill]
      ring
    · intro r
      have e : contraction (y - traces u v) r = contraction y r - contraction (traces u v) r :=
        by simp [contraction,mul_sub,Finset.sum_sub_distrib]
      rw [e,contraction_traces]
      unfold u v
      ring
    · intro r
      have e : contraction (swapLast (y - traces u v)) r =
          contraction (swapLast y) r - contraction (swapLast (traces u v)) r :=
        by simp [contraction,swapLast,mul_sub,Finset.sum_sub_distrib]
      rw [e,contraction_swap_traces]
      unfold u v
      ring
  refine ⟨(point _ h,u,v),?_⟩
  funext t
  change (y - traces u v + traces u v) t.val.2.1 t.val.2.2 t.val.1 = f t
  rw [sub_add_cancel]
  exact fill_read f t

theorem matter_complex_finrank : finrank ℂ Scalars = 16 := by
  have h := (LinearEquiv.ofBijective restore ⟨restore_injective,restore_surjective⟩).finrank_eq
  simp only [finrank_prod,finrank_fintype_fun_eq_card,coord_card,Slot,I,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  omega

theorem matter_finrank : finrank ℝ Scalars = 32 := by
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,matter_complex_finrank]

end Torus.First
