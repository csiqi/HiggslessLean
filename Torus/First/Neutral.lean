module

public import Torus.First.Character

@[expose] public section

/-! Restrict the splitting of the two contractions to the neutral sector.
Each summand in a contraction loses a pair of opposite weights. -/
noncomputable section
open Module
namespace Torus.First
open VI
set_option maxHeartbeats 1000000
variable {W : Type} [AddCommGroup W] [LinearOrder W] (x : Fin 2 → W)

def zeroElse (u : Singles x → ℂ) (p : Slot) :=
  if hp : signedAt x p = 0 then u ⟨p,hp⟩ else 0

theorem zeroElse_read (u : Singles x → ℂ) (p : Singles x) : zeroElse x u p.val = u p := by
  simp [zeroElse,p.property]

theorem trace_support (u v : Singles x → ℂ) {p q r : Slot}
    (h : weight x (r,p,q) ≠ 0) : traces (zeroElse x u) (zeroElse x v) p q r = 0 := by
  have aux (w : Singles x → ℂ) {a b c : Slot}
      (he : signedAt x a + signedAt x b + signedAt x c ≠ 0) :
      form a b * zeroElse x w c = 0 := by
    by_cases hb : barIdx a = b
    · subst b
      have hc : signedAt x c ≠ 0 := by simpa using he
      simp [zeroElse,hc]
    · simp [form,hb]
  change signedAt x p + signedAt x q + signedAt x r ≠ 0 at h
  have e₁ : signedAt x p + signedAt x r + signedAt x q ≠ 0 := by
    rwa [add_right_comm]
  have e₂ : signedAt x q + signedAt x r + signedAt x p ≠ 0 := by
    rwa [add_comm _ (signedAt x p),← add_assoc]
  rw [traces,aux u h,aux v e₁,aux v e₂,add_zero,sub_zero]

variable (K : Submodule ℝ Scalars)

def readNeutral : (K × (Singles x → ℂ) × (Singles x → ℂ)) →ₗ[ℝ] (Neutral x → ℂ) where
  toFun z t := restore (z.1.val,zeroElse x z.2.1,zeroElse x z.2.2) t.val
  map_add' := by
    intro z w
    have e (u v : Singles x → ℂ) : zeroElse x (u + v) = zeroElse x u + zeroElse x v := by
      funext p; by_cases hp : signedAt x p = 0 <;> simp [zeroElse,hp]
    funext t
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,e,Pi.add_apply]
    exact congrFun (map_add restore (z.1.val,zeroElse x z.2.1,zeroElse x z.2.2)
      (w.1.val,zeroElse x w.2.1,zeroElse x w.2.2)) t.val
  map_smul' := by
    intro c z
    have e (u : Singles x → ℂ) : zeroElse x (c • u) = c • zeroElse x u := by
      funext p; by_cases hp : signedAt x p = 0 <;> simp [zeroElse,hp]
    funext t
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,e,Pi.smul_apply,RingHom.id_apply]
    exact congrFun (map_smul (restore.restrictScalars ℝ) c
      (z.1.val,zeroElse x z.2.1,zeroElse x z.2.2)) t.val

theorem readNeutral_injective
    (hk : ∀ z ∈ K, ∀ p q r, weight x (r,p,q) ≠ 0 → entry z p q r = 0) :
    Function.Injective (readNeutral x K) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  rintro ⟨z,u,v⟩ h
  change readNeutral x K (z,u,v) = 0 at h
  have he : restore (z.val,zeroElse x u,zeroElse x v) = 0 := by
    funext t
    rcases t with ⟨⟨r,p,q⟩,hpq⟩
    by_cases hw : weight x (r,p,q) = 0
    · exact congrFun h ⟨⟨(r,p,q),hpq⟩,hw⟩
    · change entry z.val p q r + traces (zeroElse x u) (zeroElse x v) p q r = 0
      rw [hk z.val z.property p q r hw, trace_support x u v hw,add_zero]
  have e := restore_injective (he.trans (map_zero restore).symm)
  refine Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.ext ?_ ?_)
  · funext i
    exact (zeroElse_read x u i).symm.trans (congrFun (congrArg (fun t => t.2.1) e) i.val)
  · funext i
    exact (zeroElse_read x v i).symm.trans (congrFun (congrArg (fun t => t.2.2) e) i.val)

omit [LinearOrder W] in
private theorem contraction_support {z : Scalars} {u v : Slot → ℂ}
    (hs : ∀ p q r, weight x (r,p,q) ≠ 0 → (entry z + traces u v) p q r = 0)
    {r : Slot} (hr : signedAt x r ≠ 0) : u r = 0 ∧ v r = 0 := by
  have h1 : contraction (entry z + traces u v) r = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [hs p (barIdx p) r (by simpa [weight] using hr), mul_zero]
  have h2 : contraction (swapLast (entry z + traces u v)) r = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [swapLast,hs p r (barIdx p) (by simpa [weight,add_right_comm (signedAt x p) (signedAt x r)] using hr),mul_zero]
  have he₁ : contraction (entry z + traces u v) r =
      contraction (entry z) r + contraction (traces u v) r :=
    by simp [contraction,mul_add,Finset.sum_add_distrib]
  have he₂ : contraction (swapLast (entry z + traces u v)) r =
      contraction (swapLast (entry z)) r + contraction (swapLast (traces u v)) r :=
    by simp [contraction,swapLast,mul_add,Finset.sum_add_distrib]
  rw [he₁,(trace_free z).2.1,zero_add,contraction_traces] at h1
  rw [he₂,(trace_free z).2.2,zero_add,contraction_swap_traces] at h2
  constructor
  · linear_combination (3*h1-2*h2)/10
  · linear_combination (4*h2-h1)/10

theorem readNeutral_surjective
    (hk : ∀ z, (∀ p q r, weight x (r,p,q) ≠ 0 → entry z p q r = 0) → z ∈ K) :
    Function.Surjective (readNeutral x K) := by
  intro f
  let g : Coord → ℂ := fun t => if h : weight x t.val = 0 then f ⟨t,h⟩ else 0
  obtain ⟨⟨z,u,v⟩,he⟩ := restore_surjective g
  have hs (p q r : Slot) (hn : weight x (r,p,q) ≠ 0) :
      (entry z + traces u v) p q r = 0 := by
    have alt : Alternates (entry z + traces u v) := by
      intro i j k
      simp only [Pi.add_apply,(trace_free z).1 i j k,traces_alt u v i j k,neg_add]
    have step (i j : Slot) (h : toLex i < toLex j) (e : weight x (r,i,j) ≠ 0) :
        (entry z + traces u v) i j r = 0 :=
      (congrFun he ⟨(r,i,j),h⟩).trans (dite_eq_right e)
    rcases lt_trichotomy (toLex p) (toLex q) with h|h|h
    · exact step _ _ h hn
    · obtain rfl := toLex.injective h
      exact neg_eq_self.mp (alt p p r).symm
    · have e : weight x (r,q,p) ≠ 0 := by
        unfold weight at hn ⊢
        dsimp only at hn ⊢
        rwa [add_comm (signedAt x q) (signedAt x p)]
      rw [alt,step _ _ h e,neg_zero]
  let a : Singles x → ℂ := fun i => u i.val
  let b : Singles x → ℂ := fun i => v i.val
  have hu : zeroElse x a = u := by
    funext i
    by_cases h : signedAt x i = 0
    · exact zeroElse_read x a ⟨i,h⟩
    · exact (dite_eq_right h).trans (contraction_support x hs h).1.symm
  have hv : zeroElse x b = v := by
    funext i
    by_cases h : signedAt x i = 0
    · exact zeroElse_read x b ⟨i,h⟩
    · exact (dite_eq_right h).trans (contraction_support x hs h).2.symm
  have hz : z ∈ K := by
    apply hk z
    intro p q r h
    have t := hs p q r h
    rw [← hu, ← hv, Pi.add_apply, Pi.add_apply, Pi.add_apply, trace_support x a b h,add_zero] at t
    exact t
  refine ⟨(⟨z,hz⟩,a,b),?_⟩
  funext i
  change restore (z,zeroElse x a,zeroElse x b) i.val = f i
  rw [hu,hv,he]
  exact dite_eq_left i.property

theorem neutral_dim (hk : ∀ z, z ∈ K ↔
    ∀ p q r, weight x (r,p,q) ≠ 0 → entry z p q r = 0) :
    (finrank ℝ K : ℤ) = 2*((Fintype.card (Neutral x) : ℤ) - 2*Fintype.card (Singles x)) := by
  have h := (LinearEquiv.ofBijective (readNeutral x K)
    ⟨readNeutral_injective x K (fun z hz => (hk z).mp hz),
      readNeutral_surjective x K (fun z => (hk z).mpr)⟩).finrank_eq
  rw [finrank_prod,finrank_prod,finrank_real_of_complex (Singles x → ℂ),
    finrank_real_of_complex (Neutral x → ℂ),finrank_pi,finrank_pi] at h
  omega

end Torus.First
