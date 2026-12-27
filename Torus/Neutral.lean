module

public import Torus.Model
public import Torus.Dimensions

@[expose] public section

/-! We count the neutral coordinates before imposing primitivity. Adding
Ω ∧ v to Φ gives an injection of the primitive space plus the neutral
defining space into the full exterior cube. This is the direction of
the dimension estimate needed for the obstruction. -/
noncomputable section
open Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.VI
set_option maxHeartbeats 1200000

section Counting
variable {W : Type} [AddCommGroup W] [LinearOrder W]
  (x : Fin 4 → W) (y : Fin 3 → W)

abbrev NOne := {i : P // signedAt x i = 0}
abbrev NTwo := {i : P × S // signedAt x i.1 + signedAt y i.2 = 0}
abbrev NThree := {t : P × P × P // t ∈ triples (slots 4) ∧
  signedAt x t.1 + signedAt x t.2.1 + signedAt x t.2.2 = 0}

def extend (v : NOne x → ℂ) (i : P) : ℂ :=
  if hi : signedAt x i = 0 then v ⟨i,hi⟩ else 0

@[simp] theorem extend_at (v : NOne x → ℂ) (i : NOne x) : extend x v i.val = v i := by
  simp [extend,i.property]

theorem trace_neutral (v : NOne x → ℂ) {i j k : P}
    (h : signedAt x i + signedAt x j + signedAt x k ≠ 0) :
    tracePart (extend x v) i j k = 0 := by
  have aux {a b c : P} (he : signedAt x a + signedAt x b + signedAt x c ≠ 0) :
      omegaForm a b * extend x v c = 0 := by
    by_cases hb : barIdx a = b
    · subst b
      have hc : signedAt x c ≠ 0 := by simpa [signedAt_bar] using he
      simp [extend,hc]
    · simp [omegaForm,hb]
  unfold tracePart
  have e (a b c : W) : b + c + a = a + b + c := by abel
  rw [aux h, aux (by rwa [e (signedAt x i)]), aux (by rwa [← e (signedAt x k)]),
    add_zero,add_zero]

variable (K : Submodule ℝ Matter)

def includeTrace : (K × (NOne x → ℂ)) →ₗ[ℝ] ((NTwo x y → ℂ) × (NThree x → ℂ)) where
  toFun := fun z =>
    (fun i => Q z.1.val i.val.1 i.val.2,
     fun t => (Phi z.1.val + tracePart (extend x z.2)) t.val.1 t.val.2.1 t.val.2.2)
  map_add' := by
    intro z w
    have he : extend x (z.2 + w.2) = extend x z.2 + extend x w.2 := by
      funext i; by_cases hi : signedAt x i = 0 <;> simp [extend,hi]
    apply Prod.ext <;> funext i
    · rfl
    · simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Phi_add,he,Pi.add_apply,
        tracePart,mul_add]
      abel
  map_smul' := by
    intro c z
    have he : extend x (c • z.2) = c • extend x z.2 := by
      funext i; by_cases hi : signedAt x i = 0 <;> simp [extend,hi]
    apply Prod.ext <;> funext i
    · rfl
    · simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,Phi_smul,he,Pi.add_apply,
        Pi.smul_apply,tracePart,Complex.real_smul,RingHom.id_apply]
      ring

theorem includeTrace_injective
    (hq : ∀ z ∈ K, ∀ i j, signedAt x i + signedAt y j ≠ 0 → Q z i j = 0)
    (hf : ∀ z ∈ K, ∀ i j k, signedAt x i + signedAt x j + signedAt x k ≠ 0 → Phi z i j k = 0) :
    Function.Injective (includeTrace x y K) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  rintro ⟨z,v⟩ h
  change includeTrace x y K (z,v) = 0 at h
  have eq : restore (z.val,extend x v) = 0 := by
    apply Prod.ext
    · funext t
      rcases t with ⟨i,j⟩
      by_cases he : signedAt x i + signedAt y j = 0
      · exact congrFun (congrArg Prod.fst h) ⟨(i,j),he⟩
      · exact hq _ z.property i j he
    · funext t
      rcases t with ⟨⟨i,j,k⟩,ht⟩
      change (Phi z.val + tracePart (extend x v)) i j k = 0
      by_cases he : signedAt x i + signedAt x j + signedAt x k = 0
      · exact congrFun (congrArg Prod.snd h) ⟨(i,j,k),ht,he⟩
      · simp only [Pi.add_apply,hf _ z.property i j k he,trace_neutral x v he,add_zero]
  have e := restore_injective (eq.trans (map_zero restore).symm)
  refine Prod.ext (Subtype.ext (congrArg Prod.fst e)) ?_
  funext i
  exact (extend_at x v i).symm.trans (congrFun (congrArg Prod.snd e) i.val)

theorem fixed_upper
    (hq : ∀ z ∈ K, ∀ i j, signedAt x i + signedAt y j ≠ 0 → Q z i j = 0)
    (hf : ∀ z ∈ K, ∀ i j k, signedAt x i + signedAt x j + signedAt x k ≠ 0 → Phi z i j k = 0) :
    (finrank ℝ K : ℤ) ≤ 2 * (freq (wedge3 (signed (List.ofFn x))) 0 -
      freq (signed (List.ofFn x)) 0 +
      freq (tensor (signed (List.ofFn x)) (signed (List.ofFn y))) 0) := by
  have h := LinearMap.finrank_le_finrank_of_injective (includeTrace_injective x y K hq hf)
  rw [Module.finrank_prod,Module.finrank_prod,finrank_real_of_complex (NOne x → ℂ),
    finrank_real_of_complex (NTwo x y → ℂ),finrank_real_of_complex (NThree x → ℂ),
    Module.finrank_pi,Module.finrank_pi,Module.finrank_pi] at h
  rw [wedge3_card,signed_card,tensor_card]
  change (finrank ℝ K : ℤ) ≤ 2 * ((Fintype.card (NThree x) : ℤ) - Fintype.card (NOne x)
    + Fintype.card (NTwo x y))
  omega
end Counting

end Torus.VI
