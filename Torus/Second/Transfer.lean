module

public import Torus.Second.Cartan

@[expose] public section

/-! Entrywise multiplication by the restricted charges identifies both
neutral spaces. We compute their real dimensions in the same basis. -/
noncomputable section
open Matrix Module LinearMap
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Second

set_option maxHeartbeats 1000000
variable {n m : ℕ}

theorem dim_pair (L : Submodule ℝ (M n)) (R : Submodule ℝ (M m))
    (F : Submodule ℝ (WithLp 2 (L × R)))
    (B : Submodule ℝ (M n)) (C : Submodule ℝ (M m)) (hb : B ≤ L) (hc : C ≤ R)
    (h : ∀ z, z ∈ F ↔ z.fst.val ∈ B ∧ z.snd.val ∈ C) :
    finrank ℝ F = finrank ℝ B + finrank ℝ C := by
  let e := WithLp.linearEquiv 2 ℝ (L × R)
  let f := (L.subtype.prodMap R.subtype).comp e.toLinearMap
  have hi : Function.Injective f := by
    intro x y he
    exact e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he)))
  have hf : F.map f = B.prod C := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (h x).mp hx
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      refine ⟨WithLp.toLp 2 (⟨x,hb hx⟩,⟨y,hc hy⟩), ?_,rfl⟩
      exact (h _).mpr ⟨hx,hy⟩
  rw [(F.equivMapOfInjective f hi).finrank_eq,hf,(B.prodEquiv C).finrank_eq,finrank_prod]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem vanish (w : W) (z : ℂ) :
    (∀ t : W, Complex.I * ↑⟪w,t⟫ * z = 0) ↔ (w ≠ 0 → z = 0) := by
  constructor
  · intro h hw
    exact (mul_eq_zero.mp (h w)).resolve_left (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (real_inner_self_pos.mpr hw).ne'))
  intro hz t
  by_cases h : w = 0
  · simp [h]
  · rw [hz h,mul_zero]

theorem in_block (w : Fin n → W) (c : W) (z : M n) (hz : z.trace = 0) :
    z ∈ block w c ↔ ∀ t : W, ∀ i j, Complex.I * ↑⟪w i - w j + c,t⟫ * z i j = 0 := by
  constructor
  · intro h t i j
    exact (vanish _ _).mpr (h.2 i j) t
  · intro h
    exact ⟨hz,fun i j => (vanish _ _).mp (fun t => h t i j)⟩

theorem in_compact (w : Fin n → W) (a : su n) :
    a.val ∈ compactBlock w ↔
      ∀ t : W, ad (diagM (fun i => ⟪w i,t⟫)) a.val = 0 := by
  constructor
  · intro h t
    apply Matrix.ext
    intro i j
    have k := (in_block w 0 _ a.property.2).mp h.1 t i j
    rw [diag_entry]
    simpa only [Matrix.zero_apply,add_zero,inner_sub_left] using k
  intro h
  refine ⟨(in_block w 0 _ a.property.2).mpr ?_,a.property.1⟩
  intro t i j
  rw [add_zero,inner_sub_left,← diag_entry (fun p => ⟪w p,t⟫),h,Matrix.zero_apply]

attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

variable {U : Submodule ℝ Gauge}

theorem central_rank (hu : U ≤ H) :
    finrank ℝ (model.cent U) =
      finrank ℝ (compactBlock (x U)) + finrank ℝ (compactBlock (y U)) := by
  refine dim_pair (su 3) (su 2) (model.cent U) _ _
    (fun _ h => ⟨h.2,h.1.1⟩) (fun _ h => ⟨h.2,h.1.1⟩) ?_
  intro a
  rw [in_compact (W := U) (x U),in_compact (W := U) (y U)]
  constructor
  · intro ha
    constructor <;> intro u
    · rw [← x_diag hu]
      exact congrArg (fun m : Gauge => m.fst.val) (ha u.val u.property)
    · rw [← y_diag hu]
      exact congrArg (fun m : Gauge => m.snd.val) (ha u.val u.property)
  rintro ⟨ha,hb⟩ t ht
  let u : U := ⟨t,ht⟩
  apply gauge_ext <;> apply Subtype.ext
  · change ad u.val.fst.val a.fst.val = 0
    rw [x_diag hu,ha]
  · change ad u.val.snd.val a.snd.val = 0
    rw [y_diag hu,hb]

theorem act_x (hu : U ≤ H) (u : U) (z : Matter) (i j : Fin 3) :
    X (act u.val z) i j =
    Complex.I * ↑⟪x U i - x U j + y U 0,u⟫ * X z i j := by
  rw [X_act,part,x_diag hu,y_diag hu, Matrix.add_apply,diag_entry]
  simp only [diagM,diagonal_apply_eq,diagonal_apply_ne _ (show (0:Fin 2) ≠ 1 from by decide),
    zero_smul,add_zero,Matrix.smul_apply,smul_eq_mul,inner_add_left,inner_sub_left]
  push_cast
  ring

theorem act_y (hu : U ≤ H) (u : U) (z : Matter) (i j : Fin 3) :
    Y (act u.val z) i j =
    Complex.I * ↑⟪x U i - x U j + y U 1,u⟫ * Y z i j := by
  rw [Y_act,part,x_diag hu,y_diag hu, Matrix.add_apply,diag_entry]
  simp only [diagM,diagonal_apply_eq,diagonal_apply_ne _ (show (1:Fin 2) ≠ 0 from by decide),
    zero_smul,zero_add,Matrix.smul_apply,smul_eq_mul,inner_add_left,inner_sub_left]
  push_cast
  ring

theorem fixed_rank (hu : U ≤ H) :
    finrank ℝ (model.fixed U) =
      finrank ℝ (block (x U) (y U 0)) + finrank ℝ (block (x U) (y U 1)) := by
  refine dim_pair (sl 3) (sl 3) (model.fixed U) _ _
    (fun _ h => h.1) (fun _ h => h.1) ?_
  intro z
  change z ∈ model.fixed U ↔ X z ∈ _ ∧ Y z ∈ _
  rw [in_block (W := U) _ _ _ (X_trace z),in_block (W := U) _ _ _ (Y_trace z)]
  constructor
  · intro hz
    constructor <;> intro u i j
    · rw [← act_x hu u z i j, show act u.val z = 0 from hz u.val u.property]
      rfl
    · rw [← act_y hu u z i j, show act u.val z = 0 from hz u.val u.property]
      rfl
  rintro ⟨hx,hy⟩ t ht
  let u : U := ⟨t,ht⟩
  change act u.val z = 0
  apply matter_ext <;> apply Matrix.ext <;> intro i j
  · rw [act_x hu,hx]; rfl
  · rw [act_y hu,hy]; rfl

theorem diagonal_bound (U : Submodule ℝ Gauge) (hu : U ≤ H) : model.excess U ≤ 0 := by
  have h := estimate (W := U) (x U) (y U) (y_neg U) (separates hu)
  unfold Action.excess
  rw [fixed_rank hu,central_rank hu]
  omega

theorem model_test : model.Test := test_of_cartan diagonal_bound

theorem higgsless : model.Higgsless := model.zero_of_test model_test

end Torus.Second
