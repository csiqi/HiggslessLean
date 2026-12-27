module

public import Torus.Second.Base

@[expose] public section

/-! A matrix entry has charge wᵢ − wⱼ + c. At zero shift the allowed
entries carry one trace relation. At nonzero shift the entire diagonal
already vanishes. We can therefore drop the first diagonal entry in
either case. -/
noncomputable section
open Matrix Module Classical
open scoped ComplexConjugate Matrix.Norms.Frobenius
namespace Torus.Second

set_option maxHeartbeats 800000

variable {W : Type} [AddCommGroup W] {n : ℕ}
  (w : Fin n → W) (c : W)

def block : Submodule ℝ (M n) where
  carrier := {x | x.trace = 0 ∧ ∀ i j, w i - w j + c ≠ 0 → x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨by simp [hx,hy],fun i j h => by simp [ex i j h,ey i j h]⟩
  smul_mem' := by
    rintro r x ⟨hx,ex⟩
    exact ⟨by simp [hx],fun i j h => by simp [ex i j h]⟩

def compactBlock : Submodule ℝ (M n) where
  carrier := {x | x ∈ block w 0 ∧ xᴴ = -x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨Submodule.add_mem _ hx hy,by simp [ex,ey,add_comm]⟩
  smul_mem' := by
    rintro r x ⟨hx,ex⟩
    exact ⟨Submodule.smul_mem _ r hx,by simp [ex]⟩

theorem block_scale (x : M n) (hx : x ∈ block w c) (r : ℂ) :
    r • x ∈ block w c :=
  ⟨by simp [hx.1],fun i j h => by simp [hx.2 i j h]⟩

theorem block_star (x : M n) (hx : x ∈ block w 0) : xᴴ ∈ block w 0 := by
  refine ⟨by simp [hx.1],fun i j h => ?_⟩
  have e : w j - w i + 0 ≠ 0 := by
    simp only [add_zero,ne_eq,sub_eq_zero] at h ⊢
    exact Ne.symm h
  simp [hx.2 j i e]

def complexify : (compactBlock w × compactBlock w) →ₗ[ℝ] block w 0 where
  toFun z := ⟨z.1.val + Complex.I • z.2.val,
    Submodule.add_mem _ z.1.property.1 (block_scale w 0 _ z.2.property.1 _)⟩
  map_add' := by intros; apply Subtype.ext; simp [smul_add]; abel
  map_smul' := by intro r x; apply Subtype.ext; simp [smul_add,smul_comm _ r]

theorem complexify_inj : Function.Injective (complexify w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y⟩ h
  have e : x.val + Complex.I • y.val = 0 := congrArg Subtype.val h
  have t := congrArg Matrix.conjTranspose e
  simp only [conjTranspose_add,conjTranspose_smul,x.property.2,y.property.2,
    Complex.star_def, Complex.conj_I,neg_smul,smul_neg,neg_neg,conjTranspose_zero] at t
  have hy : y.val = 0 := by
    have f : (2:ℂ) • (Complex.I • y.val) = 0 := by
      rw [two_smul]
      calc
        _ = (x.val + Complex.I • y.val) + (-x.val + Complex.I • y.val) := by abel
        _ = 0 := by rw [e,t,zero_add]
    exact (smul_eq_zero.mp ((smul_eq_zero.mp f).resolve_left (by norm_num))).resolve_left Complex.I_ne_zero
  rw [hy, smul_zero, add_zero] at e
  exact Prod.ext (Subtype.ext e) (Subtype.ext hy)

theorem complexify_surj : Function.Surjective (complexify w) := by
  intro x
  let a := (2:ℂ)⁻¹ • (x.val - x.valᴴ)
  let b := (-Complex.I * (2:ℂ)⁻¹) • (x.val + x.valᴴ)
  have ha : a ∈ compactBlock w := by
    refine ⟨block_scale w 0 _ (Submodule.sub_mem _ x.property (block_star w _ x.property)) _,?_⟩
    simp [a,← smul_neg]
  have hb : b ∈ compactBlock w := by
    refine ⟨block_scale w 0 _ (Submodule.add_mem _ x.property (block_star w _ x.property)) _,?_⟩
    simp [b,add_comm]
  refine ⟨(⟨_,ha⟩,⟨_,hb⟩),Subtype.ext ?_⟩
  change a + Complex.I • b = x.val
  have h : Complex.I * (-Complex.I * (2:ℂ)⁻¹) = 2⁻¹ := by
    rw [←mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  rw [show b = _ from rfl,smul_smul,h]
  unfold a
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

theorem double_compact : 2 * finrank ℝ (compactBlock w) = finrank ℝ (block w 0) := by
  have h := (LinearEquiv.ofBijective (complexify w)
    ⟨complexify_inj w,complexify_surj w⟩).finrank_eq
  rw [Module.finrank_prod] at h
  omega

section Read
variable [NeZero n]

abbrev Slot := {p : Fin n × Fin n // p ≠ (0,0) ∧ w p.1 - w p.2 + c = 0}

def read : block w c →ₗ[ℝ] (Slot w c → ℂ) where
  toFun z := fun i => z.val i.val.1 i.val.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem read_inj : Function.Injective (read w c) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have h (i j : Fin n) (hne : (i,j) ≠ (0,0)) : x.val i j = 0 := by
    by_cases he : w i - w j + c = 0
    · exact congrFun hx ⟨(i,j),hne,he⟩
    · exact x.property.2 i j he
  have htr : x.val.trace = x.val 0 0 := by
    apply Finset.sum_eq_single_of_mem (0 : Fin n) (Finset.mem_univ _)
    intro i _ hi
    exact h i i (by simp [hi])
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  by_cases he : (i,j) = (0,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact htr.symm.trans x.property.1
  · exact h i j he

theorem read_surj : Function.Surjective (read w c) := by
  intro f
  let y : M n := Matrix.of (fun i j =>
    if h : (i,j) ≠ (0,0) ∧ w i - w j + c = 0 then f ⟨(i,j),h⟩ else 0)
  let z : M n := y - Matrix.single 0 0 y.trace
  have hz : z ∈ block w c := by
    constructor
    · rw [show z = y - Matrix.single 0 0 y.trace from rfl, trace_sub,
        show (Matrix.single (0:Fin n) (0:Fin n) y.trace).trace = y.trace from by
          simp [Matrix.trace],sub_self]
    · intro i j h
      have h0 : y i j = 0 := by simp [y,h]
      rw [show z = y - Matrix.single 0 0 y.trace from rfl, Matrix.sub_apply,h0,single_apply]
      split
      · rename_i he
        obtain ⟨rfl,rfl⟩ := he
        have hc : c ≠ 0 := by simpa using h
        simp [Matrix.trace,y,hc]
      · simp
  refine ⟨⟨z,hz⟩,?_⟩
  funext p
  rcases p with ⟨⟨i,j⟩,hp,he⟩
  change z i j = f _
  have hn : ¬(0=i ∧ 0=j) := fun h => hp (Prod.ext h.1.symm h.2.symm)
  rw [show z = y - Matrix.single 0 0 y.trace from rfl,Matrix.sub_apply,single_apply,ite_eq_right hn,sub_zero]
  exact dite_eq_left (And.intro hp he)

theorem block_dim :
    (finrank ℝ (block w c) : ℤ) = 2 * (Fintype.card (Slot w c) : ℤ) := by
  rw [(LinearEquiv.ofBijective (read w c) ⟨read_inj w c,read_surj w c⟩).finrank_eq,
      finrank_real_of_complex,Module.finrank_pi]
  simp

end Read
end Torus.Second
