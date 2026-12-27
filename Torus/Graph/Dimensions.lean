module

public import Torus.Graph.Cartan
public import Torus.ProductCentral
public import Torus.Indexed

@[expose] public section

/-! The centralizer splits over nodes and the neutral matter over edges.
The common parameter space W need not split over the gauge factors. -/
noncomputable section
open Torus.VI Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Graph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000

theorem dimension_pi {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    (K : Submodule ℝ (PiLp 2 V)) (U : ∀ i, Submodule ℝ (V i))
    (h : ∀ z, z ∈ K ↔ ∀ i, z i ∈ U i) :
    (finrank ℝ K : ℤ) = ∑ i, (finrank ℝ (U i) : ℤ) := by
  let e : K ≃ₗ[ℝ] (∀ i, ↥(U i)) :=
    { toFun := fun z i => ⟨z.val i,(h z.val).mp z.property i⟩
      invFun := fun y => ⟨WithLp.toLp 2 (fun i => (y i).val), (h _).mpr fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,finrank_pi_fintype,Nat.cast_sum]

section Edge
variable {n m : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (x : Fin n → W) (y : Fin m → W)

def neutralLink : Submodule ℝ (Link n m) where
  carrier := {z | ∀ p : I n × I m, signedAt x p.1 + signedAt y p.2 ≠ 0 → z p = 0}
  zero_mem' := by intros p _; rfl
  add_mem' := by intro z w hz hw p hp; simp [hz p hp,hw p hp]
  smul_mem' := by intro c z hz p hp; simp [hz p hp]

theorem neutralLink_mem (z : Link n m) :
    z ∈ neutralLink x y ↔ ∀ u : W, Link.act
      (gaugeDiag n true (fun j => ⟪x j,u⟫)).val
      (gaugeDiag m false (fun j => ⟪y j,u⟫)).val z = 0 := by
  have he (p : I n × I m) (u : W) :
      Link.act (gaugeDiag n true (fun j => ⟪x j,u⟫)).val
        (gaugeDiag m false (fun j => ⟪y j,u⟫)).val z p =
        Complex.I * ↑⟪signedAt x p.1 + signedAt y p.2,u⟫ * z p := by
    simp [Link.entry,onTwo,Matrix.diagonal_apply, signedAt_inner,inner_add_left]
    ring
  constructor
  · intro h u
    apply PiLp.ext; intro p
    rw [he]
    by_cases hp : signedAt x p.1 + signedAt y p.2 = 0
    · simp [hp]
    · simp [h p hp]
  · intro h p hp
    let t := signedAt x p.1 + signedAt y p.2
    have hh := he p t
    rw [h] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (real_inner_self_pos.mpr hp).ne'))

theorem neutralLink_dim [LinearOrder W] :
    (finrank ℝ (neutralLink x y) : ℤ) =
      2 * freq (tensor (signed (List.ofFn x)) (signed (List.ofFn y))) 0 := by
  let S := {p : I n × I m // signedAt x p.1 + signedAt y p.2 = 0}
  let e : neutralLink x y →ₗ[ℝ] (S → ℂ) :=
    { toFun := fun z p => z.val p.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective e := by
    constructor
    · intro z w h
      apply Subtype.ext; apply PiLp.ext; intro p
      by_cases hp : signedAt x p.1 + signedAt y p.2 = 0
      · exact congrFun h ⟨p,hp⟩
      · rw [z.property p hp,w.property p hp]
    · intro f
      let z : Link n m := WithLp.toLp 2 fun p =>
        if hp : signedAt x p.1 + signedAt y p.2 = 0 then f ⟨p,hp⟩ else 0
      have hz : z ∈ neutralLink x y := fun p hp => dite_eq_right hp
      refine ⟨⟨z,hz⟩,?_⟩
      funext p
      exact dite_eq_left p.property
  rw [(LinearEquiv.ofBijective e hb).finrank_eq,finrank_real_of_complex,finrank_pi,tensor_card]
  simp only [Nat.cast_mul,Nat.cast_ofNat,S]
end Edge

namespace Diagram
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (x : ∀ i, Fin (d.rank i) → W) [LinearOrder W]

theorem central_dim :
    (finrank ℝ (d.model.cent (d.diag x).range) : ℤ) =
      ∑ i, freq ((if d.sp i then sym2 else wedge2) (signed (List.ofFn (x i)))) 0 := by
  rw [dimension_pi _ (fun i => gaugeCentral (d.sp i) (x i)) ?_]
  · exact Finset.sum_congr rfl fun i _ => gaugeCentral_freq _ _
  · intro z
    constructor
    · intro h i u
      exact congrArg (fun y : d.Algebra => y i) (h _ ⟨u,rfl⟩)
    · rintro h _ ⟨u,rfl⟩
      exact PiLp.ext fun i => h i u

theorem matter_dim :
    (finrank ℝ (d.model.fixed (d.diag x).range) : ℤ) =
      2 * ∑ l, freq (tensor (signed (List.ofFn (x (d.left l))))
        (signed (List.ofFn (x (d.right l))))) 0 := by
  rw [dimension_pi _ (fun l => neutralLink (x (d.left l)) (x (d.right l))) ?_]
  · simp_rw [neutralLink_dim]
    rw [Finset.mul_sum]
  · intro z
    simp_rw [neutralLink_mem]
    constructor
    · intro h l u
      exact congrArg (fun y : d.Field => y l) (h _ ⟨u,rfl⟩)
    · rintro h _ ⟨u,rfl⟩
      exact PiLp.ext fun l => h l u

theorem excess_iff (sep : ∀ u : W, (∀ i j, ⟪x i j,u⟫ = 0) → u = 0) :
    d.model.excess (d.diag x).range ≤ 0 ↔
      2*(finrank ℝ W : ℤ) +
        (∑ l, freq (tensor (signed (List.ofFn (x (d.left l))))
          (signed (List.ofFn (x (d.right l))))) 0) ≤
      2*(∑ i, freq ((if d.sp i then sym2 else wedge2) (signed (List.ofFn (x i)))) 0) := by
  rw [Action.excess,d.matter_dim x,d.central_dim x,LinearMap.finrank_range_of_inj (d.diag_inj x sep)]
  omega

end Diagram
end Torus.Graph
