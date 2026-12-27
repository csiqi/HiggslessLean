module

public import Torus.Graph.Rep

@[expose] public section

/-! A family of defining characters parametrizes a diagonal subspace.
For the reverse construction we read off the diagonal entries themselves. -/
noncomputable section
open Torus.VI Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.Graph.Diagram
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]

def H : Submodule ℝ d.Algebra where
  carrier := {a | ∀ i, a i ∈ (gaugeDiag (d.rank i) (d.sp i)).range}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := by intro a b ha hb i; exact Submodule.add_mem _ (ha i) (hb i)
  smul_mem' := by intro r a ha i; exact Submodule.smul_mem _ r (ha i)

theorem H_ab : d.model.Abelian d.H := by
  intro a ha b hb
  apply PiLp.ext
  intro i
  obtain ⟨x,hx⟩ := ha i
  obtain ⟨y,hy⟩ := hb i
  change gaugeBr _ _ (b i) (a i) = 0
  rw [← hx,← hy,gaugeDiag_comm]

def regular : d.Algebra := WithLp.toLp 2 fun i =>
  gaugeDiag _ _ (regularValues (d.rank i))

theorem move (T : Submodule ℝ d.Algebra) (ht : d.model.Abelian T) :
    ∃ U, U ≤ d.H ∧ d.model.excess T = d.model.excess U := by
  refine d.model.move_into d.jac d.H d.regular (fun i => ⟨_,rfl⟩) d.H_ab ?_ T ht
  intro a ha i
  exact gauge_regular (a i) (congrArg (fun x : d.Algebra => x i) ha)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def diag (x : ∀ i, Fin (d.rank i) → W) : W →ₗ[ℝ] d.Algebra where
  toFun u := WithLp.toLp 2 fun i => gaugeDiag _ _ (fun j => ⟪x i j,u⟫)
  map_add' := by
    intro a b
    apply PiLp.ext
    intro i
    change gaugeDiag _ _ _ = gaugeDiag _ _ _ + gaugeDiag _ _ _
    rw [← map_add]
    congr 1
    funext j
    exact inner_add_right _ _ _
  map_smul' := by
    intro r a
    apply PiLp.ext
    intro i
    change gaugeDiag _ _ _ = r • gaugeDiag _ _ _
    rw [← map_smul]
    congr 1
    funext j
    exact real_inner_smul_right _ _ _

theorem diag_apply (x : ∀ i, Fin (d.rank i) → W) (u : W) (i : N) :
    d.diag x u i = gaugeDiag _ _ (fun j => ⟪x i j,u⟫) := rfl

theorem diag_inj (x : ∀ i, Fin (d.rank i) → W)
    (sep : ∀ u : W, (∀ i j, ⟪x i j,u⟫ = 0) → u = 0) :
    Function.Injective (d.diag x) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro u h
  change d.diag x u = 0 at h
  apply sep
  intro i j
  have e : gaugeDiag (d.rank i) (d.sp i) (fun k => ⟪x i k,u⟫) = 0 :=
    congrArg (fun z : d.Algebra => z i) h
  rw [← map_zero (gaugeDiag (d.rank i) (d.sp i))] at e
  exact congrFun (gaugeDiag_injective _ _ e) j

theorem diag_ab (x : ∀ i, Fin (d.rank i) → W) :
    d.model.Abelian (d.diag x).range := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  exact d.H_ab (x := d.diag x u) (fun _ => ⟨_,rfl⟩) (d.diag x v) (fun _ => ⟨_,rfl⟩)

attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

def charge (U : Submodule ℝ d.Algebra) (i : N) (j : Fin (d.rank i)) : U :=
  (InnerProductSpace.toDual ℝ U).symm (LinearMap.toContinuousLinearMap
    ((diagonalEntry (d.sp i) j).comp ((PiLp.projₗ 2 _ i).comp U.subtype)))

theorem diag_charge {U : Submodule ℝ d.Algebra} (h : U ≤ d.H) :
    d.diag (d.charge U) = U.subtype := by
  apply LinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  obtain ⟨x,hx⟩ := h u.property i
  rw [diag_apply]
  change _ = u.val i
  rw [← hx]
  congr 1
  funext j
  rw [charge,InnerProductSpace.toDual_symm_apply]
  change diagonalEntry (d.sp i) j (u.val i) = _
  rw [← hx,diagonalEntry_spec]

theorem charge_sep {U : Submodule ℝ d.Algebra} (h : U ≤ d.H) (u : U)
    (hz : ∀ i j, ⟪d.charge U i j,u⟫ = 0) : u = 0 := by
  apply Subtype.ext
  change U.subtype u = 0
  rw [← d.diag_charge h]
  apply PiLp.ext
  intro i
  rw [diag_apply,show (fun j => ⟪d.charge U i j,u⟫) = 0 from funext (hz i),map_zero]
  rfl

end Torus.Graph.Diagram
