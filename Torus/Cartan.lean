module

public import Torus.Product
public import Torus.Conjugacy

@[expose] public section

/-! We use the diagonal Cartan of the two compact matrix factors. Even on
a subspace where some eigenvalues agree or vanish, the seven defining
coordinates taken together still separate points. -/
noncomputable section
open Module Submodule LinearMap
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
namespace Torus.VI
set_option maxHeartbeats 1000000

theorem group_ext {a b : GroupAlg} (h : a.fst = b.fst) (k : a.snd = b.snd) : a = b :=
  (WithLp.linearEquiv 2 ℝ (Gauge 4 true × Gauge 3 false)).injective (Prod.ext h k)

theorem bracket_alt (a b : GroupAlg) : bracket a b = -bracket b a :=
  group_ext (gaugeBr_alt _ _) (gaugeBr_alt _ _)

theorem bracket_jacobi (a b c : GroupAlg) :
    bracket a (bracket b c) = bracket (bracket a b) c + bracket b (bracket a c) :=
  group_ext (gaugeBr_jacobi _ _ _) (gaugeBr_jacobi _ _ _)

theorem bracket_inv (a b c : GroupAlg) :
    ⟪bracket a b,c⟫ = -⟪b,bracket a c⟫ := by
  simp only [WithLp.prod_inner_apply,WithLp.ofLp_fst,WithLp.ofLp_snd,
    bracket_fst,bracket_snd,gaugeBr_inv,neg_add]

def H : Submodule ℝ GroupAlg :=
  ((LinearMap.range (gaugeDiag 4 true)).prod (LinearMap.range (gaugeDiag 3 false))).comap
    (WithLp.linearEquiv 2 ℝ (Gauge 4 true × Gauge 3 false)).toLinearMap

theorem mem_H (a : GroupAlg) : a ∈ H ↔
    a.fst ∈ LinearMap.range (gaugeDiag 4 true) ∧
    a.snd ∈ LinearMap.range (gaugeDiag 3 false) := Iff.rfl

theorem H_abelian {a b : GroupAlg} (ha : a ∈ H) (hb : b ∈ H) : bracket a b = 0 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (mem_H a).mp ha
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩⟩ := (mem_H b).mp hb
  apply group_ext
  · rw [bracket_fst,← hx,← hz,gaugeDiag_comm,WithLp.zero_fst]
  · rw [bracket_snd,← hy,← hw,gaugeDiag_comm,WithLp.zero_snd]

def regular : GroupAlg :=
  WithLp.toLp 2 (gaugeDiag 4 true (regularValues 4),gaugeDiag 3 false (regularValues 3))

theorem regular_mem : regular ∈ H :=
  (mem_H regular).mpr ⟨⟨regularValues 4,rfl⟩,⟨regularValues 3,rfl⟩⟩

theorem regular_central (a : GroupAlg) (h : bracket regular a = 0) : a ∈ H :=
  (mem_H a).mpr ⟨gauge_regular _ (congrArg WithLp.fst h),
    gauge_regular _ (congrArg WithLp.snd h)⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem cartan_test (A : Action GroupAlg V) (hbr : A.br = bracket)
    (h : ∀ U, U ≤ H → A.excess U ≤ 0) : A.Test := by
  intro T ht
  have jac : ∀ a b c, A.br a (A.br b c) = A.br (A.br a b) c + A.br b (A.br a c) := by
    rw [hbr]
    exact bracket_jacobi
  have hab : A.Abelian H := by
    intro a ha b hb
    rw [hbr]
    exact H_abelian hb ha
  have hreg : ∀ a, A.br regular a = 0 → a ∈ H := by
    rw [hbr]
    exact regular_central
  obtain ⟨U,hu,he⟩ := A.move_into jac H regular regular_mem hab hreg T ht
  have hb := he.trans_le (h U hu)
  unfold Action.excess at hb
  omega

def diagonalEntry {n : ℕ} (sp : Bool) (i : Fin n) : Gauge n sp →ₗ[ℝ] ℝ :=
  Complex.imCLM.toLinearMap.comp
    ((Matrix.entryLinearMap ℝ ℂ (i,false) (i,false)).comp (Gauge n sp).subtype)

theorem diagonalEntry_spec {n : ℕ} (sp : Bool) (i : Fin n) (x : Fin n → ℝ) :
    diagonalEntry sp i (gaugeDiag n sp x) = x i := by
  change ((gaugeDiag n sp x).val (i,false) (i,false)).im = _
  simp [signedAt]

attribute [local instance 1100] InnerProductSpace.toNormedSpace NormedSpace.toModule
attribute [local instance 1100] NormedAddCommGroup.toAddCommGroup

def xCharge (U : Submodule ℝ GroupAlg) (i : Fin 4) : U :=
  (InnerProductSpace.toDual ℝ U).symm (toContinuousLinearMap
    ((diagonalEntry true i).comp ((WithLp.fstₗ 2 ℝ _ _).comp U.subtype)))

def yCharge (U : Submodule ℝ GroupAlg) (i : Fin 3) : U :=
  (InnerProductSpace.toDual ℝ U).symm (toContinuousLinearMap
    ((diagonalEntry false i).comp ((WithLp.sndₗ 2 ℝ _ _).comp U.subtype)))

variable {U : Submodule ℝ GroupAlg}

theorem diag_fst (hu : U ≤ H) (u : U) :
    u.val.fst = gaugeDiag 4 true (fun i => ⟪xCharge U i,u⟫) := by
  obtain ⟨x,hx⟩ := ((mem_H _).mp (hu u.property)).1
  rw [← hx]
  congr 1
  funext i
  rw [xCharge,InnerProductSpace.toDual_symm_apply]
  change x i = diagonalEntry true i u.val.fst
  rw [← hx, diagonalEntry_spec]

theorem diag_snd (hu : U ≤ H) (u : U) :
    u.val.snd = gaugeDiag 3 false (fun i => ⟪yCharge U i,u⟫) := by
  obtain ⟨y,hy⟩ := ((mem_H _).mp (hu u.property)).2
  rw [← hy]
  congr 1
  funext i
  rw [yCharge,InnerProductSpace.toDual_symm_apply]
  change y i = diagonalEntry false i u.val.snd
  rw [← hy, diagonalEntry_spec]

theorem charge_rank (hu : U ≤ H) :
    crk (List.ofFn (xCharge U) ++ List.ofFn (yCharge U)) = ↑(finrank ℝ U) := by
  apply rank_of_separates (W := U)
  intro u h
  have hx : (fun i => ⟪xCharge U i,u⟫) = 0 :=
    funext fun i => h _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hy : (fun i => ⟪yCharge U i,u⟫) = 0 :=
    funext fun i => h _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  apply Subtype.ext
  change u.val = 0
  apply group_ext
  · rw [diag_fst hu, hx, map_zero, WithLp.zero_fst]
  · rw [diag_snd hu, hy, map_zero, WithLp.zero_snd]

end Torus.VI
