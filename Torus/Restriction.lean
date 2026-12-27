module

public import Torus.Definitions

@[expose] public section

/-! Restriction to a subspace commutes with the character operations. -/
namespace Torus.VI
variable {W U : Type} [AddCommGroup W] [AddCommGroup U] [Module ℝ W] [Module ℝ U]
  (f : W →ₗ[ℝ] U)

@[simp] theorem map_signed (x : List W) : (signed x).map f = signed (x.map f) := by
  induction x <;> simp_all [signed]

@[simp] theorem map_tensor (x y : List W) :
    (tensor x y).map f = tensor (x.map f) (y.map f) := by
  simp [tensor, List.map_flatMap, List.flatMap_map, Function.comp_def]

@[simp] theorem map_wedge2 (x : List W) : (wedge2 x).map f = wedge2 (x.map f) := by
  induction x <;> simp_all [wedge2, Function.comp_def]

@[simp] theorem map_sym2 (x : List W) : (sym2 x).map f = sym2 (x.map f) := by
  simp [sym2, Function.comp_def]

@[simp] theorem map_wedge3 (x : List W) : (wedge3 x).map f = wedge3 (x.map f) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [wedge3, List.map_append, ih, List.map_cons, wedge3, ← map_wedge2]
    simp only [List.map_map, Function.comp_def, map_add]

end Torus.VI
