module

public import Torus.Flats

@[expose] public section

/-!
A weight decomposition on a Cartan can be supplied in real coordinates.
A rotation plane uses two slots with the same vanishing condition. Only
the kernels of the diagonal transformations are needed.
-/
noncomputable section
open Module Submodule LinearMap
open scoped RealInnerProductSpace
namespace Torus

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

structure Spectrum (B : G →ₗ[ℝ] V →ₗ[ℝ] V) (H : Submodule ℝ G) where
  Slot : Type
  [finite : Fintype Slot]
  coord : V ≃ₗ[ℝ] (Slot → ℝ)
  weight : Slot → G →ₗ[ℝ] ℝ
  diag : ∀ t ∈ H, ∀ x, B t x = 0 ↔ ∀ i, weight i t ≠ 0 → coord x i = 0

attribute [instance] Spectrum.finite

namespace Spectrum
variable {B : G →ₗ[ℝ] V →ₗ[ℝ] V} {H T : Submodule ℝ G} (S : Spectrum B H)
open Classical

def neutral (T : Submodule ℝ G) (i : S.Slot) : Prop := ∀ t ∈ T, S.weight i t = 0
def zeros (T : Submodule ℝ G) : ℤ := Fintype.card {i // S.neutral T i}

theorem fixed_coords (ht : T ≤ H) (x : V) :
    (∀ t ∈ T, B t x = 0) ↔ ∀ i, ¬S.neutral T i → S.coord x i = 0 := by
  constructor
  · intro h i hi
    unfold neutral at hi
    push Not at hi
    obtain ⟨t,hm,hn⟩ := hi
    exact (S.diag t (ht hm) x).mp (h t hm) i hn
  · intro h t hm
    apply (S.diag t (ht hm) x).mpr
    exact fun i hi => h i (fun h' => hi (h' t hm))

/-- Restricting to the neutral coordinates is a linear isomorphism. -/
def restrict (T : Submodule ℝ G) (K : Submodule ℝ V) :
    K →ₗ[ℝ] ({i // S.neutral T i} → ℝ) where
  toFun := fun x i => S.coord x.val i.val
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem bijective (ht : T ≤ H) (K : Submodule ℝ V)
    (hK : ∀ x, x ∈ K ↔ ∀ t ∈ T, B t x = 0) :
    Function.Bijective (S.restrict T K) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply S.coord.injective
    funext i
    by_cases hi : S.neutral T i
    · exact congrFun hxy ⟨i,hi⟩
    · rw [(S.fixed_coords ht _).mp ((hK _).mp x.property) i hi,
        (S.fixed_coords ht _).mp ((hK _).mp y.property) i hi]
  · intro f
    let g : S.Slot → ℝ := fun i => if hi : S.neutral T i then f ⟨i,hi⟩ else 0
    have h : S.coord.symm g ∈ K := by
      rw [hK,S.fixed_coords ht,S.coord.apply_symm_apply]
      intro i hi
      simp [g,hi]
    refine ⟨⟨_,h⟩,?_⟩
    funext i
    change S.coord (S.coord.symm g) i.val = f i
    simp [g,i.property]

theorem dimension (ht : T ≤ H) (K : Submodule ℝ V)
    (hK : ∀ x, x ∈ K ↔ ∀ t ∈ T, B t x = 0) :
    (finrank ℝ K : ℤ) = S.zeros T := by
  have e := LinearEquiv.ofBijective (S.restrict T K) (S.bijective ht K hK)
  rw [e.finrank_eq,Module.finrank_pi]
  rfl

end Spectrum
namespace Action
variable (A : Action G V) {H T : Submodule ℝ G}

theorem close_weights (S : Spectrum A.ρ H) (ht : T ≤ H) (t : G) :
    t ∈ A.close H T ↔ t ∈ H ∧ ∀ i, S.neutral T i → S.weight i t = 0 := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i hi
    by_contra hn
    obtain ⟨x,hx⟩ := (S.bijective ht (A.fixed T) (fun _ => Iff.rfl)).2 (fun _ => 1)
    have h1 : S.coord x.val i = 1 := congrFun hx ⟨i,hi⟩
    have h0 := (S.diag t h.1 x.val).mp (h.2 x.val x.property) i hn
    exact one_ne_zero (h1.symm.trans h0)
  · rintro ⟨hm,h⟩
    refine ⟨hm,?_⟩
    intro x hx
    apply (S.diag t hm x).mpr
    exact fun i hn => (S.fixed_coords ht x).mp hx i (fun h' => hn (h i h'))

theorem finite_flats (S : Spectrum A.ρ H) :
    Set.Finite {T : Submodule ℝ G | T ≤ H ∧ A.close H T = T} := by
  classical
  let f := fun T : Submodule ℝ G => {i : S.Slot | S.neutral T i}
  refine Set.Finite.of_injOn (f := f) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro T ⟨ht,et⟩ U ⟨hu,eu⟩ e
  rw [←et,←eu]
  ext t
  rw [A.close_weights S ht,A.close_weights S hu]
  have he (i) : S.neutral T i ↔ S.neutral U i := Set.ext_iff.mp e i
  simp only [he]

end Action
end Torus
