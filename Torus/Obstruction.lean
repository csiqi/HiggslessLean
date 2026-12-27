module

public import Torus.Action

@[expose] public section

noncomputable section
open Module Submodule LinearMap
open scoped RealInnerProductSpace
namespace Torus

variable {G V : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
namespace Action
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable (A : Action G V)

theorem isoR (i) (x y : V) : ⟪A.R i x,A.R i y⟫ = ⟪x,y⟫ := by
  rw [A.skewR, A.square, inner_neg_right, neg_neg]

theorem skew_self (a : G) (x : V) : ⟪A.ρ a x,x⟫ = 0 := by
  have h := A.skew a x x
  rw [real_inner_comm (A.ρ a x)] at h
  linarith

theorem skewR_self (i) (x : V) : ⟪A.R i x,x⟫ = 0 := by
  have h := A.skewR i x x
  rw [real_inner_comm (A.R i x)] at h
  linarith

theorem swapR (i) (x y : V) : ⟪A.R i x,y⟫ = -⟪A.R i y,x⟫ := by
  rw [A.skewR, real_inner_comm x]

theorem orb_iso {x : V} (hx : A.ZeroMoment x) (i) (a b : G) :
    ⟪A.R i (A.ρ a x), A.ρ b x⟫ = 0 := by
  have h := hx i (A.br a b)
  rw [A.rep, inner_sub_right, real_inner_comm (A.ρ a (A.ρ b x)) (A.R i x), A.skew a (A.ρ b x) (A.R i x),
      real_inner_comm (A.ρ b (A.ρ a x)) (A.R i x), A.skew b (A.ρ a x) (A.R i x), A.comm, A.comm,
      real_inner_comm (A.R i (A.ρ a x)) (A.ρ b x), real_inner_comm (A.R i (A.ρ b x)) (A.ρ a x)] at h
  linarith [A.swapR i (A.ρ b x) (A.ρ a x)]

def hull (U : Submodule ℝ V) : (U × U) × (U × U) →ₗ[ℝ] V where
  toFun := fun z => z.1.1.val + A.R 0 z.1.2.val + (A.R 1 z.2.1.val + A.R 2 z.2.2.val)
  map_add' := by intros; simp [add_comm, add_left_comm, add_assoc]
  map_smul' := by intros; simp [smul_add]

theorem hull_fixed {T : Submodule ℝ G} {U : Submodule ℝ V} (h : U ≤ A.fixed T) :
    (A.hull U).range ≤ A.fixed T := by
  rintro _ ⟨⟨⟨a,b⟩,c,d⟩, rfl⟩
  exact (A.fixed T).add_mem ((A.fixed T).add_mem (h a.property)
    (A.fixed_R (h b.property) 0))
    ((A.fixed T).add_mem (A.fixed_R (h c.property) 1) (A.fixed_R (h d.property) 2))

theorem hull_dim_le (U : Submodule ℝ V) :
    finrank ℝ (A.hull U).range ≤ 4 * finrank ℝ U := by
  have h := (A.hull U).finrank_range_le
  simp only [Module.finrank_prod] at h
  omega

theorem hull_injective {U : Submodule ℝ V}
    (hi : ∀ x ∈ U, ∀ y ∈ U, ∀ i, ⟪A.R i x,y⟫ = 0) :
    Function.Injective (A.hull U) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  rintro ⟨⟨a,b⟩,c,d⟩ hz
  change a.val + A.R 0 b.val + (A.R 1 c.val + A.R 2 d.val) = 0 at hz
  have hab : ⟪a.val,A.R 0 b.val⟫ = 0 := by
    rw [real_inner_comm]; exact hi _ b.property _ a.property _
  have hcd : ⟪A.R 1 c.val,A.R 2 d.val⟫ = 0 := by
    rw [← A.ij, A.anti 0 1 (by decide), inner_neg_right, A.isoR,
      real_inner_comm, hi _ d.property _ c.property, neg_zero]
  have hor : ⟪a.val + A.R 0 b.val,A.R 1 c.val + A.R 2 d.val⟫ = 0 := by
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (A.R 1 c.val) a.val, real_inner_comm (A.R 2 d.val) a.val,
      hi _ c.property _ a.property, hi _ d.property _ a.property,
      A.skewR, A.ij, real_inner_comm (A.R 2 c.val) b.val, hi _ c.property _ b.property,
      ← A.ij, A.isoR, real_inner_comm (A.R 1 d.val) b.val, hi _ d.property _ b.property]
    norm_num
  have aux (x y : V) (ho : ⟪x,y⟫ = 0) (e : x + y = 0) : x = 0 ∧ y = 0 := by
    have he : x = 0 := by
      have z := congrArg (fun v => ⟪x,v⟫) e
      simp only [inner_add_right, ho, add_zero, inner_zero_right] at z
      exact inner_self_eq_zero.mp z
    exact ⟨he, by simpa [he] using e⟩
  obtain ⟨h1,h2⟩ := aux _ _ hor hz
  obtain ⟨ha,hb⟩ := aux _ _ hab h1
  obtain ⟨hc,hd⟩ := aux _ _ hcd h2
  have inj (i) (v : V) (h : A.R i v = 0) : v = 0 := by
    have e := A.square i v
    simpa [h] using e.symm
  change ((a,b),c,d) = (0 : (U × U) × U × U)
  exact Prod.ext (Prod.ext (Subtype.ext ha) (Subtype.ext (inj 0 _ hb)))
    (Prod.ext (Subtype.ext (inj 1 _ hc)) (Subtype.ext (inj 2 _ hd)))

theorem zero_of_test (htest : A.Test) : A.Higgsless := by
  intro x hx
  by_contra hn
  obtain ⟨T,ht,hf,hk⟩ := A.max_stabilizer x
  let S := (A.orb T x).range
  let U := (ℝ ∙ x) ⊔ S
  have hu : U ≤ A.fixed T := sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf))
    (A.orb_fixed hf)
  have hi : ∀ v ∈ U, ∀ w ∈ U, ∀ i, ⟪A.R i v,w⟫ = 0 := by
    intro v hv w hw i
    obtain ⟨v',hv',_,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨w',hw',_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv'
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw'
    change ⟪A.R i (r • x + A.ρ a.val x),s • x + A.ρ b.val x⟫ = 0
    have hax : ⟪A.R i (A.ρ a.val x),x⟫ = 0 := by rw [A.swapR,hx i,neg_zero]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, A.skewR_self, hax, hx i, A.orb_iso hx i, mul_zero, add_zero]
  have hdis : Disjoint (ℝ ∙ x) S := by
    rw [Submodule.disjoint_def]
    rintro u hu ⟨a,ha⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
    change A.ρ a.val x = r • x at ha
    have h := A.skew_self a.val x
    rw [ha,real_inner_smul_left] at h
    have hr := (mul_eq_zero.mp h).resolve_right (real_inner_self_pos.mpr hn).ne'
    rw [hr,zero_smul]
  have huD := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ x) S
  rw [hdis.eq_bot, finrank_span_singleton hn, finrank_bot,add_zero] at huD
  have hb := Submodule.finrank_mono (A.hull_fixed hu)
  rw [LinearMap.finrank_range_of_inj (A.hull_injective hi)] at hb
  simp only [Module.finrank_prod] at hb
  have hr := (A.orb T x).finrank_range_add_finrank_ker
  change finrank ℝ U = 1 + finrank ℝ S at huD
  change finrank ℝ S + _ = _ at hr
  have h := htest T ht
  omega

end Action
end Torus
