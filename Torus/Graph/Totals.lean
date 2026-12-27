module

public import Torus.Graph.Families
public import Torus.Graph.Dimensions
public import Torus.Graph.Estimate

@[expose] public section

/-! With the trivial torus all weights vanish. The same counting formulas
then give the full dimensions of the field space and gauge algebra. -/
noncomputable section
open Module Torus.VI
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph
set_option maxHeartbeats 1200000
namespace Diagram
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]

theorem dimensions :
    (finrank ℝ d.Field : ℤ) = 8*d.edges d.ranks ∧
    (finrank ℝ d.Algebra : ℤ) = 2*d.nodes d.ranks - d.sign d.ranks := by
  let x : ∀ i, Fin (d.rank i) → ℝ := fun _ _ => 0
  let y := fun i => List.ofFn (x i)
  have he (i t) (h : t ∈ y i) : t = 0 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    rfl
  have hm : mult y 0 = d.ranks := by
    funext i
    rw [mult,freq_count]
    simp [y,x,ranks,List.ofFn_const]
  have hy (i t) (h : t ∈ y i) : t ∈ insert (0:ℝ) (∅ : Finset ℝ) := by simp [he i t h]
  have hn (i t) (h : t ∈ y i) : 0 ≤ t := (he i t h).symm.le
  have hz : d.diag x = 0 := by
    ext u i
    rw [diag_apply]
    simp [x,← Pi.zero_def]
  have hg : d.model.cent (d.diag x).range = ⊤ := by
    rw [hz,LinearMap.range_zero]
    apply eq_top_iff.mpr
    intro a _ b hb
    rw [show b = 0 from hb, map_zero,LinearMap.zero_apply]
  have hf : d.model.fixed (d.diag x).range = ⊤ := by
    rw [hz,LinearMap.range_zero]
    apply eq_top_iff.mpr
    intro a _ b hb
    rw [show b = 0 from hb, map_zero,LinearMap.zero_apply]
  have h₁ := d.matter_dim x
  have h₂ := d.central_dim x
  rw [hf,finrank_top,d.matter_count y (by simp) hy hn,hm,Finset.sum_empty] at h₁
  rw [hg,finrank_top,d.gauge_count y (by simp) hy hn,hm,Finset.sum_empty,add_zero] at h₂
  exact ⟨by linarith only [h₁],h₂⟩

end Diagram

theorem e7_dimensions : finrank ℝ e7.Field = 4*392 ∧ finrank ℝ e7.Algebra = 399 := by
  obtain ⟨h₁,h₂⟩ := e7.dimensions
  norm_num [Diagram.edges,Diagram.nodes,Diagram.sign,Diagram.ranks,e7,Fin.sum_univ_succ] at h₁ h₂
  omega

theorem e8_dimensions : finrank ℝ e8.Field = 4*1232 ∧ finrank ℝ e8.Algebra = 1240 := by
  obtain ⟨h₁,h₂⟩ := e8.dimensions
  norm_num [Diagram.edges,Diagram.nodes,Diagram.sign,Diagram.ranks,e8,Fin.sum_univ_succ] at h₁ h₂
  omega

theorem evenD_dimensions (k : ℕ) :
    let n := 4 + 2*(k:ℤ)
    3*(finrank ℝ (evenD k).Field : ℤ) = 4*n*(n-2)*(2*n+1) ∧
    3*(finrank ℝ (evenD k).Algebra : ℤ) = n*(n-1)*(2*n-1) ∧
    4*(finrank ℝ (evenD k).Algebra : ℤ) - (finrank ℝ (evenD k).Field : ℤ) = 4*n := by
  obtain ⟨hn,he,hs⟩ := Arm.counts k (evenD k).ranks
  obtain ⟨h₁,h₂⟩ := (evenD k).dimensions
  rw [he,Arm.ranks_eq,Arm.encode_weights] at h₁
  rw [hn,hs,Arm.ranks_eq,Arm.encode_weights] at h₂
  obtain ⟨_,hm,hg,hf⟩ := Checks.rowV k
  simp only [Tree.counts,D.graph,List.map_nil,List.sum_nil,add_zero] at hm hg hf
  dsimp only
  exact ⟨by linarith only [hm,h₁],by linarith only [hg,h₂],by linarith only [hf,h₁,h₂]⟩

end Torus.Graph
