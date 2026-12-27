module
public import Torus.Graph.Reconstruction
public import Torus.Graph.Classification
public import Torus.Graph.Center
public import Torus.Graph.Slope

@[expose] public section

/-! Where does the hypothesis of a trivalent tree enter? We can deduce
it from balance and Higgslessness on any connected diagram. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram

theorem Isomorphic.trans {N L P Q U W : Type} {d : Diagram N L} {d' : Diagram P Q}
    {d'' : Diagram U W} (h : d.Isomorphic d') (k : d'.Isomorphic d'') : d.Isomorphic d'' := by
  obtain ⟨f,g,hs,hr,he⟩ := h
  obtain ⟨u,v,ha,hb,hc⟩ := k
  refine ⟨f.trans u,g.trans v,fun i => (ha (f i)).trans (hs i),
    fun i => (hb (f i)).trans (hr i),fun l => ?_⟩
  have hl := hc (g l)
  rcases he l with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hl
  · exact hl
  · exact hl.symm

variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L] [Nonempty N]

theorem reduce_to_star (hc : d.Connected) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (hd : d.model.Higgsless) :
    ∃ (s R : ℤ) (p q r : ℕ) (a : Ray s R p) (b : Ray s R q) (c : Ray s R r),
      Tripod.Listed a b c ∧ d.Isomorphic (Tripod.star p q r s R a.rank b.rank c.rank) := by
  obtain ⟨i,e,f,g,p,q,r,a,b,c,hpq,hqr,h₁,h₂,h₃,hall,hsum⟩ :=
    d.center hb hr hd (fun he hlt => d.branch hd hb hr he hlt)
  have h := a.reconstruct b c hc h₁ h₂ h₃ hall
  have ht := ((a.tree b c).higgsless_iff_iso d h).mpr hd
  have hs : d.polarity i = 1 ∨ d.polarity i = -1 := by unfold polarity; split <;> simp
  exact ⟨_,_,_,_,_,a.ray,b.ray,c.ray,
    (Tripod.classification a.ray b.ray c.ray hs hpq hqr hsum).mp ht,h.symm⟩

end Torus.Graph.Diagram
