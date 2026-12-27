module

public import Torus.Graph.Connected
public import Torus.Graph.MatchE
public import Torus.Graph.MatchD

@[expose] public section

/-! A classification for ordinary alternating quivers with even orthogonal
defining dimensions. We allow arbitrary finite vertex and link types.
The three alternatives specify ranks, incidence and colors up to relabeling. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram

variable {N L : Type} (d : Diagram N L)

def InPaper : Prop :=
  d.Isomorphic e7 ∨ d.Isomorphic e8 ∨ ∃ k, d.Isomorphic (evenD k)

variable [Fintype N] [Fintype L] [Nonempty N]

theorem classification (hc : d.Connected) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) :
    d.model.Higgsless ↔ d.InPaper := by
  constructor
  · intro hd
    obtain ⟨s,R,p,q,r,a,b,c,hs,h⟩ := d.reduce_to_star hc hb hr hd
    have hq : q = 2 ∨ q = 3 := by
      rcases hs.2 with h|h|h
      · exact .inl h.2.1
      · exact .inr h.2.1
      · exact .inr h.2.1
    rcases hq with hq|hq
    · obtain ⟨k,hk⟩ := Tripod.matchD a b c hs hq
      exact .inr (.inr ⟨k,h.trans hk⟩)
    · rcases Tripod.matchE a b c hs hq with h₇|h₈
      · exact .inl (h.trans h₇)
      · exact .inr (.inl (h.trans h₈))
  · rintro (h|h|⟨k,h⟩)
    · exact (d.higgsless_iff_iso _ h).mpr (e7.higgsless e7_good)
    · exact (d.higgsless_iff_iso _ h).mpr (e8.higgsless e8_good)
    · exact (d.higgsless_iff_iso _ h).mpr ((evenD k).higgsless (evenD_good k))

theorem off_list (hc : d.Connected) (hb : d.Balanced d.ranks)
    (hr : ∀ i, (if d.sp i then 1 else 2) ≤ d.rank i) (hn : ¬d.InPaper) :
    ∃ x : d.Field, d.model.ZeroMoment x ∧ x ≠ 0 := by
  have h := mt (d.classification hc hb hr).mp hn
  unfold Action.Higgsless at h
  push Not at h
  exact h

end Torus.Graph.Diagram
