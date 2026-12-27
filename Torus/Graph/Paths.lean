module
public import Torus.Graph.Branch
public import Torus.Graph.Advance
public import Torus.Graph.StarModel

@[expose] public section

/-! The corrected rank decreases from the fork. Two arms cannot meet
because every noncentral vertex on an arm has a unique incoming edge. -/
namespace Torus.Graph.Diagram
open Tripod
variable {N L : Type} {d : Diagram N L} {i j k m : N} {e f g : L} {p q r : ℕ}

theorem Joins.other_eq (h : d.Joins e i j) (h' : d.Joins e i k) : j = k := by
  unfold Joins at *
  grind

theorem Joins.descends (h : d.Joins e i j) (h' : d.Joins e k m)
    (ha : d.level j < d.level i) (hb : d.level m < d.level k) : j = m := by
  unfold Joins at *
  grind

namespace Branch
variable (a : d.Branch i e p) (b : d.Branch i f q)

theorem down (n : ℕ) (h : n+1 < p) : d.level (a.point (n+1)) < d.level (a.point n) :=
  a.falls n h

theorem below (n : ℕ) (h : n+1 < p) : d.level (a.point (n+1)) < d.level i := by
  induction n with
  | zero => simpa only [a.root] using a.down 0 h
  | succ n ih => exact (a.down _ h).trans (ih (by omega))

theorem lower (n : ℕ) (h : n+1 < p) : a.point (n+1) ≠ i := by
  intro h'
  have e := a.below n h
  rw [h'] at e
  exact lt_irrefl _ e

theorem incoming (n : ℕ) (h : n+1 < p) {l : L} {v : N}
    (hl : d.Joins l (a.point (n+1)) v) (hv : d.level (a.point (n+1)) < d.level v) :
    l = a.link n := by
  rcases a.covers n h l v hl with e|⟨ht,rfl⟩
  · exact e
  · rw [hl.other_eq (a.joins _ ht)] at hv
    exact absurd hv (not_lt.mpr (a.down _ ht).le)

theorem coincide (n m : ℕ) (hn : n+1 < p) (hm : m+1 < q)
    (he : a.point (n+1) = b.point (m+1)) : n = m ∧ e = f := by
  have parent (x y : ℕ) (hx : x+1 < p) (hy : y+1 < q)
      (he : a.point (x+1) = b.point (y+1)) :
      a.point x = b.point y ∧ b.link y = a.link x := by
    have ht := (b.joins y hy).symm
    have hk := b.down y hy
    rw [← he] at ht hk
    have hh := a.incoming _ hx ht hk
    rw [hh] at ht
    exact ⟨(a.joins _ hx).symm.other_eq ht,hh⟩
  induction n generalizing m with
  | zero =>
    obtain ⟨hy,hx⟩ := parent _ _ hn hm he
    cases m with
    | zero => rw [a.first,b.first] at hx; exact ⟨rfl,hx.symm⟩
    | succ m => rw [a.root] at hy; exact absurd hy.symm (b.lower m (by omega))
  | succ n ih =>
    have hy := (parent _ _ hn hm he).1
    cases m with
    | zero => rw [b.root] at hy; exact absurd hy (a.lower n (by omega))
    | succ m =>
      obtain ⟨h,k⟩ := ih m (by omega) (by omega) hy
      exact ⟨by omega,k⟩

theorem tint_point (n : ℕ) (h : n < p) : d.sp (a.point n) = tint (d.polarity i) n := by
  induction n with
  | zero => rw [a.root]; cases h : d.sp i <;> simp [tint,polarity,h]
  | succ n ih => rw [(a.joins n h).opposite,ih (by omega),tint]

theorem first_end : d.Joins e i (a.point 1) := by
  have he := a.joins 0 (by have := a.ray.size; omega)
  rwa [a.first,a.root] at he

end Branch
end Torus.Graph.Diagram
