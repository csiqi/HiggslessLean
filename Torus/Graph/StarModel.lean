module

public import Torus.Graph.StarTest
public import Torus.Graph.Estimate

@[expose] public section

/-! A common central vertex and three arms determine the finite matrix
diagram. We index each edge by its endpoint farther from the center.
This convention keeps the F-term contributions in arm order regardless
of which endpoint carries the symplectic form. -/
namespace Torus.Graph.Tripod
set_option maxHeartbeats 1000000

abbrev Link (p q r : ℕ) := Fin (p-1) ⊕ Fin (q-1) ⊕ Fin (r-1)
abbrev Vertex (p q r : ℕ) := Option (Link p q r)

def tint (s : ℤ) : ℕ → Bool
  | 0 => decide (s = -1)
  | j+1 => !tint s j

variable {p q r : ℕ}

def level : Link p q r → ℕ :=
  Sum.elim Fin.val (Sum.elim Fin.val Fin.val)

def color (s : ℤ) (i : Vertex p q r) : Bool :=
  i.elim (tint s 0) (fun j => tint s (level j + 1))

def prev {J : Type} {n : ℕ} (f : Fin n → J) (i : Fin n) : Option J :=
  if h : i.val = 0 then none else some (f ⟨i.val-1,by omega⟩)

def parent : Link p q r → Vertex p q r :=
  Sum.elim (prev Sum.inl)
    (Sum.elim (prev (fun i => .inr (.inl i))) (prev (fun i => .inr (.inr i))))

private theorem at_prev {J M : Type} {n : ℕ} {f : Fin n → J} {z : Option J → M} {u : ℕ → M}
    (h0 : z none = u 0) (h : ∀ i, z (some (f i)) = u (i.val+1)) (i : Fin n) :
    z (prev f i) = u i.val := by
  unfold prev
  split
  · rename_i he
    rw [he,h0]
  · rw [h]
    congr 1
    simp only
    omega

theorem color_parent (s : ℤ) (j : Link p q r) :
    color s (parent j) = tint s (level j) := by
  rcases j with i|i|i
  · exact at_prev (J := Link p q r) (z := color s) (u := tint s) (f := Sum.inl) rfl (fun _ => rfl) i
  · exact at_prev (J := Link p q r) (z := color s) (u := tint s) (f := fun i => .inr (.inl i)) rfl (fun _ => rfl) i
  · exact at_prev (J := Link p q r) (z := color s) (u := tint s) (f := fun i => .inr (.inr i)) rfl (fun _ => rfl) i

def vector (p q r : ℕ) (t : ℤ) (u v w : ℕ → ℤ) (i : Vertex p q r) : ℤ :=
  i.elim t (Sum.elim (fun j => u (j.val + 1))
    (Sum.elim (fun j => v (j.val + 1)) (fun j => w (j.val + 1))))

def star (p q r : ℕ) (s R : ℤ) (a b c : ℕ → ℤ) : Diagram (Vertex p q r) (Link p q r) where
  sp := color s
  rank i := (vector p q r R a b c i).toNat
  left j := if tint s (level j) then parent j else some j
  right j := if tint s (level j) then some j else parent j
  hl := by
    intro j
    have he : color s (some j) = !tint s (level j) := rfl
    split <;> simp_all [color_parent]
  hr := by
    intro j
    have he : color s (some j) = !tint s (level j) := rfl
    split <;> simp_all [color_parent]

private theorem tint_sign (s : ℤ) (hs : s=1 ∨ s= -1) (v : ℤ) (j : ℕ) :
    (if tint s j then -v else v) = s*((-1)^j*v) := by
  induction j with
  | zero => rcases hs with rfl|rfl <;> simp [tint]
  | succ j ih =>
    rw [tint,pow_succ]
    cases he : tint s j <;> simp [he] at ih ⊢ <;> linarith

variable (p q r : ℕ) (s R : ℤ) (a b c : ℕ → ℤ)

theorem star_nodes (t : ℤ) (u v w : ℕ → ℤ) :
    (star p q r s R a b c).nodes (vector p q r t u v w) =
      t^2 + node p u + node q v + node r w := by
  simp only [Diagram.nodes, Fintype.sum_option,Fintype.sum_sum_type,
    node,Finset.sum_range,vector,Option.elim_none,Option.elim_some,Sum.elim_inl,Sum.elim_inr]
  ring

theorem star_sign (hs : s=1 ∨ s= -1) (t : ℤ) (u v w : ℕ → ℤ) :
    (star p q r s R a b c).sign (vector p q r t u v w) =
      s*(t - signs p u - signs q v - signs r w) := by
  have step (j : ℕ) (z : ℤ) : (if tint s (j+1) then -z else z) = -(s*((-1)^j*z)) := by
    rw [tint_sign s hs,pow_succ]
    ring
  let z := vector p q r t u v w
  let val := fun i : Vertex p q r => if color s i then -z i else z i
  have sa (i : Fin (p-1)) : val (some (.inl i)) = -(s*((-1)^i.val*u (i.val+1))) :=
    step _ _
  have sb (i : Fin (q-1)) : val (some (.inr (.inl i))) = -(s*((-1)^i.val*v (i.val+1))) :=
    step _ _
  have sc (i : Fin (r-1)) : val (some (.inr (.inr i))) = -(s*((-1)^i.val*w (i.val+1))) :=
    step _ _
  have sd : val none = s*((-1)^0*t) := tint_sign s hs t 0
  change (∑ i, val i) = _
  simp only [Fintype.sum_option,Fintype.sum_sum_type,sa,sb,sc,sd,
    pow_zero,one_mul,signs,Finset.sum_range,Finset.sum_neg_distrib,← Finset.mul_sum]
  ring

theorem star_edges (t : ℤ) (u v w : ℕ → ℤ) (hu : u 0 = t) (hv : v 0 = t) (hw : w 0 = t) :
    (star p q r s R a b c).edges (vector p q r t u v w) =
      edge p u + edge q v + edge r w := by
  let z := vector p q r t u v w
  let d := star p q r s R a b c
  have factor (j : Link p q r) : z (d.left j) * z (d.right j) = z (parent j) * z (some j) := by
    simp only [d,star]
    split <;> first | rfl | exact mul_comm _ _
  change (∑ j, z (d.left j) * z (d.right j)) = _
  simp_rw [factor]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  simp only [edge, Finset.sum_range]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· * u (i.val+1)) (at_prev (f := Sum.inl) (z := z) (u := u)
      hu.symm (fun _ => rfl) i)
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· * v (i.val+1)) (at_prev (J := Link p q r) (f := fun j => .inr (.inl j)) (z := z) (u := v)
      hv.symm (fun _ => rfl) i)
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· * w (i.val+1)) (at_prev (J := Link p q r) (f := fun j => .inr (.inr j)) (z := z) (u := w)
      hw.symm (fun _ => rfl) i)

private theorem fits_iff {n : ℕ} {a u : ℕ → ℤ} (ha : ∀ j, j < n → 0 < a j) :
    (∀ j : Fin (n-1), 0 ≤ u (j.val+1) ∧ u (j.val+1) ≤ ((a (j.val+1)).toNat : ℤ))
      ↔ Fits n a u := by
  constructor
  · intro h j hj hlt
    cases j with
    | zero => omega
    | succ i =>
      have ht := h ⟨i,by omega⟩
      exact (Int.toNat_of_nonneg (ha _ hlt).le) ▸ ht
  · intro h j
    rw [Int.toNat_of_nonneg (ha _ (by omega)).le]
    exact h _ (by omega) (by omega)

theorem star_box (hR : 0 < R) (ha : ∀ j, j < p → 0 < a j)
    (hb : ∀ j, j < q → 0 < b j) (hc : ∀ j, j < r → 0 < c j)
    (t : ℤ) (u v w : ℕ → ℤ) :
    (star p q r s R a b c).InBox (vector p q r t u v w) ↔
      (0 ≤ t ∧ t ≤ R) ∧ Fits p a u ∧ Fits q b v ∧ Fits r c w := by
  simp only [Diagram.InBox,star,vector,Option.forall,Sum.forall,Option.elim_some,
    Option.elim_none,Sum.elim_inl,Sum.elim_inr,Int.toNat_of_nonneg hR.le,
    fits_iff ha,fits_iff hb,fits_iff hc]

private def readArm {J : Type} {n : ℕ} (z : Option J → ℤ) (f : Fin n → J) : ℕ → ℤ
  | 0 => z none
  | i+1 => if h : i < n then z (some (f ⟨i,h⟩)) else 0

theorem realize (z : Vertex p q r → ℤ) :
    ∃ (t : ℤ) (u v w : ℕ → ℤ), u 0 = t ∧ v 0 = t ∧ w 0 = t ∧ vector p q r t u v w = z := by
  refine ⟨z none, readArm z (fun i : Fin (p-1) => .inl i),
    readArm z (fun i : Fin (q-1) => .inr (.inl i)),
    readArm z (fun i : Fin (r-1) => .inr (.inr i)), rfl, rfl, rfl, ?_⟩
  funext i
  rcases i with _|i|i|i
  · rfl
  all_goals simp [vector,readArm]

theorem bounded_iff (hs : s=1 ∨ s= -1) (hR : 0 < R)
    (ha : ∀ j, j < p → 0 < a j) (hb : ∀ j, j < q → 0 < b j) (hc : ∀ j, j < r → 0 < c j) :
    (star p q r s R a b c).BoundedGood ↔ Pass p q r s R a b c := by
  have box := star_box p q r s R a b c hR ha hb hc
  constructor
  · intro h t u v w hu hv hw h0 ht fu fv fw
    have hz := (box t u v w).mpr ⟨⟨h0,ht⟩,fu,fv,fw⟩
    have hh := And.intro (h.1 _ hz) (h.2 _ hz)
    rw [star_nodes,star_edges p q r s R a b c t u v w hu hv hw,
      star_sign p q r s R a b c hs] at hh
    exact hh
  · intro h
    let d := star p q r s R a b c
    have aux (z : Vertex p q r → ℤ) (hz : d.InBox z) :
        (0 < d.nodes z → d.edges z < d.nodes z) ∧ d.sign z ≤ 2*(d.nodes z - d.edges z) := by
      obtain ⟨t,u,v,w,hu,hv,hw,rfl⟩ := realize p q r z
      obtain ⟨⟨h0,ht⟩,fu,fv,fw⟩ := (box t u v w).mp hz
      unfold d
      rw [star_nodes,star_edges p q r s R a b c t u v w hu hv hw,
        star_sign p q r s R a b c hs]
      exact h t u v w hu hv hw h0 ht fu fv fw
    exact ⟨fun z hz => (aux z hz).1, fun z hz => (aux z hz).2⟩

end Torus.Graph.Tripod
