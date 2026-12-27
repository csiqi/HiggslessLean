module

public import Torus.Graph.Forks

@[expose] public section

/-! A local description of the branches at a vertex determines the whole
connected component once all incident links have been accounted for.
We transport the vacuum criterion by reindexing its integer test vectors. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph.Diagram
variable {N L P Q : Type} (d : Diagram N L) (e : Diagram P Q)

def Connected : Prop :=
  ∀ S : Set N, S.Nonempty → (∀ l i j, d.Joins l i j → i ∈ S → j ∈ S) → ∀ i, i ∈ S

def Isomorphic : Prop :=
  ∃ (f : N ≃ P) (g : L ≃ Q), (∀ i, e.sp (f i) = d.sp i) ∧
    (∀ i, e.rank (f i) = d.rank i) ∧ ∀ l, e.Joins (g l) (f (d.left l)) (f (d.right l))

theorem surjective_of_local [Nonempty N] (f : N → P) (g : L → Q) (hc : e.Connected)
    (he : ∀ l, e.Joins (g l) (f (d.left l)) (f (d.right l)))
    (hl : ∀ i l j, e.Joins l (f i) j → ∃ k, g k = l) :
    Function.Surjective f ∧ Function.Surjective g := by
  have hf : Function.Surjective f := by
    apply hc (Set.range f) (Set.range_nonempty f)
    rintro l _ j h ⟨i,rfl⟩
    obtain ⟨k,rfl⟩ := hl i l j h
    have h₁ : e.left (g k) ∈ Set.range f ∧ e.right (g k) ∈ Set.range f := by
      rcases he k with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    rcases h with ⟨_,rfl⟩ | ⟨rfl,_⟩
    · exact h₁.2
    · exact h₁.1
  refine ⟨hf, fun l => ?_⟩
  obtain ⟨i,hi⟩ := hf (e.left l)
  exact hl i l (e.right l) (Or.inl ⟨hi.symm,rfl⟩)

theorem iso_of_local [Nonempty N] (f : N → P) (g : L → Q) (hc : e.Connected)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : ∀ i, e.sp (f i) = d.sp i) (hr : ∀ i, e.rank (f i) = d.rank i)
    (he : ∀ l, e.Joins (g l) (f (d.left l)) (f (d.right l)))
    (hl : ∀ i l j, e.Joins l (f i) j → ∃ k, g k = l) : d.Isomorphic e := by
  obtain ⟨h₁,h₂⟩ := d.surjective_of_local e f g hc he hl
  exact ⟨Equiv.ofBijective f ⟨hf,h₁⟩,Equiv.ofBijective g ⟨hg,h₂⟩,hs,hr,he⟩

theorem Isomorphic.symm {d : Diagram N L} {e : Diagram P Q} (h : d.Isomorphic e) :
    e.Isomorphic d := by
  obtain ⟨f,g,hs,hr,he⟩ := h
  refine ⟨f.symm,g.symm,fun i => ?_,fun i => ?_,fun l => ?_⟩
  · rw [← hs,f.apply_symm_apply]
  · rw [← hr,f.apply_symm_apply]
  · have hh := he (g.symm l)
    rw [g.apply_symm_apply] at hh
    rcases hh with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [Joins,a,b]

variable [Fintype N] [Fintype L] [Fintype P] [Fintype Q]

theorem bounded_of_iso (h : d.Isomorphic e) (hd : d.BoundedGood) : e.BoundedGood := by
  obtain ⟨f,g,hs,hr,he⟩ := h
  have aux (b : P → ℤ) (hb : e.InBox b) :
      (0 < e.nodes b → e.edges b < e.nodes b) ∧ e.sign b ≤ 2*(e.nodes b - e.edges b) := by
    have hbox : d.InBox (b ∘ f) := fun i => by
      simpa only [Function.comp_apply,hr] using hb (f i)
    have hn : d.nodes (b ∘ f) = e.nodes b := f.sum_comp (fun i => b i ^ 2)
    have hl : d.edges (b ∘ f) = e.edges b := by
      refine Fintype.sum_equiv g _ _ fun l => ?_
      rcases he l with ⟨a,c⟩ | ⟨a,c⟩ <;> simp [a,c,mul_comm]
    have hsg : d.sign (b ∘ f) = e.sign b := by
      refine Fintype.sum_equiv f _ _ fun i => ?_
      simp [hs]
    rw [← hn,← hl,← hsg]
    exact ⟨hd.1 _ hbox,hd.2 _ hbox⟩
  exact ⟨fun b hb => (aux b hb).1,fun b hb => (aux b hb).2⟩

theorem higgsless_iff_iso (h : d.Isomorphic e) : d.model.Higgsless ↔ e.model.Higgsless := by
  rw [d.criterion,e.criterion]
  exact ⟨d.bounded_of_iso e h,e.bounded_of_iso d h.symm⟩

end Torus.Graph.Diagram
