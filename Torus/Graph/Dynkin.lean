module

public import Torus.Graph.Descent
public import Torus.Graph.Families
public import Torus.Graph.Criterion

@[expose] public section

/-! The argument for the displayed even D and E₈ theories already
covers all finite ADE diagrams. We embed the paths and forks in a
sufficiently long even D, and the exceptional vertices in E₈. The
embedding involves no comparison of the ranks. -/
open scoped Matrix.Norms.Frobenius
namespace Torus.Graph

set_option maxHeartbeats 1100000
variable {N L : Type} (d : Diagram N L) [Fintype N] [Fintype L]

namespace Diagram

/-- A subdiagram of one of the two ambient families. For connected
diagrams these witnesses include the ordinary finite ADE types. -/
def FiniteADE := (∃ k, d.Embeds (evenD k)) ∨ d.Embeds e8

theorem finiteADE_good (h : d.FiniteADE) : d.Good := by
  rcases h with ⟨k,hk⟩|he
  · exact d.good_of_embeds _ hk (evenD_good k)
  · exact d.good_of_embeds _ he e8_good

theorem finiteADE_higgsless (h : d.FiniteADE) : d.model.Higgsless :=
  d.higgsless (d.finiteADE_good h)

theorem relabel_higgsless (h : d.FiniteADE) (r : N → ℕ) (flip : Bool) :
    (d.relabel r flip).model.Higgsless :=
  (d.relabel r flip).higgsless (d.relabel_good (d.finiteADE_good h) r flip)

end Diagram

/-- The exceptional diagram with arms of lengths 2, 2 and 1. -/
def e6 : Diagram (Fin 6) (Fin 5) where
  sp := ![true,false,true,false,true,false]
  rank := fun _ => 1
  left := ![0,2,0,4,0]
  right := ![1,1,3,3,5]
  hl := by decide
  hr := by decide

theorem e6_ade : e6.FiniteADE := by
  right
  refine ⟨![0,1,2,5,6,7],![0,1,4,5,6],?_,?_,Or.inl ?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide

theorem e7_ade : e7.FiniteADE := by
  right
  refine ⟨![0,1,2,3,5,6,7],![0,1,2,4,5,6],?_,?_,Or.inl ?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide

theorem e8_ade : e8.FiniteADE :=
  Or.inr ⟨id,id,Function.injective_id,Function.injective_id,Or.inl (fun _ => rfl),
    fun _ => Or.inl ⟨rfl,rfl⟩⟩

namespace Spine

/-- The offset determines the color at the first vertex. -/
def chain (n a : ℕ) : Diagram (Fin (n+1)) (Fin n) where
  sp i := decide ((a+i.val)%2 = 1)
  rank _ := 1
  left i := if (a+i.val)%2 = 1 then i.castSucc else i.succ
  right i := if (a+i.val)%2 = 1 then i.succ else i.castSucc
  hl := by
    intro i
    split <;> simp only [Fin.val_castSucc,Fin.val_succ,decide_eq_true_eq] <;> omega
  hr := by
    intro i
    split <;> simp only [Fin.val_castSucc,Fin.val_succ,decide_eq_false_iff_not] <;> omega

variable {n a k : ℕ}

def vertex (_h : a+n ≤ 2*k+1) (i : Fin (n+1)) : DNode k :=
  .inl (⟨(a+i.val)/2,by omega⟩,decide ((a+i.val)%2 = 1))

def link (_h : a+n ≤ 2*k+1) (i : Fin n) : DLink k :=
  if hp : (a+i.val)%2 = 1 then .inl (.inr ⟨(a+i.val)/2,by omega⟩)
  else .inl (.inl ⟨(a+i.val)/2,by omega⟩)

variable (h : a+n ≤ 2*k+1)

theorem vertex_injective : Function.Injective (vertex h) := by
  intro i j he
  simp only [vertex,Sum.inl.injEq,Prod.mk.injEq,Fin.mk.injEq,decide_eq_decide] at he
  apply Fin.ext
  omega

theorem link_injective : Function.Injective (link h) := by
  intro i j he
  unfold link at he
  split at he <;> split at he <;> simp at he <;> apply Fin.ext <;> omega

theorem ends (i : Fin n) :
    (evenD k).left (link h i) = vertex h ((chain n a).left i) ∧
    (evenD k).right (link h i) = vertex h ((chain n a).right i) := by
  by_cases hp : (a+i.val)%2 = 1
  · have hm : (a+(i.val+1))%2 ≠ 1 := by omega
    simp [chain,evenD,link,vertex,hp,hm,Fin.ext_iff]
    omega
  · have hm : (a+(i.val+1))%2 = 1 := by omega
    simp [chain,evenD,link,vertex,hp,hm,Fin.ext_iff]
    omega

theorem embeds (h : a+n ≤ 2*k+1) : (chain n a).Embeds (evenD k) :=
  ⟨vertex h,link h,vertex_injective h,link_injective h,Or.inl (fun _ => rfl),
    fun i => Or.inl (ends h i)⟩

end Spine

/-- The path A_(k+1), with a placeholder rank of one. -/
def typeA (k : ℕ) := Spine.chain k 0

theorem typeA_ade (k : ℕ) : (typeA k).FiniteADE :=
  Or.inl ⟨k,Spine.embeds (by omega)⟩

/-- The fork D_(k+4), with a spine of k+2 vertices and two prongs. -/
def typeD (k : ℕ) : Diagram (Fin (k+2) ⊕ Bool) (Fin (k+1) ⊕ Bool) where
  sp := Sum.elim (Spine.chain (k+1) k).sp (fun _ => false)
  rank _ := 1
  left := Sum.elim (fun i => .inl ((Spine.chain (k+1) k).left i))
    (fun _ => .inl (Fin.last (k+1)))
  right := Sum.elim (fun i => .inl ((Spine.chain (k+1) k).right i)) Sum.inr
  hl := by
    rintro (i|b)
    · exact (Spine.chain _ _).hl i
    · simp [Spine.chain]
      omega
  hr := by
    rintro (i|b)
    · exact (Spine.chain _ _).hr i
    · rfl

theorem typeD_ade (k : ℕ) : (typeD k).FiniteADE := by
  have h : k+(k+1) ≤ 2*k+1 := by omega
  let f : Fin (k+2) ⊕ Bool → DNode k := Sum.elim (Spine.vertex h) Sum.inr
  let g : Fin (k+1) ⊕ Bool → DLink k := Sum.elim (Spine.link h) Sum.inr
  refine Or.inl ⟨k,f,g,?_,?_,Or.inl ?_,?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Spine.vertex_injective h he)
    · simp [f,Spine.vertex] at he
    · simp [f,Spine.vertex] at he
    · exact congrArg Sum.inr (Sum.inr.inj he)
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Spine.link_injective h he)
    · simp [g,Spine.link] at he
      split at he <;> contradiction
    · simp [g,Spine.link] at he
      split at he <;> contradiction
    · exact congrArg Sum.inr (Sum.inr.inj he)
  · rintro (i|i) <;> rfl
  · rintro (i|i)
    · exact Or.inl (Spine.ends h i)
    · left
      simp [evenD,f,g,typeD,Spine.vertex,Fin.ext_iff]
      omega

theorem path_higgsless (k : ℕ) (r : Fin (k+1) → ℕ) (flip : Bool) :
    ((typeA k).relabel r flip).model.Higgsless :=
  (typeA k).relabel_higgsless (typeA_ade k) r flip

theorem fork_higgsless (k : ℕ) (r : Fin (k+2) ⊕ Bool → ℕ) (flip : Bool) :
    ((typeD k).relabel r flip).model.Higgsless :=
  (typeD k).relabel_higgsless (typeD_ade k) r flip

theorem e6_higgsless (r : Fin 6 → ℕ) (flip : Bool) :
    (e6.relabel r flip).model.Higgsless :=
  e6.relabel_higgsless e6_ade r flip

theorem e7_arbitrary (r : Fin 7 → ℕ) (flip : Bool) :
    (e7.relabel r flip).model.Higgsless :=
  e7.relabel_higgsless e7_ade r flip

theorem e8_arbitrary (r : Fin 8 → ℕ) (flip : Bool) :
    (e8.relabel r flip).model.Higgsless :=
  e8.relabel_higgsless e8_ade r flip

end Torus.Graph
