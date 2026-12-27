module

public import Torus.Gauge
public import Torus.Definitions

@[expose] public section

/-! We order the slots in each defining representation in pairs. Keeping
the indices allows us to distinguish even identical charges. -/
namespace Torus.VI
variable {n : ℕ} {W : Type} [AddCommGroup W]

def slots (n : ℕ) : List (I n) :=
  (List.finRange n).flatMap (fun i => [(i,false),(i,true)])

def pairs : List (I n) → List (I n × I n)
  | [] => []
  | p::l => l.map (p,·) ++ pairs l

def triples : List (I n) → List (I n × I n × I n)
  | [] => []
  | p::l => (pairs l).map (p,·) ++ triples l

@[simp] theorem mem_slots (p : I n) : p ∈ slots n := by
  rw [slots, List.mem_flatMap]
  refine ⟨p.1,List.mem_finRange _,?_⟩
  rcases p with ⟨i,_|_⟩ <;> simp

theorem slots_sorted (n : ℕ) : (slots n).Pairwise (fun p q => toLex p < toLex q) := by
  rw [slots, List.pairwise_flatMap]
  constructor
  · simp [Prod.Lex.lt_iff]
  · have h : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa using hij
    apply h.imp
    intro i j hij p hp q hq
    simp at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      exact Prod.Lex.lt_iff.mpr (.inl hij)

theorem slots_nodup (n : ℕ) : (slots n).Nodup :=
  (slots_sorted n).imp fun h h' => (ne_of_lt h) (congrArg toLex h')

theorem slots_map (x : Fin n → W) : (slots n).map (signedAt x) = signed (List.ofFn x) := by
  rw [slots,List.ofFn_eq_map]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, ih,
      signed, List.cons_append, List.nil_append]
    rfl

end Torus.VI
