module

public import Torus.Slots
public import Torus.Characters

@[expose] public section

/-! Count the independent entries of a symmetric or alternating matrix
using the list of pairwise sums, retaining zero charges. -/
noncomputable section
namespace Torus.VI

variable {n : ℕ} {W : Type} [AddCommGroup W]

theorem mem_pairs_sorted {l : List (I n)} (h : l.Pairwise (fun p q => toLex p < toLex q))
    (p q : I n) : (p,q) ∈ pairs l ↔ p ∈ l ∧ q ∈ l ∧ toLex p < toLex q := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq, ih hl, List.mem_cons]
    grind

theorem pairs_nodup {l : List (I n)} (h : l.Pairwise (fun p q => toLex p < toLex q)) :
    (pairs l).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    rw [pairs, List.nodup_append]
    have hn : l.Nodup := hl.imp fun he h' => (ne_of_lt he) (congrArg toLex h')
    refine ⟨hn.map (by intro _ _ eq; exact congrArg Prod.snd eq),ih hl,?_⟩
    rintro _ hp _ hq rfl
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
    exact (lt_irrefl _) (ha a ((mem_pairs_sorted hl a p).mp hq).1)

def orderedPairs (sp : Bool) (n : ℕ) :=
  (if sp then (slots n).map (fun p => (p,p)) else []) ++ pairs (slots n)

theorem mem_ordered (sp : Bool) (p q : I n) :
    (p,q) ∈ orderedPairs sp n ↔ orderPair sp p q := by
  cases sp
  · simp [orderedPairs, mem_pairs_sorted (slots_sorted _), orderPair]
  · simp only [orderedPairs, List.mem_append, List.mem_map, Prod.mk.injEq, mem_slots,
      mem_pairs_sorted (slots_sorted _), orderPair, ite_true]
    rw [le_iff_eq_or_lt, toLex.injective.eq_iff]
    grind

theorem ordered_nodup (sp : Bool) (n : ℕ) : (orderedPairs sp n).Nodup := by
  rw [orderedPairs, List.nodup_append]
  refine ⟨?_, pairs_nodup (slots_sorted n), ?_⟩
  · split
    · exact (slots_nodup n).map (by intro _ _ e; exact congrArg Prod.fst e)
    · exact List.nodup_nil
  · rintro _ hp _ hq rfl
    split at hp
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
      exact (lt_irrefl _) ((mem_pairs_sorted (slots_sorted n) p p).mp hq).2.2
    · contradiction

theorem pairs_map (l : List (I n)) (f : I n → W) :
    (pairs l).map (fun p => f p.1 + f p.2) = wedge2 (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pairs, List.map_append, List.map_map, Function.comp_def, List.map_cons, wedge2, ih]

theorem ordered_map (sp : Bool) (x : Fin n → W) :
    (orderedPairs sp n).map (fun p => signedAt x p.1 + signedAt x p.2) =
      (if sp then sym2 else wedge2) (signed (List.ofFn x)) := by
  rw [orderedPairs, List.map_append, pairs_map, ← slots_map]
  cases sp <;> simp [sym2, Function.comp_def]

variable [LinearOrder W]

theorem card_freq {α : Type} [Fintype α] (l : List α) (hn : l.Nodup)
    (p : α → Prop) [DecidablePred p] (hp : ∀ a, a ∈ l ↔ p a) (f : α → W) :
    (Fintype.card {a // p a ∧ f a = 0} : ℤ) = freq (l.map f) 0 := by
  classical
  let g := fun a => decide (f a = 0)
  have e : (l.filter g).toFinset = Finset.univ.filter (fun a => p a ∧ f a = 0) := by
    ext a
    simp [hp, g]
  rw [Fintype.card_subtype, ← e, List.toFinset_card_of_nodup (hn.filter g)]
  clear hn hp e
  induction l with
  | nil => simp [freq]
  | cons a l ih =>
    by_cases h : f a = 0
    · simp [g, h, freq, δ, add_comm] at ih ⊢
      exact ih
    · simp [g,h,freq,δ] at ih ⊢
      exact ih

theorem pair_card (sp : Bool) (x : Fin n → W) :
    (Fintype.card {p : PairIndex sp n // signedAt x p.val.1 + signedAt x p.val.2 = 0} : ℤ) =
      freq ((if sp then sym2 else wedge2) (signed (List.ofFn x))) 0 := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : I n × I n => orderPair sp p.1 p.2)
    (fun p => signedAt x p.1 + signedAt x p.2 = 0)), ← ordered_map]
  exact card_freq _ (ordered_nodup sp n) _ (fun p => mem_ordered sp p.1 p.2)
    (fun p => signedAt x p.1 + signedAt x p.2)

end Torus.VI
