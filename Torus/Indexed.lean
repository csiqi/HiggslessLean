module

public import Torus.Primitive
public import Torus.PairCount

@[expose] public section

/-! In the tensor model, alternating coordinates are determined by
their values on triples of strictly increasing slots. -/
noncomputable section
namespace Torus.VI

variable {n m : ℕ} {W : Type} [AddCommGroup W]

theorem mem_triples_sorted {l : List (I n)} (h : l.Pairwise (fun p q => toLex p < toLex q))
    (p q r : I n) : (p,q,r) ∈ triples l ↔
      p ∈ l ∧ q ∈ l ∧ r ∈ l ∧ toLex p < toLex q ∧ toLex q < toLex r := by
  induction l with
  | nil => simp [triples]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    simp only [triples, List.mem_append, List.mem_map, Prod.mk.injEq, ih hl, List.mem_cons]
    simp only [mem_pairs_sorted hl]
    grind

theorem triples_nodup {l : List (I n)} (h : l.Pairwise (fun p q => toLex p < toLex q)) :
    (triples l).Nodup := by
  induction l with
  | nil => simp [triples]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    rw [triples, List.nodup_append]
    refine ⟨(pairs_nodup hl).map (by intro _ _ eq; exact congrArg Prod.snd eq),ih hl,?_⟩
    rintro _ hp _ hq rfl
    obtain ⟨⟨p,q⟩,_,rfl⟩ := List.mem_map.mp hp
    exact (lt_irrefl _) (ha a ((mem_triples_sorted hl a p q).mp hq).1)

theorem Alt.zero_of_triples {x : Three} (h : Alt x)
    (hz : ∀ p q r, (p,q,r) ∈ triples (slots 4) → x p q r = 0) : x = 0 := by
  have sorted (p q r : P) (hpq : toLex p ≤ toLex q) (hqr : toLex q ≤ toLex r) :
      x p q r = 0 := by
    rcases hpq.eq_or_lt with e|e
    · obtain rfl := toLex.injective e
      exact neg_eq_self.mp (h.1 _ _ _).symm
    rcases hqr.eq_or_lt with f|f
    · obtain rfl := toLex.injective f
      exact neg_eq_self.mp (h.2 _ _ _).symm
    exact hz _ _ _ ((mem_triples_sorted (slots_sorted 4) p q r).mpr
      ⟨mem_slots _,mem_slots _,mem_slots _,e,f⟩)
  have step (p q r : P) (hpq : toLex p ≤ toLex q) : x p q r = 0 := by
    rcases le_total (toLex q) (toLex r) with hqr|hrq
    · exact sorted _ _ _ hpq hqr
    rw [h.2 p q r]
    rcases le_total (toLex p) (toLex r) with hpr|hrp
    · rw [sorted _ _ _ hpr hrq, neg_zero]
    · rw [h.1 p r q, sorted _ _ _ hrp hpq, neg_zero, neg_zero]
  funext p q r
  change x p q r = 0
  rcases le_total (toLex p) (toLex q) with hpq|hqp
  · exact step _ _ _ hpq
  · rw [h.1, step _ _ _ hqp, neg_zero]

theorem triples_map (l : List (I n)) (f : I n → W) :
    (triples l).map (fun p => f p.1 + f p.2.1 + f p.2.2) = wedge3 (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [triples, List.map_append, ih, List.map_cons, wedge3, ← pairs_map]
    simp only [List.map_map, Function.comp_def, add_assoc]

theorem tensor_map (l : List (I n)) (k : List (I m)) (f : I n → W) (g : I m → W) :
    (k ×ˢ l).map (fun p => f p.2 + g p.1) = tensor (l.map f) (k.map g) := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    simp only [List.product_cons, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      tensor, List.flatMap_cons] at ih ⊢
    rw [ih]

variable [LinearOrder W]

theorem full_freq {α : Type} [Fintype α] (l : List α) (hn : l.Nodup)
    (hp : ∀ a, a ∈ l) (f : α → W) :
    freq (l.map f) 0 = (Fintype.card {a // f a = 0} : ℤ) := by
  have e : {a // True ∧ f a = 0} ≃ {a // f a = 0} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  rw [← Fintype.card_congr e]
  exact (card_freq l hn (fun _ => True) (by simp [hp]) f).symm

theorem signed_card (x : Fin n → W) :
    freq (signed (List.ofFn x)) 0 = (Fintype.card {i : I n // signedAt x i = 0} : ℤ) := by
  rw [← slots_map]
  exact full_freq _ (slots_nodup n) mem_slots _

theorem tensor_card (x : Fin n → W) (y : Fin m → W) :
    freq (tensor (signed (List.ofFn x)) (signed (List.ofFn y))) 0 =
      (Fintype.card {i : I n × I m // signedAt x i.1 + signedAt y i.2 = 0} : ℤ) := by
  let e : {i : I m × I n // signedAt x i.2 + signedAt y i.1 = 0} ≃
      {i : I n × I m // signedAt x i.1 + signedAt y i.2 = 0} :=
    Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e, ← slots_map, ← slots_map, ← tensor_map]
  exact full_freq _ ((slots_nodup m).product (slots_nodup n))
    (by rintro ⟨a,b⟩; simp) (fun p => signedAt x p.2 + signedAt y p.1)

theorem wedge3_card (x : Fin n → W) :
    freq (wedge3 (signed (List.ofFn x))) 0 =
      (Fintype.card {t : I n × I n × I n // t ∈ triples (slots n) ∧
        signedAt x t.1 + signedAt x t.2.1 + signedAt x t.2.2 = 0} : ℤ) := by
  rw [← slots_map, ← triples_map]
  exact (card_freq _ (triples_nodup (slots_sorted n)) (fun t => t ∈ triples (slots n))
    (fun _ => Iff.rfl) (fun t => signedAt x t.1 + signedAt x t.2.1 + signedAt x t.2.2)).symm

end Torus.VI
