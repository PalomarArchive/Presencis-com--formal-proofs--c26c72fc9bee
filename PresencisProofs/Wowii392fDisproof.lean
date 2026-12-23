module

public import Mathlib

@[expose] public section

/-!
# Disproof of Written on the Wall II — Conjecture 392f

Constructs an explicit connected simple graph `G33` on `33` vertices and `44` edges (minimum
degree `1`) built from three disjoint copies of `K_{3,3}` with one edge subdivided three times
(`u - y - x - z - v`), joined at their central vertices `x⁽⁰⁾, x⁽¹⁾, x⁽²⁾` to a common vertex
`t`, which attaches to the middle vertex `h` of a five-vertex path `ℓ₁ - p₁ - h - p₂ - ℓ₂`.

We prove:
- `G33.Connected` and `2 < Fintype.card (Fin 33)`;
- `X = {27, 31}` has cardinality `2`;
- `N(A₂)` is an independent set, so `(G33.induce (↑(N A₂) : Set (Fin 33))).matchingNumber = 0`;
- `G33.matchingNumber ≤ 15` (deleting `t` leaves three 9-vertex blocks and one 5-vertex path);
- `18 ≤ G33.kDominationNumber 2` (every 2-dominating set meets each 9-vertex block in at least
  `5` vertices and the 5-vertex path in at least `3` vertices).

Hence `18 > 15 + 0 + 2 = 17`, disproving `WrittenOnTheWallII.GraphConjecture392f.conjecture392f`.
Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture392f

open SimpleGraph Finset

section Disproof

/-- Adjacency relation inside one 9-vertex block `B`:
`0 = u, 1 = v, 2 = a₁, 3 = a₂, 4 = b₁, 5 = b₂, 6 = x, 7 = y, 8 = z`. -/
private def blockAdjNat (a b : ℕ) : Bool :=
  (a == 0 && (b == 4 || b == 5 || b == 7)) ||
  (a == 1 && (b == 2 || b == 3 || b == 8)) ||
  (a == 2 && (b == 1 || b == 4 || b == 5)) ||
  (a == 3 && (b == 1 || b == 4 || b == 5)) ||
  (a == 4 && (b == 0 || b == 2 || b == 3)) ||
  (a == 5 && (b == 0 || b == 2 || b == 3)) ||
  (a == 6 && (b == 7 || b == 8)) ||
  (a == 7 && (b == 0 || b == 6)) ||
  (a == 8 && (b == 1 || b == 6))

/-- Adjacency relation of the 33-vertex counterexample `G33`:
- Block `k ∈ {0, 1, 2}`: vertices `9*k .. 9*k + 8` (`x⁽ᵏ⁾ = 9*k + 6`)
- Tail: `27 = ℓ₁, 28 = p₁, 29 = h, 30 = p₂, 31 = ℓ₂`
- Hub: `32 = t`, adjacent to `29, 6, 15, 24`. -/
private def adj33Bool (i j : Fin 33) : Bool :=
  let a := i.val
  let b := j.val
  if a < 27 && b < 27 then
    (a / 9 == b / 9) && blockAdjNat (a % 9) (b % 9)
  else
    (a == 27 && b == 28) || (a == 28 && b == 27) ||
    (a == 28 && b == 29) || (a == 29 && b == 28) ||
    (a == 29 && b == 30) || (a == 30 && b == 29) ||
    (a == 30 && b == 31) || (a == 31 && b == 30) ||
    (a == 29 && b == 32) || (a == 32 && b == 29) ||
    (a == 32 && (b == 6 || b == 15 || b == 24)) ||
    (b == 32 && (a == 6 || a == 15 || a == 24))

private lemma adj33Bool_symm : ∀ i j : Fin 33, adj33Bool i j = true → adj33Bool j i = true := by
  decide

private lemma adj33Bool_loopless : ∀ i : Fin 33, adj33Bool i i ≠ true := by
  decide

private def G33 : SimpleGraph (Fin 33) where
  Adj i j := adj33Bool i j = true
  symm := ⟨adj33Bool_symm⟩
  loopless := ⟨adj33Bool_loopless⟩

private instance instDecidableRelG33 : DecidableRel G33.Adj :=
  fun i j => inferInstanceAs (Decidable (adj33Bool i j = true))

private def parent33 (v : Fin 33) : Fin 33 :=
  match v.val with
  | 0 => 7 | 1 => 8 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 32 | 7 => 6 | 8 => 6
  | 9 => 16 | 10 => 17 | 11 => 10 | 12 => 10 | 13 => 9 | 14 => 9 | 15 => 32 | 16 => 15 | 17 => 15
  | 18 => 25 | 19 => 26 | 20 => 19 | 21 => 19 | 22 => 18 | 23 => 18 | 24 => 32 | 25 => 24 | 26 => 24
  | 27 => 28 | 28 => 29 | 29 => 32 | 30 => 29 | 31 => 30 | _ => 32

private lemma G33_adj_parent (v : Fin 33) (hv : v ≠ 32) : G33.Adj v (parent33 v) := by
  revert v hv
  decide

private lemma G33_reach_parent (v : Fin 33) : G33.Reachable v (parent33 v) := by
  by_cases hv : v = 32
  · subst hv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (G33_adj_parent v hv)

private lemma parent33_iter4 (v : Fin 33) :
    parent33 (parent33 (parent33 (parent33 v))) = 32 := by
  revert v
  decide

private lemma G33_reach_t (v : Fin 33) : G33.Reachable v 32 := by
  have h := ((G33_reach_parent v).trans (G33_reach_parent _)).trans
    ((G33_reach_parent _).trans (G33_reach_parent _))
  rwa [parent33_iter4 v] at h

private lemma G33_connected : G33.Connected :=
  ⟨fun u v => (G33_reach_t u).trans (G33_reach_t v).symm⟩

private def deg33Table (v : Fin 33) : ℕ :=
  match v.val with
  | 27 | 31 => 1
  | 28 | 30 | 7 | 8 | 16 | 17 | 25 | 26 => 2
  | 32 => 4
  | _ => 3

private lemma G33_degree_eq (v : Fin 33) : G33.degree v = deg33Table v := by
  revert v
  decide

private lemma G33_minDegree_eq_one : G33.minDegree = 1 := by
  have hle : G33.minDegree ≤ 1 := by
    have h1 := G33.minDegree_le_degree (27 : Fin 33)
    rw [G33_degree_eq] at h1
    exact h1
  have hge : 1 ≤ G33.minDegree := by
    obtain ⟨v, hv⟩ := G33.exists_minimal_degree_vertex
    rw [hv, G33_degree_eq]
    have hall : ∀ u : Fin 33, 1 ≤ deg33Table u := by decide
    exact hall v
  omega

private lemma G33_Ad_eq :
    (Finset.univ.filter fun v : Fin 33 => G33.degree v = G33.minDegree) =
      ({27, 31} : Finset (Fin 33)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G33_degree_eq, G33_minDegree_eq_one]
  revert v; decide

private lemma G33_NAd_eq :
    (Finset.univ.filter fun v : Fin 33 =>
      ∃ u ∈ Finset.univ.filter (fun v : Fin 33 => G33.degree v = G33.minDegree), G33.Adj u v) =
      ({28, 30} : Finset (Fin 33)) := by
  rw [G33_Ad_eq]
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  revert v; decide

private lemma G33_X_card :
    (Finset.univ.filter fun v : Fin 33 =>
      (G33.neighborFinset v ∩
        (Finset.univ.filter fun v : Fin 33 =>
          ∃ u ∈ Finset.univ.filter (fun v : Fin 33 => G33.degree v = G33.minDegree),
            G33.Adj u v)).card = 1).card = 2 := by
  have hX : (Finset.univ.filter fun v : Fin 33 =>
      (G33.neighborFinset v ∩ ({28, 30} : Finset (Fin 33))).card = 1) =
      ({27, 31} : Finset (Fin 33)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    revert v; decide
  have hEq : (Finset.univ.filter fun v : Fin 33 =>
      (G33.neighborFinset v ∩
        (Finset.univ.filter fun v : Fin 33 =>
          ∃ u ∈ Finset.univ.filter (fun v : Fin 33 => G33.degree v = G33.minDegree),
            G33.Adj u v)).card = 1) =
      (Finset.univ.filter fun v : Fin 33 =>
        (G33.neighborFinset v ∩ ({28, 30} : Finset (Fin 33))).card = 1) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, G33_NAd_eq]
  rw [hEq, hX]; decide

private lemma G33_A2_eq :
    (Finset.univ.filter fun v : Fin 33 => G33.degree v = 2) =
      ({7, 8, 16, 17, 25, 26, 28, 30} : Finset (Fin 33)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G33_degree_eq]
  revert v; decide

private lemma G33_NA2_eq :
    (Finset.univ.filter fun v : Fin 33 =>
      ∃ u ∈ Finset.univ.filter (fun v : Fin 33 => G33.degree v = 2), G33.Adj u v) =
      ({0, 1, 6, 9, 10, 15, 18, 19, 24, 27, 29, 31} : Finset (Fin 33)) := by
  rw [G33_A2_eq]
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  revert v; decide

private lemma G33_NA2_indep :
    let A2 := Finset.univ.filter fun v : Fin 33 => G33.degree v = 2
    let NA2 := Finset.univ.filter fun v : Fin 33 => ∃ u ∈ A2, G33.Adj u v
    ∀ a ∈ NA2, ∀ b ∈ NA2, ¬ G33.Adj a b := by
  dsimp only
  rw [G33_NA2_eq]
  decide

open scoped Classical in
private lemma G33_induce_NA2_matchingNumber_eq_zero :
    let A2 := Finset.univ.filter fun v : Fin 33 => G33.degree v = 2
    let NA2 := Finset.univ.filter fun v : Fin 33 => ∃ u ∈ A2, G33.Adj u v
    (G33.induce (↑NA2 : Set (Fin 33))).matchingNumber = 0 := by
  intro A2 NA2
  set H := G33.induce (↑NA2 : Set (Fin 33))
  unfold SimpleGraph.matchingNumber
  have hbot : (⊥ : Subgraph H).IsMatching := fun v hv => absurd hv (by simp)
  have hzero : ∀ M : Subgraph H, M.IsMatching → (M.edgeSet.toFinset.card : ℝ) = 0 := by
    intro M _
    have hempty : M.edgeSet.toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Set.mem_toFinset] at he
      have hhe : e ∈ H.edgeSet := M.edgeSet_subset he
      induction e using Sym2.ind with
      | _ a b =>
        exact G33_NA2_indep a.1 a.2 b.1 b.2 hhe
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  have hne : (Set.image (fun M : Subgraph H => (M.edgeSet.toFinset.card : ℝ))
      { M : Subgraph H | M.IsMatching }).Nonempty :=
    ⟨0, ⊥, hbot, hzero ⊥ hbot⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro r ⟨M, hM, rfl⟩
    exact le_of_eq (hzero M hM)
  · apply le_csSup
    · refine ⟨0, ?_⟩
      rintro r ⟨M, hM, rfl⟩
      exact le_of_eq (hzero M hM)
    · exact ⟨⊥, hbot, hzero ⊥ hbot⟩

open scoped Classical in
/-- Helper: any vertex-disjoint set of non-diagonal `Sym2` edges whose endpoints all lie in a
set `S` satisfies `2 * E.card ≤ S.card`. -/
private lemma two_mul_card_le_of_matching_subset {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {M : Subgraph G} (hM : M.IsMatching)
    (E : Finset (Sym2 α)) (hE_sub : E ⊆ M.edgeSet.toFinset)
    (S : Finset α) (hS : ∀ e ∈ E, ∀ v ∈ e, v ∈ S) :
    2 * E.card ≤ S.card := by
  have hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e.toFinset f.toFinset := by
    intro e he f hf hef
    have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp (hE_sub he)
    have hfM : f ∈ M.edgeSet := Set.mem_toFinset.mp (hE_sub hf)
    rw [Finset.disjoint_left]
    intro x hxe hxf
    rw [Sym2.mem_toFinset] at hxe hxf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    rw [Subgraph.mem_edgeSet] at heM hfM
    exact hef (by rw [hM.eq_of_adj_left heM hfM])
  have hcard2 : ∀ e ∈ E, e.toFinset.card = 2 := by
    intro e he
    have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp (hE_sub he)
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset heM))
  have hbi_sub : E.biUnion Sym2.toFinset ⊆ S := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact hS e he v (Sym2.mem_toFinset.mp hve)
  calc 2 * E.card
      = ∑ e ∈ E, e.toFinset.card := by
        rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]; omega
    _ = (E.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hbi_sub

private def blockSet (k : Fin 3) : Finset (Fin 33) :=
  Finset.univ.filter fun v => 9 * k.val ≤ v.val ∧ v.val < 9 * k.val + 9

private def tailSet : Finset (Fin 33) :=
  Finset.univ.filter fun v => 27 ≤ v.val ∧ v.val < 32

private lemma blockSet_card (k : Fin 3) : (blockSet k).card = 9 := by
  fin_cases k <;> decide

private lemma tailSet_card : tailSet.card = 5 := by decide

private lemma adj33_partition (u v : Fin 33) (h : G33.Adj u v) :
    u = ⟨32, by omega⟩ ∨ v = ⟨32, by omega⟩ ∨
    (u ∈ blockSet 0 ∧ v ∈ blockSet 0) ∨
    (u ∈ blockSet 1 ∧ v ∈ blockSet 1) ∨
    (u ∈ blockSet 2 ∧ v ∈ blockSet 2) ∨
    (u ∈ tailSet ∧ v ∈ tailSet) := by
  revert u v h
  decide

open scoped Classical in
private lemma G33_matchingNumber_le_15 : G33.matchingNumber ≤ 15 := by
  unfold SimpleGraph.matchingNumber
  have hbot : (⊥ : Subgraph G33).IsMatching := fun v hv => absurd hv (by simp)
  have hne : (Set.image (fun M : Subgraph G33 => (M.edgeSet.toFinset.card : ℝ))
      { M : Subgraph G33 | M.IsMatching }).Nonempty :=
    ⟨_, ⊥, hbot, rfl⟩
  apply csSup_le hne
  rintro r ⟨M, hM, rfl⟩
  dsimp only
  suffices hcard : M.edgeSet.toFinset.card ≤ 15 by exact_mod_cast hcard
  set E := M.edgeSet.toFinset
  let t : Fin 33 := ⟨32, by omega⟩
  let Et := E.filter fun e => t ∈ e
  let E0 := E.filter fun e => ∀ w ∈ e, w ∈ blockSet 0
  let E1 := E.filter fun e => ∀ w ∈ e, w ∈ blockSet 1
  let E2 := E.filter fun e => ∀ w ∈ e, w ∈ blockSet 2
  let Etail := E.filter fun e => ∀ w ∈ e, w ∈ tailSet
  have hcover : E ⊆ Et ∪ E0 ∪ E1 ∪ E2 ∪ Etail := by
    intro e he
    have heG : e ∈ G33.edgeSet := M.edgeSet_subset (Set.mem_toFinset.mp he)
    induction e using Sym2.ind with
    | _ u v =>
      rcases adj33_partition u v heG with rfl | rfl | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [Finset.mem_union, Et, Finset.mem_filter]
        left; left; left; left; exact ⟨he, Sym2.mem_mk_left _ _⟩
      · simp only [Finset.mem_union, Et, Finset.mem_filter]
        left; left; left; left; exact ⟨he, Sym2.mem_mk_right _ _⟩
      · simp only [Finset.mem_union, E0, Finset.mem_filter]
        left; left; left; right
        exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      · simp only [Finset.mem_union, E1, Finset.mem_filter]
        left; left; right
        exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      · simp only [Finset.mem_union, E2, Finset.mem_filter]
        left; right
        exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      · simp only [Finset.mem_union, Etail, Finset.mem_filter]
        right
        exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
  have hEt : Et.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e1 he1 e2 he2
    have h1M : e1 ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp he1).1
    have h2M : e2 ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp he2).1
    have ht1 : t ∈ e1 := (Finset.mem_filter.mp he1).2
    have ht2 : t ∈ e2 := (Finset.mem_filter.mp he2).2
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp ht1
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp ht2
    rw [Subgraph.mem_edgeSet] at h1M h2M
    rw [hM.eq_of_adj_left h1M h2M]
  have hE0 : E0.card ≤ 4 := by
    have h := two_mul_card_le_of_matching_subset hM E0 (Finset.filter_subset _ _) (blockSet 0)
      (fun e he => (Finset.mem_filter.mp he).2)
    rw [blockSet_card 0] at h; omega
  have hE1 : E1.card ≤ 4 := by
    have h := two_mul_card_le_of_matching_subset hM E1 (Finset.filter_subset _ _) (blockSet 1)
      (fun e he => (Finset.mem_filter.mp he).2)
    rw [blockSet_card 1] at h; omega
  have hE2 : E2.card ≤ 4 := by
    have h := two_mul_card_le_of_matching_subset hM E2 (Finset.filter_subset _ _) (blockSet 2)
      (fun e he => (Finset.mem_filter.mp he).2)
    rw [blockSet_card 2] at h; omega
  have hEtail : Etail.card ≤ 2 := by
    have h := two_mul_card_le_of_matching_subset hM Etail (Finset.filter_subset _ _) tailSet
      (fun e he => (Finset.mem_filter.mp he).2)
    rw [tailSet_card] at h; omega
  calc E.card
      ≤ (Et ∪ E0 ∪ E1 ∪ E2 ∪ Etail).card := Finset.card_le_card hcover
    _ ≤ (Et ∪ E0 ∪ E1 ∪ E2).card + Etail.card := Finset.card_union_le _ _
    _ ≤ (Et ∪ E0 ∪ E1).card + E2.card + Etail.card := by have := Finset.card_union_le (Et ∪ E0 ∪ E1) E2; omega
    _ ≤ (Et ∪ E0).card + E1.card + E2.card + Etail.card := by have := Finset.card_union_le (Et ∪ E0) E1; omega
    _ ≤ Et.card + E0.card + E1.card + E2.card + Etail.card := by have := Finset.card_union_le Et E0; omega
    _ ≤ 15 := by omega

/-- Helper: if `v ∉ D` and every neighbor of `v` in `G33` lies in `S`, then `2 ≤ (D ∩ S).card`. -/
private lemma two_le_inter_of_notMem {D S : Finset (Fin 33)} {v : Fin 33}
    (hD : G33.IsKDominating 2 D) (hv : v ∉ D) (hN : ∀ w : Fin 33, G33.Adj v w → w ∈ S) :
    2 ≤ (D ∩ S).card := by
  have h2 : 2 ≤ (D.filter (G33.Adj v)).card := hD v hv
  have hsub : D.filter (G33.Adj v) ⊆ D ∩ S := by
    intro w hw
    obtain ⟨hwD, hvw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_inter.mpr ⟨hwD, hN w hvw⟩
  exact h2.trans (Finset.card_le_card hsub)

/-- Every 2-dominating set `D` of `G33` meets `tailSet = {27, 28, 29, 30, 31}` in at least 3 vertices. -/
private lemma tail_dom_ge_three (D : Finset (Fin 33)) (hD : G33.IsKDominating 2 D) :
    3 ≤ (D ∩ tailSet).card := by
  have h27 : (27 : Fin 33) ∈ D := by
    by_contra hnot
    have h2 := two_le_inter_of_notMem hD hnot (S := ({28} : Finset (Fin 33))) (by decide)
    have hle : (D ∩ ({28} : Finset (Fin 33))).card ≤ ({28} : Finset (Fin 33)).card :=
      Finset.card_le_card Finset.inter_subset_right
    simp only [Finset.card_singleton] at hle; omega
  have h31 : (31 : Fin 33) ∈ D := by
    by_contra hnot
    have h2 := two_le_inter_of_notMem hD hnot (S := ({30} : Finset (Fin 33))) (by decide)
    have hle : (D ∩ ({30} : Finset (Fin 33))).card ≤ ({30} : Finset (Fin 33)).card :=
      Finset.card_le_card Finset.inter_subset_right
    simp only [Finset.card_singleton] at hle; omega
  have h28_29 : (28 : Fin 33) ∈ D ∨ (29 : Fin 33) ∈ D := by
    by_cases h28 : (28 : Fin 33) ∈ D
    · exact Or.inl h28
    · right
      have h2 := two_le_inter_of_notMem hD h28 (S := ({27, 29} : Finset (Fin 33))) (by decide)
      by_contra h29
      have hsub : D ∩ ({27, 29} : Finset (Fin 33)) ⊆ ({27} : Finset (Fin 33)) := by
        intro w hw
        obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
        rcases Finset.mem_insert.mp hwS with rfl | hwS'
        · exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton.mp hwS'] at hwD; exact absurd hwD h29
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle; omega
  rcases h28_29 with h28 | h29
  · have hsub : ({27, 28, 31} : Finset (Fin 33)) ⊆ D ∩ tailSet := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by decide⟩
    have hc : ({27, 28, 31} : Finset (Fin 33)).card = 3 := by decide
    exact hc ▸ Finset.card_le_card hsub
  · have hsub : ({27, 29, 31} : Finset (Fin 33)) ⊆ D ∩ tailSet := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by decide⟩
    have hc : ({27, 29, 31} : Finset (Fin 33)).card = 3 := by decide
    exact hc ▸ Finset.card_le_card hsub

/-- Abstract 9-vertex block domination bound: if `D` 2-dominates every block vertex except
possibly `x`, then `D` contains at least 5 of the 9 vertices. -/
private lemma block9_ge_five {α : Type*} [DecidableEq α]
    (u v a1 a2 b1 b2 x y z : α)
    (hnd : [u, v, a1, a2, b1, b2, x, y, z].Nodup)
    (D : Finset α)
    (ha1 : a1 ∉ D → 2 ≤ (D ∩ {v, b1, b2}).card)
    (ha2 : a2 ∉ D → 2 ≤ (D ∩ {v, b1, b2}).card)
    (hb1 : b1 ∉ D → 2 ≤ (D ∩ {u, a1, a2}).card)
    (hb2 : b2 ∉ D → 2 ≤ (D ∩ {u, a1, a2}).card)
    (hu : u ∉ D → 2 ≤ (D ∩ {b1, b2, y}).card)
    (hv : v ∉ D → 2 ≤ (D ∩ {a1, a2, z}).card)
    (hy : y ∉ D → u ∈ D ∧ x ∈ D)
    (hz : z ∉ D → v ∈ D ∧ x ∈ D) :
    5 ≤ (D ∩ {u, v, a1, a2, b1, b2, x, y, z}).card := by
  -- Extract pairwise inequalities from Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨huv, hua1, hua2, hub1, hub2, hux, huy, huz⟩,
    ⟨hva1, hva2, hvb1, hvb2, hvx, hvy, hvz⟩,
    ⟨ha1a2, ha1b1, ha1b2, ha1x, ha1y, ha1z⟩,
    ⟨ha2b1, ha2b2, ha2x, ha2y, ha2z⟩,
    ⟨hb1b2, hb1x, hb1y, hb1z⟩,
    ⟨hb2x, hb2y, hb2z⟩,
    ⟨hxy, hxz⟩,
    hyz, _⟩
  let B : Finset α := {u, v, a1, a2, b1, b2, x, y, z}
  by_cases hA : a1 ∈ D ∧ a2 ∈ D
  · by_cases hx : x ∈ D
    · -- Disjoint sets: {a1, a2} (2), {x} (1), {u, y} (≥1), {v, z} (≥1)
      have huy_ge : 1 ≤ (D ∩ {u, y}).card := by
        by_cases hyD : y ∈ D
        · exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyD, by simp⟩⟩
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(hy hyD).1, by simp⟩⟩
      have hvz_ge : 1 ≤ (D ∩ {v, z}).card := by
        by_cases hzD : z ∈ D
        · exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzD, by simp⟩⟩
        · exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨(hz hzD).1, by simp⟩⟩
      let S1 : Finset α := D ∩ {a1, a2, x}
      let S2 : Finset α := D ∩ {u, y}
      let S3 : Finset α := D ∩ {v, z}
      have hS1 : S1.card = 3 := by
        have heq : S1 = {a1, a2, x} := by
          ext w; simp only [S1, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl | rfl) <;> refine ⟨?_, by simp⟩
            · exact hA.1
            · exact hA.2
            · exact hx
        rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ha2x]
        · simp [ha1a2, ha1x]
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [S1, S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1.2 with rfl | rfl | rfl <;> rcases h2.2 with h | h <;> first | exact hua1 h.symm | exact ha1y h | exact hua2 h.symm | exact ha2y h | exact hux h.symm | exact hxy h
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]; intro w h12 h3
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h12 h3
        rcases h12 with ⟨_, h1⟩ | ⟨_, h2⟩
        · rcases h1 with rfl | rfl | rfl <;> rcases h3.2 with h | h <;> first | exact hva1 h.symm | exact ha1z h | exact hva2 h.symm | exact ha2z h | exact hvx h.symm | exact hxz h
        · rcases h2 with rfl | rfl <;> rcases h3.2 with h | h <;> first | exact huv h | exact huz h | exact hvy h.symm | exact hyz h
      have hsub : (S1 ∪ S2) ∪ S3 ⊆ D ∩ B := by
        intro w hw
        simp only [S1, S2, S3, B, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with (⟨hD, rfl | rfl | rfl⟩ | ⟨hD, rfl | rfl⟩) | ⟨hD, rfl | rfl⟩ <;> exact ⟨hD, by simp⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12, hS1] at hc
      dsimp only [S2, S3, B] at hc
      omega
    · -- x ∉ D => y ∈ D, z ∈ D, and at least one of {u, b1, b2} is in D
      have hyD : y ∈ D := by by_contra h; exact hx (hy h).2
      have hzD : z ∈ D := by by_contra h; exact hx (hz h).2
      have hub_ge : 1 ≤ (D ∩ {u, b1, b2}).card := by
        by_cases huD : u ∈ D
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huD, by simp⟩⟩
        · have h2 := hu huD
          have hne : (D ∩ {b1, b2}).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hsub : D ∩ {b1, b2, y} ⊆ {y} := by
              intro w hw
              obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
              rcases hwS with rfl | rfl | rfl
              · exact absurd (hempty ▸ Finset.mem_inter.mpr ⟨hwD, by simp⟩) (Finset.notMem_empty _)
              · exact absurd (hempty ▸ Finset.mem_inter.mpr ⟨hwD, by simp⟩) (Finset.notMem_empty _)
              · exact Finset.mem_singleton_self _
            have hle := Finset.card_le_card hsub
            simp at hle; omega
          obtain ⟨w, hw⟩ := hne
          obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwD, by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwS ⊢
            rcases hwS with rfl | rfl <;> simp⟩⟩
      let S1 : Finset α := D ∩ {a1, a2, y, z}
      let S2 : Finset α := D ∩ {u, b1, b2}
      have hS1 : S1.card = 4 := by
        have heq : S1 = {a1, a2, y, z} := by
          ext w; simp only [S1, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, by simp⟩
            · exact hA.1
            · exact hA.2
            · exact hyD
            · exact hzD
        rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz]
        · simp [ha2y, ha2z]
        · simp [ha1a2, ha1y, ha1z]
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [S1, S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1.2 with rfl | rfl | rfl | rfl <;> rcases h2.2 with h | h | h <;>
          first | exact hua1 h.symm | exact ha1b1 h | exact ha1b2 h | exact hua2 h.symm | exact ha2b1 h | exact ha2b2 h | exact huy h.symm | exact hb1y h.symm | exact hb2y h.symm | exact huz h.symm | exact hb1z h.symm | exact hb2z h.symm
      have hsub : S1 ∪ S2 ⊆ D ∩ B := by
        intro w hw
        simp only [S1, S2, B, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with ⟨hD, rfl | rfl | rfl | rfl⟩ | ⟨hD, rfl | rfl | rfl⟩ <;> exact ⟨hD, by simp⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12, hS1] at hc
      dsimp only [S2, B] at hc
      omega
  · by_cases hC : b1 ∈ D ∧ b2 ∈ D
    · by_cases hx : x ∈ D
      · have huy_ge : 1 ≤ (D ∩ {u, y}).card := by
          by_cases hyD : y ∈ D
          · exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyD, by simp⟩⟩
          · exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(hy hyD).1, by simp⟩⟩
        have hvz_ge : 1 ≤ (D ∩ {v, z}).card := by
          by_cases hzD : z ∈ D
          · exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzD, by simp⟩⟩
          · exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨(hz hzD).1, by simp⟩⟩
        let S1 : Finset α := D ∩ {b1, b2, x}
        let S2 : Finset α := D ∩ {u, y}
        let S3 : Finset α := D ∩ {v, z}
        have hS1 : S1.card = 3 := by
          have heq : S1 = {b1, b2, x} := by
            ext w; simp only [S1, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun h => h.2
            · rintro (rfl | rfl | rfl) <;> refine ⟨?_, by simp⟩
              · exact hC.1
              · exact hC.2
              · exact hx
          rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hb2x]
          · simp [hb1b2, hb1x]
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro w h1 h2
          simp only [S1, S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1.2 with rfl | rfl | rfl <;> rcases h2.2 with h | h <;> first | exact hub1 h.symm | exact hb1y h | exact hub2 h.symm | exact hb2y h | exact hux h.symm | exact hxy h
        have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
          rw [Finset.disjoint_left]; intro w h12 h3
          simp only [S1, S2, S3, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h12 h3
          rcases h12 with ⟨_, h1⟩ | ⟨_, h2⟩
          · rcases h1 with rfl | rfl | rfl <;> rcases h3.2 with h | h <;> first | exact hvb1 h.symm | exact hb1z h | exact hvb2 h.symm | exact hb2z h | exact hvx h.symm | exact hxz h
          · rcases h2 with rfl | rfl <;> rcases h3.2 with h | h <;> first | exact huv h | exact huz h | exact hvy h.symm | exact hyz h
        have hsub : (S1 ∪ S2) ∪ S3 ⊆ D ∩ B := by
          intro w hw
          simp only [S1, S2, S3, B, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with (⟨hD, rfl | rfl | rfl⟩ | ⟨hD, rfl | rfl⟩) | ⟨hD, rfl | rfl⟩ <;> exact ⟨hD, by simp⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12, hS1] at hc
        dsimp only [S2, S3, B] at hc
        omega
      · have hyD : y ∈ D := by by_contra h; exact hx (hy h).2
        have hzD : z ∈ D := by by_contra h; exact hx (hz h).2
        have hva_ge : 1 ≤ (D ∩ {v, a1, a2}).card := by
          by_cases hvD : v ∈ D
          · exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvD, by simp⟩⟩
          · have h2 := hv hvD
            have hne : (D ∩ {a1, a2}).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have hsub : D ∩ {a1, a2, z} ⊆ {z} := by
                intro w hw
                obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                rcases hwS with rfl | rfl | rfl
                · exact absurd (hempty ▸ Finset.mem_inter.mpr ⟨hwD, by simp⟩) (Finset.notMem_empty _)
                · exact absurd (hempty ▸ Finset.mem_inter.mpr ⟨hwD, by simp⟩) (Finset.notMem_empty _)
                · exact Finset.mem_singleton_self _
              have hle := Finset.card_le_card hsub
              simp at hle; omega
            obtain ⟨w, hw⟩ := hne
            obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
            exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwD, by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwS ⊢
              rcases hwS with rfl | rfl <;> simp⟩⟩
        let S1 : Finset α := D ∩ {b1, b2, y, z}
        let S2 : Finset α := D ∩ {v, a1, a2}
        have hS1 : S1.card = 4 := by
          have heq : S1 = {b1, b2, y, z} := by
            ext w; simp only [S1, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun h => h.2
            · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, by simp⟩
              · exact hC.1
              · exact hC.2
              · exact hyD
              · exact hzD
          rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hyz]
          · simp [hb2y, hb2z]
          · simp [hb1b2, hb1y, hb1z]
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro w h1 h2
          simp only [S1, S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1.2 with rfl | rfl | rfl | rfl <;> rcases h2.2 with h | h | h <;>
            first | exact hvb1 h.symm | exact ha1b1 h.symm | exact ha2b1 h.symm | exact hvb2 h.symm | exact ha1b2 h.symm | exact ha2b2 h.symm | exact hvy h.symm | exact ha1y h.symm | exact ha2y h.symm | exact hvz h.symm | exact ha1z h.symm | exact ha2z h.symm
        have hsub : S1 ∪ S2 ⊆ D ∩ B := by
          intro w hw
          simp only [S1, S2, B, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with ⟨hD, rfl | rfl | rfl | rfl⟩ | ⟨hD, rfl | rfl | rfl⟩ <;> exact ⟨hD, by simp⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd12, hS1] at hc
        dsimp only [S2, B] at hc
        omega
    · -- Both A and C omit a vertex!
      have hS1_ge : 2 ≤ (D ∩ {v, b1, b2}).card := by
        by_cases h1 : a1 ∈ D
        · exact ha2 (fun h2 => hA ⟨h1, h2⟩)
        · exact ha1 h1
      have hS2_ge : 2 ≤ (D ∩ {u, a1, a2}).card := by
        by_cases h1 : b1 ∈ D
        · exact hb2 (fun h2 => hC ⟨h1, h2⟩)
        · exact hb1 h1
      have hS3_ge : 1 ≤ (D ∩ {x, y, z}).card := by
        by_cases hyD : y ∈ D
        · exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyD, by simp⟩⟩
        · exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(hy hyD).2, by simp⟩⟩
      let S1 : Finset α := D ∩ {v, b1, b2}
      let S2 : Finset α := D ∩ {u, a1, a2}
      let S3 : Finset α := D ∩ {x, y, z}
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [S1, S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1.2 with rfl | rfl | rfl <;> rcases h2.2 with h | h | h <;>
          first | exact huv h.symm | exact hva1 h | exact hva2 h | exact hub1 h.symm | exact ha1b1 h.symm | exact ha2b1 h.symm | exact hub2 h.symm | exact ha1b2 h.symm | exact ha2b2 h.symm
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]; intro w h12 h3
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h12 h3
        rcases h12 with ⟨_, h1⟩ | ⟨_, h2⟩
        · rcases h1 with rfl | rfl | rfl <;> rcases h3.2 with h | h | h <;>
            first | exact hvx h | exact hvy h | exact hvz h | exact hb1x h | exact hb1y h | exact hb1z h | exact hb2x h | exact hb2y h | exact hb2z h
        · rcases h2 with rfl | rfl | rfl <;> rcases h3.2 with h | h | h <;>
            first | exact hux h | exact huy h | exact huz h | exact ha1x h | exact ha1y h | exact ha1z h | exact ha2x h | exact ha2y h | exact ha2z h
      have hsub : (S1 ∪ S2) ∪ S3 ⊆ D ∩ B := by
        intro w hw
        simp only [S1, S2, S3, B, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with (⟨hD, rfl | rfl | rfl⟩ | ⟨hD, rfl | rfl | rfl⟩) | ⟨hD, rfl | rfl | rfl⟩ <;> exact ⟨hD, by simp⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12] at hc
      dsimp only [S1, S2, S3, B] at hc
      omega

private lemma block_dom_ge_five (k : Fin 3) (D : Finset (Fin 33)) (hD : G33.IsKDominating 2 D) :
    5 ≤ (D ∩ blockSet k).card := by
  fin_cases k <;> dsimp only
  · change 5 ≤ (D ∩ blockSet 0).card
    have hEq : blockSet 0 = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 33)) := by decide
    rw [hEq]
    refine block9_ge_five (0 : Fin 33) 1 2 3 4 5 6 7 8 (by decide) D
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide)) ?_ ?_
    · intro hy
      have h2 := two_le_inter_of_notMem hD hy (S := ({0, 6} : Finset (Fin 33))) (by decide)
      constructor
      · by_contra hu
        have hsub : D ∩ ({0, 6} : Finset (Fin 33)) ⊆ ({6} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact absurd hwD hu
          · exact hwS'
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
      · by_contra hx
        have hsub : D ∩ ({0, 6} : Finset (Fin 33)) ⊆ ({0} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hwS'] at hwD; exact absurd hwD hx
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
    · intro hz
      have h2 := two_le_inter_of_notMem hD hz (S := ({1, 6} : Finset (Fin 33))) (by decide)
      constructor
      · by_contra hv
        have hsub : D ∩ ({1, 6} : Finset (Fin 33)) ⊆ ({6} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact absurd hwD hv
          · exact hwS'
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
      · by_contra hx
        have hsub : D ∩ ({1, 6} : Finset (Fin 33)) ⊆ ({1} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hwS'] at hwD; exact absurd hwD hx
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
  · change 5 ≤ (D ∩ blockSet 1).card
    have hEq : blockSet 1 = ({9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset (Fin 33)) := by decide
    rw [hEq]
    refine block9_ge_five (9 : Fin 33) 10 11 12 13 14 15 16 17 (by decide) D
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide)) ?_ ?_
    · intro hy
      have h2 := two_le_inter_of_notMem hD hy (S := ({9, 15} : Finset (Fin 33))) (by decide)
      constructor
      · by_contra hu
        have hsub : D ∩ ({9, 15} : Finset (Fin 33)) ⊆ ({15} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact absurd hwD hu
          · exact hwS'
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
      · by_contra hx
        have hsub : D ∩ ({9, 15} : Finset (Fin 33)) ⊆ ({9} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hwS'] at hwD; exact absurd hwD hx
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
    · intro hz
      have h2 := two_le_inter_of_notMem hD hz (S := ({10, 15} : Finset (Fin 33))) (by decide)
      constructor
      · by_contra hv
        have hsub : D ∩ ({10, 15} : Finset (Fin 33)) ⊆ ({15} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact absurd hwD hv
          · exact hwS'
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
      · by_contra hx
        have hsub : D ∩ ({10, 15} : Finset (Fin 33)) ⊆ ({10} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hwS'] at hwD; exact absurd hwD hx
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
  · change 5 ≤ (D ∩ blockSet 2).card
    have hEq : blockSet 2 = ({18, 19, 20, 21, 22, 23, 24, 25, 26} : Finset (Fin 33)) := by decide
    rw [hEq]
    refine block9_ge_five (18 : Fin 33) 19 20 21 22 23 24 25 26 (by decide) D
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide))
      (fun h => two_le_inter_of_notMem hD h (by decide)) ?_ ?_
    · intro hy
      have h2 := two_le_inter_of_notMem hD hy (S := ({18, 24} : Finset (Fin 33))) (by decide)
      constructor
      · by_contra hu
        have hsub : D ∩ ({18, 24} : Finset (Fin 33)) ⊆ ({24} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact absurd hwD hu
          · exact hwS'
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
      · by_contra hx
        have hsub : D ∩ ({18, 24} : Finset (Fin 33)) ⊆ ({18} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hwS'] at hwD; exact absurd hwD hx
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
    · intro hz
      have h2 := two_le_inter_of_notMem hD hz (S := ({19, 24} : Finset (Fin 33))) (by decide)
      constructor
      · by_contra hv
        have hsub : D ∩ ({19, 24} : Finset (Fin 33)) ⊆ ({24} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact absurd hwD hv
          · exact hwS'
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega
      · by_contra hx
        have hsub : D ∩ ({19, 24} : Finset (Fin 33)) ⊆ ({19} : Finset (Fin 33)) := by
          intro w hw; obtain ⟨hwD, hwS⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_insert.mp hwS with rfl | hwS'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hwS'] at hwD; exact absurd hwD hx
        have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle; omega

private lemma G33_kDominationNumber_ge_18 : 18 ≤ G33.kDominationNumber 2 := by
  unfold SimpleGraph.kDominationNumber
  have hne : {n | ∃ D : Finset (Fin 33), G33.IsKDominating 2 D ∧ D.card = n}.Nonempty :=
    ⟨33, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, by decide⟩
  apply le_csInf hne
  rintro n ⟨D, hD, rfl⟩
  have h0 := block_dom_ge_five 0 D hD
  have h1 := block_dom_ge_five 1 D hD
  have h2 := block_dom_ge_five 2 D hD
  have ht := tail_dom_ge_three D hD
  have hd01 : Disjoint (D ∩ blockSet 0) (D ∩ blockSet 1) :=
    (by decide : Disjoint (blockSet 0) (blockSet 1)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hd01_2 : Disjoint ((D ∩ blockSet 0) ∪ (D ∩ blockSet 1)) (D ∩ blockSet 2) :=
    Finset.disjoint_union_left.mpr
      ⟨(by decide : Disjoint (blockSet 0) (blockSet 2)).mono
          Finset.inter_subset_right Finset.inter_subset_right,
       (by decide : Disjoint (blockSet 1) (blockSet 2)).mono
          Finset.inter_subset_right Finset.inter_subset_right⟩
  have hd012_t : Disjoint (((D ∩ blockSet 0) ∪ (D ∩ blockSet 1)) ∪ (D ∩ blockSet 2)) (D ∩ tailSet) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨(by decide : Disjoint (blockSet 0) tailSet).mono
            Finset.inter_subset_right Finset.inter_subset_right,
         (by decide : Disjoint (blockSet 1) tailSet).mono
            Finset.inter_subset_right Finset.inter_subset_right⟩,
       (by decide : Disjoint (blockSet 2) tailSet).mono
          Finset.inter_subset_right Finset.inter_subset_right⟩
  have hsub : (((D ∩ blockSet 0) ∪ (D ∩ blockSet 1)) ∪ (D ∩ blockSet 2)) ∪ (D ∩ tailSet) ⊆ D := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_inter] at hw
    tauto
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd012_t, Finset.card_union_of_disjoint hd01_2,
    Finset.card_union_of_disjoint hd01] at hc
  omega

open scoped Classical in
/-- Disproof of WOWII Conjecture 392f: there exists a finite simple connected graph `G` on
`n > 2` vertices (specifically `G33`, on 33 vertices and 44 edges with minimum degree 1)
violating `γ₂(G) ≤ μ(G) + μ(G[N(A₂)]) + |X|`. -/
theorem conjecture392f_false :
    ¬ (∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
        G.Connected → 2 < Fintype.card α →
        let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
        let A2 := Finset.univ.filter fun v => G.degree v = 2
        let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
        let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
        (G.kDominationNumber 2 : ℝ) ≤
          G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card) := by
  intro hall
  have h := hall (Fin 33) G33 G33_connected (by decide)
  dsimp only at h
  refine absurd h (not_le.mpr ?_)
  calc _ + _ + _
      ≤ (15 : ℝ) + 0 + 2 := by
        gcongr
        · convert G33_matchingNumber_le_15
        · exact le_of_eq (by convert G33_induce_NA2_matchingNumber_eq_zero)
        · exact le_of_eq ((congrArg ((↑) : ℕ → ℝ) (by convert G33_X_card)).trans Nat.cast_ofNat)
    _ < 18 := by norm_num
    _ ≤ _ := by
        norm_cast
        convert G33_kDominationNumber_ge_18

end Disproof

end WrittenOnTheWallII.GraphConjecture392f
