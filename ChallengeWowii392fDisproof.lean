module

public import Mathlib

@[expose] public section

/-!
# Challenge: Disproof of Written on the Wall II — Conjecture 392f

Negation of `FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean`
(`WrittenOnTheWallII.GraphConjecture392f.conjecture392f`) verbatim, using the exact
definitions of `SimpleGraph.matchingNumber`, `SimpleGraph.IsKDominating`, and
`SimpleGraph.kDominationNumber` from `FormalConjecturesForMathlib`.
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

open SimpleGraph

open scoped Classical in
/-- Disproof of WOWII Conjecture 392f: there exists a finite simple connected graph `G` on
`n > 2` vertices (specifically an explicit 33-vertex, 44-edge graph with minimum degree 1)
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
  sorry

end WrittenOnTheWallII.GraphConjecture392f
