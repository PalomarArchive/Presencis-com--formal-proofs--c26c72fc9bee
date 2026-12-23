module

public import Mathlib

@[expose] public section

/-!
# Challenge: No Minimally `t`-Tough Chordal Graphs for `t > 1` (`arXiv:2603.05100`)

Verbatim statement of `FormalConjectures/Arxiv/2603.05100/MinimallyToughChordal.lean`
(`Arxiv260305100.no_minimally_tough_chordal_above_one`, matching upstream
`Arxiv.«2603.05100».no_minimally_tough_chordal_above_one`), using the exact definitions of
`SimpleGraph.IsChordal` from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Chordal.lean`
and `Mathoverflow210811.numComponents`, `IsTough`, `HasToughness`, `IsMinimallyTough` from
`FormalConjectures/Mathoverflow/210811.lean`.
-/

namespace SimpleGraph

variable {V : Type*}

/-- A graph is *chordal* if it contains no induced cycle of length `k ≥ 4`. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G

end SimpleGraph

namespace Mathoverflow210811

open SimpleGraph

variable {V : Type*}

/-- The number of connected components of the graph $G - S$ obtained from $G$ by deleting the
vertices in $S$. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- A graph $G$ is $t$-tough if deleting any set $S$ of vertices that disconnects the graph
leaves at most $|S| / t$ components, that is, $t \cdot c(G - S) \leq |S|$ whenever
$c(G - S) > 1$ [KaVa18]. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The toughness of $G$ is $t$: the graph is $t$-tough, but not $t'$-tough for any $t' > t$. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- A graph $G$ is minimally $t$-tough if the toughness of $G$ is $t$ and the deletion of any
edge from $G$ decreases the toughness [KSV18]. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

end Mathoverflow210811

namespace Arxiv260305100

open SimpleGraph Mathoverflow210811

/-- No finite non-complete chordal graph is minimally $t$-tough for any $t > 1$.
`IsMinimallyTough` already excludes complete graphs. -/
theorem no_minimally_tough_chordal_above_one :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsChordal →
      ∀ t : ℝ, 1 < t → ¬ IsMinimallyTough G t := by
  sorry

end Arxiv260305100
