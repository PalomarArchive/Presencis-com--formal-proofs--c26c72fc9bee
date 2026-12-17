module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Challenge: Erdős Problem 1032 (5-Chromatic Critical Variant)

Matches `FormalConjectures/ErdosProblems/1032.lean`
(`Erdos1032.erdos_1032.variants.five`) verbatim.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- A set of edges is critical if deleting them reduces the chromatic number. -/
def IsCriticalEdges (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

variable (G) in
/-- An edge is critical if deleting it reduces the chromatic number. -/
def IsCriticalEdge (e : Sym2 V) : Prop := G.IsCriticalEdges ({e} : Set (Sym2 V))

/-- A set of vertices is critical if deleting them reduces the chromatic number. -/
def Subgraph.IsCriticalVerts (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

/-- A vertex is critical if deleting it reduces the chromatic number. -/
def Subgraph.IsCriticalVertex (v : V) (G' : G.Subgraph) : Prop := G'.IsCriticalVerts {v}

variable (G) in
/-- A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`,
and deleting any single vertex reduces the chromatic number. -/
def IsCritical (k : ℕ) : Prop := G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end SimpleGraph

namespace Erdos1032

/-- A graph `G` is `k`-critical if it has chromatic number `k` and every proper subgraph has
chromatic number less than `k`. -/
def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

end Erdos1032

open Filter

namespace Erdos1032

open scoped Classical in
/-- There exists `c > 0` such that for arbitrarily large `n`, there is a `5`-chromatic critical
graph on `n` vertices with minimum degree at least `c * n`. -/
theorem erdos_1032.variants.five :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsKCritical G 5 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) := by
  sorry

end Erdos1032
