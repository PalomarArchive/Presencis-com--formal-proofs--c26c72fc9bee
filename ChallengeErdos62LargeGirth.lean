module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section

/-!
# Challenge: Disproof of Erdős Problem 62 (Large-Girth Variant, Erdős 1987)

Negation of `FormalConjectures/ErdosProblems/62.lean`
(`Erdos62.erdos_62.variants.large_girth`) verbatim.
-/

namespace SimpleGraph

/-- Cardinal-valued chromatic number of a simple graph. -/
noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

open Cardinal SimpleGraph

namespace Erdos62

/-- Disproof of Erdős's 1987 large-girth common-subgraph prediction: it is false that every
`ℵ₁`-chromatic graph contains all finite `4`-chromatic graphs of sufficiently large girth. -/
theorem erdos_62.variants.large_girth_false :
    ¬ (∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
        ∃ g : ℕ, ∀ (W : Type) [Finite W] (H : SimpleGraph W),
          H.chromaticCardinal = 4 → g ≤ H.girth → H ⊑ G) := by
  sorry

end Erdos62
