module

public import Mathlib

@[expose] public section

/-!
# Challenge: Disproof of DeVos's Rainbow-Cycle Tournament Conjecture

Negation of `FormalConjectures/Other/SandsSauerWoodrow.lean`
(`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle`) verbatim, using the exact
definitions of `Digraph.IsTournament` from `FormalConjecturesForMathlib` and
`SandsSauerWoodrow.MonoReachable` from `FormalConjectures/Other/SandsSauerWoodrow.lean`.
-/

namespace Digraph

variable {V : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- Disproof of DeVos's rainbow-cycle variant of the Sands–Sauer–Woodrow conjecture:
there exists a finite edge-coloured tournament (specifically on `Fin 6` with `4` colours)
having no rainbow directed cycle of any length `n + 3` and no vertex that reaches every other
vertex by a monochromatic directed path. -/
theorem sands_sauer_woodrow_rainbow_cycle_false :
    ¬ (∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C), G.IsTournament →
      (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
        (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ c (p i) (p (i + 1))) →
      ∃ v, ∀ w, MonoReachable G c v w) := by
  sorry

end SandsSauerWoodrow
