module

public import Mathlib

@[expose] public section

/-!
# Challenge: Erdős Problem 811 (Axenovich–Clemen Cliques Conjecture)

Verbatim statement of `FormalConjectures/ErdosProblems/811.lean`
(`Erdos811.erdos_811.variants.cliques_conjecture`).

*References:*
- [erdosproblems.com/811](https://www.erdosproblems.com/811)
- [ErTu93] P. Erdős and Zs. Tuza, *Rainbow subgraphs in edge-colorings of complete graphs*,
  Ann. Discrete Math. 55 (1993), 81–88.
- [AxCl24] M. Axenovich and F. C. Clemen, *Rainbow subgraphs in edge-colored complete graphs:
  answering two questions by Erdős and Tuza*, J. Graph Theory (2024),
  [arXiv:2209.13867](https://arxiv.org/abs/2209.13867).
- [ClWa23] F. C. Clemen and A. Z. Wagner, *Balanced edge-colorings avoiding rainbow cliques of
  size four*, Electron. J. Combin. 30 (2023), P3.17,
  [arXiv:2303.15476](https://arxiv.org/abs/2303.15476).
-/

namespace SimpleGraph

/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

end SimpleGraph

open Filter SimpleGraph

namespace Erdos811

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. For $m \ge 2$ and $n \equiv 1 \pmod m$ this is
$\lfloor n/m \rfloor$, as on the problem page. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`. -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

/-- Axenovich and Clemen [AxCl24] conjecture that no complete graph $K_q$ with $q \ge 4$ has the
rainbow property. -/
theorem erdos_811.variants.cliques_conjecture (q : ℕ) (hq : 4 ≤ q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  sorry

end Erdos811
