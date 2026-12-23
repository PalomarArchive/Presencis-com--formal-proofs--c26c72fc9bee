module

public import Mathlib

@[expose] public section

/-!
# Challenge: Barrett–Evans–Hall–Kempton (arXiv:2201.04225), Conjecture 1

Matches `FormalConjectures/Arxiv/2201.04225/AlgebraicConnectivityEccentricity.lean`
(`Arxiv220104225.algebraic_connectivity_lower_bound`) verbatim.
-/

namespace Arxiv220104225

open SimpleGraph

variable {V : Type*} [Fintype V]

open scoped Classical in
/--
The algebraic connectivity $\lambda_2(G)$ of a graph: the second smallest Laplacian eigenvalue,
written as the smallest Rayleigh quotient $x^T L x / x^T x$ of the Laplacian $L$ over nonzero
vectors $x$ orthogonal to the all-ones vector (which lies in the kernel of the Laplacian).
Here $x^T L x = \sum_{uv \in E} (x_u - x_v)^2$ is the sum over unordered edges, so the double sum
over ordered adjacent pairs is halved.
-/
noncomputable def algebraicConnectivity (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
    r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / ∑ v, (x v) ^ 2}

/--
The vertices of eccentricity at least $3$.
-/
def farVertices (G : SimpleGraph V) : Set V :=
  {v | 3 ≤ G.eccent v}

/--
The lower bound $f_n(x) = \frac{n - x + 1 - \sqrt{(n - x + 1)^2 - 4(n - 2x)}}{2}$.
-/
noncomputable def lowerBound (n : ℕ) (x : ℝ) : ℝ :=
  ((n - x + 1) - Real.sqrt ((n - x + 1) ^ 2 - 4 * (n - 2 * x))) / 2

/--
**Conjecture 1.** For a graph $G$ on $n \ge 2$ vertices, with $D(G)$ the set of
vertices of eccentricity at least $3$ and $k = |D(G)| / 2$, we have
$\lambda_2(G) \ge \frac{n - k + 1 - \sqrt{(n - k + 1)^2 - 4(n - 2k)}}{2}$.
-/
theorem algebraic_connectivity_lower_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    lowerBound n ((farVertices G).ncard / 2 : ℝ) ≤ algebraicConnectivity G := by
  sorry

end Arxiv220104225
