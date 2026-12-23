module

public import Mathlib

@[expose] public section

/-!
# Challenge: Unconditional `Ω(N^{5/8})` Lower Bound for Linek's 1989 Problem

Matching `FormalConjectures/Arxiv/2311.15334/LinekProblem.lean`, for any finite simple graph `G`,
let `indepCount G` be the number of independent vertex sets of `G` (including the empty set), and
let `treeIndepCountsUpTo N` be the set of integers `n ∈ [1, N]` realized as `indepCount T` for some
finite tree `T`.

Proves unconditionally for all `N ≥ 84`:
  `((N : ℝ) / 84) ^ 5 ≤ ((treeIndepCountsUpTo N).card : ℝ) ^ 8`
and
  `(1 / 16 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 8) ≤ ((treeIndepCountsUpTo N).card : ℝ)`.
-/

namespace LinekLowerBound

open SimpleGraph Finset

noncomputable def indepCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Finset V // G.IsIndepSet (s : Set V)}

noncomputable def treeIndepCountsUpTo (N : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.Icc 1 N).filter fun n =>
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)), T.IsTree ∧ indepCount T = n

theorem linek_lower_bound_pow8 (N : ℕ) (hN : 84 ≤ N) :
    ((N : ℝ) / 84) ^ 5 ≤ ((treeIndepCountsUpTo N).card : ℝ) ^ 8 := by
  sorry

theorem linek_lower_bound_rpow (N : ℕ) (hN : 84 ≤ N) :
    (1 / 16 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 8) ≤ ((treeIndepCountsUpTo N).card : ℝ) := by
  sorry

end LinekLowerBound
