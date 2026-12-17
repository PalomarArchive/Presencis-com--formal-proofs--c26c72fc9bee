module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Challenge: arXiv:2608.27697, Conjecture 12 (Diophantine Pairs of Triangular Numbers)

Matches `FormalConjectures/Arxiv/2608.27697/DiophantineTriangularNumbers.lean`
(`Arxiv.«2608.27697».infinite_sporadic_no_triangular_pair`) verbatim.
-/

namespace Nat

/-- The `n`-th triangular number `T_n = n(n + 1) / 2`. -/
def triangular (n : ℕ) : ℕ :=
  n * (n + 1) / 2

end Nat

namespace Arxiv.«2608.27697»

/-- The integer `n` admits a `D(n)` pair of triangular numbers: two positive triangular numbers
`T_a` and `T_b`, not necessarily distinct, whose product plus `n` equals a positive perfect
square `s^2`. The equation is evaluated in `ℤ`. -/
def HasTriangularPair (n : ℤ) : Prop :=
  ∃ a b : ℕ, ∃ s : ℤ, 0 < a ∧ 0 < b ∧ 0 < s ∧
    (Nat.triangular a : ℤ) * (Nat.triangular b : ℤ) + n = s ^ 2

/-- **Sporadic values (Conjecture 12).** There are infinitely many integers
`n ≢ 2, 5 (mod 9)` for which no `D(n)` pair of triangular numbers exists. -/
theorem infinite_sporadic_no_triangular_pair :
    {n : ℤ | n % 9 ≠ 2 ∧ n % 9 ≠ 5 ∧ ¬ HasTriangularPair n}.Infinite := by
  sorry

end Arxiv.«2608.27697»
