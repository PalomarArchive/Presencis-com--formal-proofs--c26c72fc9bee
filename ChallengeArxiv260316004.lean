module

public import Mathlib

@[expose] public section

/-!
# Challenge: A Permutation Avoidance Game (`arXiv:2603.16004`)

Verbatim statement of `FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean`
(`Arxiv260316004.reverse_strategy_wins` and `Arxiv260316004.second_player_wins`, matching upstream
`Arxiv.«2603.16004».reverse_strategy_wins` and `Arxiv.«2603.16004».second_player_wins`).

*Reference:* [arXiv:2603.16004](https://arxiv.org/abs/2603.16004)
**A Permutation Avoidance Game with Reverse Replies and Monotone Traps**
by *Henning Ulfarsson*
-/

namespace Arxiv260316004

/-- A permutation $\sigma$ of `Fin n` contains a pattern `p` of length `k` if some `k` positions of
$\sigma$, read left to right, are order-isomorphic to `p`. -/
def Contains {n k : ℕ} (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, p i < p j ↔ σ (f i) < σ (f j)

/-- The positions reachable in one move from `X` when the pattern length is `k`: choose a pattern
contained in some permutation of `X` and keep the permutations of `X` that avoid it. -/
def moves (n k : ℕ) (X : Set (Equiv.Perm (Fin n))) : Set (Set (Equiv.Perm (Fin n))) :=
  {Y | ∃ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) ∧ Y = {σ ∈ X | ¬ Contains σ p}}

mutual

/-- A $P$-position: the player to move loses, so every move leads to an $N$-position. -/
inductive IsPPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n))) (h : ∀ Y ∈ moves n k X, IsNPosition n k Y) :
      IsPPosition n k X

/-- An $N$-position: the player to move wins, so some move leads to a $P$-position. -/
inductive IsNPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X Y : Set (Equiv.Perm (Fin n))) (hY : Y ∈ moves n k X) (h : IsPPosition n k Y) :
      IsNPosition n k X

end

/-- The reverse of a pattern: the pattern read from right to left. -/
def reversePattern {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans p

/-- The permutations of `X` that avoid the pattern `p`. -/
def avoiding {n k : ℕ} (X : Set (Equiv.Perm (Fin n))) (p : Equiv.Perm (Fin k)) :
    Set (Equiv.Perm (Fin n)) :=
  {σ ∈ X | ¬ Contains σ p}

/-- The reverse strategy wins from `X` with Player I to move: after every legal move `p` of
Player I, the reverse pattern of `p` is a legal move in the resulting position, and the reverse
strategy wins again from the position after that reply. -/
inductive ReverseStrategyWins (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n)))
      (hlegal : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ∃ σ ∈ avoiding X p, Contains σ (reversePattern p))
      (hrec : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ReverseStrategyWins n k (avoiding (avoiding X p) (reversePattern p))) :
      ReverseStrategyWins n k X

/-- **Conjecture 2.9.** For every pattern length $k \ge 3$ and all sufficiently large $n$, the
reverse strategy wins for Player II in the game started from all permutations of length $n$:
whatever pattern Player I chooses, Player II may answer with its reverse. -/
theorem reverse_strategy_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, ReverseStrategyWins n k Set.univ := by
  sorry

/-- For every pattern length $k \ge 3$, the second player wins the game started from all
permutations of length $n$, for all sufficiently large $n$. -/
theorem second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ := by
  sorry

end Arxiv260316004
