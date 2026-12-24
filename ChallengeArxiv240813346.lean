module

public import Mathlib

@[expose] public section

/-!
# Challenge: Partitions and elementary symmetric polynomials (`arXiv:2408.13346`)

Verbatim statement of `FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`
(`Arxiv240813346.oddCount_three_ge_distinctCount_three`, matching upstream
`Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three`).

*Reference:* [arXiv:2408.13346](https://arxiv.org/abs/2408.13346)
**Partitions and elementary symmetric polynomials - an experimental approach**
by *Cristina Ballantine, George Beck, Mircea Merca*
-/

namespace Arxiv240813346

/-- $\mathrm{pre}_j(\lambda)$: the multiset of products of $j$ parts of $\lambda$ chosen at
distinct positions, that is, the monomials of $e_j$ evaluated at the parts of $\lambda$. -/
def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

/-- $o_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts. -/
noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

/-- $d_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with distinct parts. -/
noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

/-- **Conjecture 1 (ii).** $o_3(n) \ge d_3(n)$ for $n \ge 21$. -/
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry

end Arxiv240813346
