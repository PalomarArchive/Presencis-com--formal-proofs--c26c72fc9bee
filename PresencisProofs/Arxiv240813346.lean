module

public import PresencisProofs.Arxiv240813346.Basic
public import PresencisProofs.Arxiv240813346.Small
public import PresencisProofs.Arxiv240813346.Analytic
public import PresencisProofs.Arxiv240813346.Kronecker

@[expose] public section

/-!
# Proof of Ballantine-Beck-Merca Conjecture 1(ii) (`arXiv:2408.13346`)

Proves `Arxiv240813346.oddCount_three_ge_distinctCount_three`:
for all `n ≥ 21`, `distinctCount 3 n ≤ oddCount 3 n` (i.e. `d_3(n) ≤ o_3(n)`),
combining:
- `small_range_21_76` (`21 ≤ n ≤ 76`, Selfridge-Straus + Vandermonde + explicit `G_le1` witnesses),
- `finite_range_77_5200` (`77 ≤ n ≤ 5200`, Pentagonal-Newton Kronecker pure-kernel certificates),
- `asymptotic_ge_5200 q_base_lt_5200` (`n ≥ 5200`, elementary Euler-recurrence lower bound on `q(n)`
  vs. elementary `G_le1` generating-function upper bound).
-/

namespace Arxiv240813346

/-- **Conjecture 1 (ii).** $o_3(n) \ge d_3(n)$ for $n \ge 21$. -/
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  by_cases h76 : n ≤ 76
  · exact small_range_21_76 hn h76
  · by_cases h5200 : n ≤ 5200
    · exact finite_range_77_5200 (by omega) h5200
    · exact asymptotic_ge_5200 q_base_lt_5200 (by omega)

end Arxiv240813346
