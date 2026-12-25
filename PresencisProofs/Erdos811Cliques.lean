module

public import PresencisProofs.Erdos811Cliques.Defs
public import PresencisProofs.Erdos811Cliques.Analytic
public import PresencisProofs.Erdos811Cliques.Small
public import PresencisProofs.Erdos811Cliques.Blowup89

@[expose] public section

/-!
# Resolution of the Axenovich–Clemen Conjecture on Erdős Problem 811

Proves `Erdos811.erdos_811.variants.cliques_conjecture`:
for every integer `q ≥ 4`, the complete graph `K_q` does not have the rainbow property.

The proof combines:
- Lexicographic power reduction (`no_rainbow_property_of_base`, Axenovich–Clemen Lemma 2.2),
- Case 1 (`not_hasRainbowProperty_odd_ge_10`): Axenovich–Clemen 1-factorization on `K_{l+1}`
  for all `q ≥ 10` with `Odd (q.choose 2)` (`q % 4 ∈ {2, 3}`),
- Case 2 (`not_hasRainbowProperty_even_ge_16`): Random-Permutation Balanced Blow-Up on
  `Fin t × ZMod s` (`K_{ts}`) with finite first-moment counting for all `q ≥ 16`
  with `Even (q.choose 2)` (`q % 4 ∈ {0, 1}`),
- Case 3 (`not_hasRainbowProperty_diametral_ge_12`): Diametral-Swap 2-factorization on `K_{2l+1}`
  for `q = 12, 13` (`q.choose 2 % 4 = 2`),
- Cases 4–6 (`Small.lean`): `q = 4` (Clemen–Wagner `K_{13}`), `q = 5` (new balanced 10-coloring
  of `K_{21}`), and `q = 6, 7` (Axenovich–Clemen `K_{16}, K_{22}`),
- Case 7 (`Blowup89.lean`): `q = 8` (`K_{57} = 3 × K_{19}` blow-up) and `q = 9`
  (`K_{217} = 7 × K_{31}` coset blow-up).
-/

namespace Erdos811

/-- Axenovich and Clemen [AxCl24] conjecture that no complete graph $K_q$ with $q \ge 4$ has the
rainbow property. -/
theorem erdos_811.variants.cliques_conjecture (q : ℕ) (hq : 4 ≤ q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  by_cases h16 : 16 ≤ q
  · rcases Nat.even_or_odd (q.choose 2) with heven | hodd
    · exact not_hasRainbowProperty_even_ge_16 q h16 heven
    · exact not_hasRainbowProperty_odd_ge_10 q (by omega) hodd
  · interval_cases q
    · exact not_hasRainbowProperty_4
    · exact not_hasRainbowProperty_5
    · exact not_hasRainbowProperty_6
    · exact not_hasRainbowProperty_7
    · exact not_hasRainbowProperty_8
    · exact not_hasRainbowProperty_9
    · exact not_hasRainbowProperty_odd_ge_10 10 (by omega) (by decide)
    · exact not_hasRainbowProperty_odd_ge_10 11 (by omega) (by decide)
    · exact not_hasRainbowProperty_diametral_ge_12 12 (by omega) (by decide)
    · exact not_hasRainbowProperty_diametral_ge_12 13 (by omega) (by decide)
    · exact not_hasRainbowProperty_odd_ge_10 14 (by omega) (by decide)
    · exact not_hasRainbowProperty_odd_ge_10 15 (by omega) (by decide)

end Erdos811
