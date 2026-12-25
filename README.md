# Presencis Formal Proofs

Self-contained, machine-checked Lean 4 (`v4.36.0` + `Mathlib v4.36.0`) formalizations of open mathematical conjectures tracked in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), published by [Presencis Research, Development & Engineering](https://presencis.dev/).

Every proof uses **zero `sorry`**, **zero `native_decide`**, and strictly the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), structured for mechanical verification with `lake comparator` and the [Palomar Registry](https://palomar-registry.org/).

## Verified Results

| Problem | Upstream Statement | Result | Comparator Config | Ledger Page |
|---|---|---|---|---|
| **arXiv:2608.27697 (Conj. 12)** | `Arxiv260827697.infinite_sporadic_no_triangular_pair` | **Proved** (Fermat descent on $n = 2 \cdot 7^{6t+2}$) | `comparator-arxiv-2608-27697.json` | [presencis.dev/proofs/arxiv-2608-27697](https://presencis.dev/proofs/arxiv-2608-27697/) |
| **Erdős Problem 895 (Hindman)** | `Erdos895.erdos_895.variants.hindman` | **Proved** (Hajnal 1995 for all $k \ge 1$) | `comparator-erdos-895-hindman.json` | [presencis.dev/proofs/erdos-895](https://presencis.dev/proofs/erdos-895/) |
| **Erdős Problem 1032 (5-Critical)** | `Erdos1032.erdos_1032.variants.five` | **Proved** ($\delta(G) \ge n/150$) | `comparator-erdos-1032-five.json` | [presencis.dev/proofs/erdos-1032](https://presencis.dev/proofs/erdos-1032/) |
| **Erdős Problem 62 (Large Girth)** | `¬ Erdos62.erdos_62.variants.large_girth` | **Disproved** ($\aleph_1$-chromatic tagged arc graph) | `comparator-erdos-62-large-girth.json` | [presencis.dev/proofs/erdos-62](https://presencis.dev/proofs/erdos-62/) |
| **arXiv:2605.14229 (Problem 7)** | `Arxiv260514229.lm_diameter_attains_gap_bound` | **Proved** (Exact greedy gap bound for all $n \ge 1$) | `comparator-arxiv-2605-14229.json` | [presencis.dev/proofs/arxiv-2605-14229](https://presencis.dev/proofs/arxiv-2605-14229/) |
| **arXiv:2201.04225 (Conj. 1)** | `Arxiv220104225.algebraic_connectivity_lower_bound` | **Proved** (Unconditional Fiedler cut-and-matching bound for all $n \ge 2$; [`PALOMAR-2026-12-24-000023`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000023&version=1)) | `comparator-arxiv-2201-04225.json` | [presencis.dev/proofs/arxiv-2201-04225](https://presencis.dev/proofs/arxiv-2201-04225/) |
| **Linek 1989 (`arXiv:2311.15334`)** | `LinekLowerBound.linek_lower_bound_rpow` | **New Unconditional Lower Bound** ($I(N) \ge \frac{1}{16} N^{5/8}$ for all $N \ge 84$, improving `arXiv:2604.19094`'s $N^{0.1966}$; [`PALOMAR-2026-12-25-000135`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000135&version=1)) | `comparator-linek-1989-lower-bound.json` | [presencis.dev/proofs/linek-1989](https://presencis.dev/proofs/linek-1989/) |
| **WOWII Conjecture 392f ($\delta = 1$)** | `WrittenOnTheWallII.GraphConjecture392f.conjecture392f_false` | **Disproved** (Explicit 33-vertex, 44-edge $\delta = 1$ counterexample $G_{33}$ with $\gamma_2 = 18 > 15 + 0 + 2 = 17$) | `comparator-wowii-392f-disproof.json` | [presencis.dev/proofs/wowii-392f](https://presencis.dev/proofs/wowii-392f/) |
| **arXiv:2603.05100 (Dallard–Katona–Milanič–Varga Conj. 1.2, $t > 1$)** | `Arxiv260305100.no_minimally_tough_chordal_above_one` | **Proved** (Unconditional clique-tree simultaneous restoration proof for all real $t > 1$; [`PALOMAR-2026-12-24-000199`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000199&version=1)) | `comparator-arxiv-2603-05100.json` | [presencis.dev/proofs/arxiv-2603-05100](https://presencis.dev/proofs/arxiv-2603-05100/) |
| **arXiv:2603.16004 (Ulfarsson Conj. 2.9)** | `Arxiv260316004.reverse_strategy_wins`, `Arxiv260316004.second_player_wins` | **Proved** (Uniform one-point monotone-inflation minimality proof for all $k \ge 3$ and all sufficiently large $n$; [`PALOMAR-2026-12-25-000073`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073&version=1)) | `comparator-arxiv-2603-16004.json` | [presencis.dev/proofs/arxiv-2603-16004](https://presencis.dev/proofs/arxiv-2603-16004/) |
| **arXiv:2408.13346 (Ballantine–Beck–Merca Conj. 1(ii))** | `Arxiv240813346.oddCount_three_ge_distinctCount_three` | **Proved** (100%-elementary proof of $o_3(n) \ge d_3(n)$ for all $n \ge 21$: $m_1 \ge 2$ injectivity, $\{a, 2a\}$ pairing, Euler recurrence, AM-GM Markov bound, Selfridge–Straus + pure-kernel Kronecker certification) | `comparator-arxiv-2408-13346.json` | [presencis.dev/proofs/arxiv-2408-13346](https://presencis.dev/proofs/arxiv-2408-13346/) |
| **Erdős Problem 811 (Axenovich–Clemen Cliques Conjecture, `arXiv:2209.13867`)** | `Erdos811.erdos_811.variants.cliques_conjecture` | **Proved** (Complete resolution for all $q \ge 4$: lexicographic power reduction, random-permutation balanced blow-up on $[t] \times \mathbb{Z}_s$ for all even-$\ell$ $q \ge 16$, diametral-swap $2$-factorization for $q = 12, 13$, odd-$\ell$ $1$-factorization for $q \ge 10$, and pure-kernel GMP-bitmask verification for $q \in \{4,5,6,7,8,9\}$) | `comparator-erdos-811-cliques.json` | [presencis.dev/proofs/erdos-811-cliques](https://presencis.dev/proofs/erdos-811-cliques/) |
| **DeVos Rainbow-Cycle Conjecture (Sands–Sauer–Woodrow `rainbow_cycle` Variant, 2008)** | `¬ SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` (`SandsSauerWoodrow.sands_sauer_woodrow_rainbow_cycle_false`) | **Disproved** (Explicit minimal $6$-vertex, $4$-colour tournament on $\operatorname{Fin} 6$ with zero rainbow directed cycles of any length $L \ge 3$ and zero monochromatic kings; each vertex $v$ fails to reach $v - 1$) | `comparator-devos-rainbow-cycle-disproof.json` | [presencis.dev/proofs/devos-rainbow-cycle](https://presencis.dev/proofs/devos-rainbow-cycle/) |

## Building & Verifying

```bash
lake exe cache get
lake build
```

## License

Apache License 2.0 (see `LICENSE`).
