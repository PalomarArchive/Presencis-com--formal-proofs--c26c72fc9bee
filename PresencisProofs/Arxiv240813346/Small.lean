module

public import PresencisProofs.Arxiv240813346.Basic

@[expose] public section

/-!
# Selfridge-Straus power-sum injectivity and small cases (`21 ≤ n ≤ 76`) for `arXiv:2408.13346`

Contains:
1. Inclusion-exclusion + Vandermonde proof of Selfridge-Straus injectivity:
   `pre 3` is injective on all partitions of length `ℓ ∈ {4..26} \ {6}`.
2. Small-n computational certificates (for odd `n ∈ {21,23,25,27,29,31}` length-3 odd partitions
   and even `n ∈ {22,24,...,38}` length-6 odd partitions, plus the 1/2 explicit `G_le1` exclusions
   at `n = 22` and `n = 24`).
3. Theorem `small_cases`: given the exact values of `q n` and `#(G_le1 n)` for `21 ≤ n ≤ 76`
   (supplied by `Kronecker.lean`), proves `distinctCount 3 n ≤ oddCount 3 n` for all `21 ≤ n ≤ 76`.
-/

open Finset

namespace Arxiv240813346

/-! ### Part 1: Selfridge-Straus power-sum injectivity for `ℓ ∈ {4..26} \ {6}` -/

def powSum {ℓ : ℕ} (x : Fin ℓ → ℝ) (r : ℕ) : ℝ := ∑ i : Fin ℓ, (x i) ^ r

def triplePowSum {ℓ : ℕ} (x : Fin ℓ → ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard 3, (∑ i ∈ s, x i) ^ r

/-- Inclusion-exclusion relating `6 * ∑_{i < j < k} (x_i + x_j + x_k)^r` to unrestricted sums. -/
lemma six_mul_triplePowSum {ℓ : ℕ} (x : Fin ℓ → ℝ) (r : ℕ) :
    6 * triplePowSum x r =
      (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, (x i + x j + x k) ^ r)
      - 3 * (∑ i : Fin ℓ, ∑ j : Fin ℓ, (2 * x i + x j) ^ r)
      + 2 * (∑ i : Fin ℓ, (3 * x i) ^ r) := by
  let f : Fin ℓ → Fin ℓ → Fin ℓ → ℝ := fun i j k => (x i + x j + x k) ^ r
  -- Split the triple sum over (i, j, k) ∈ Fin ℓ × Fin ℓ × Fin ℓ
  let T : Finset (Fin ℓ × Fin ℓ × Fin ℓ) := Finset.univ
  let T_dist := T.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  -- First prove ∑ t ∈ T_dist, f t.1 t.2.1 t.2.2 = 6 * triplePowSum x r via fiberwise sum over powersetCard 3
  have hdist : (∑ t ∈ T_dist, f t.1 t.2.1 t.2.2) = 6 * triplePowSum x r := by
    have hmaps : ∀ t ∈ T_dist, ({t.1, t.2.1, t.2.2} : Finset (Fin ℓ)) ∈
        (Finset.univ : Finset (Fin ℓ)).powersetCard 3 := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h13, h23⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, triplePowSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs3 : #s = 3 := (Finset.mem_powersetCard.mp hs).2
    rcases Finset.card_eq_three.mp hs3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hsum_s : ∑ i ∈ ({a, b, c} : Finset (Fin ℓ)), x i = x a + x b + x c := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
          Finset.sum_singleton, add_assoc]
    rw [hsum_s]
    -- The fiber of {a, b, c} in T_dist is the 6 permutations of (a, b, c)
    let perms : Finset (Fin ℓ × Fin ℓ × Fin ℓ) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hfib : T_dist.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin ℓ)) = {a, b, c}) = perms := by
      ext ⟨i, j, k⟩
      simp only [Finset.mem_filter, T_dist, T, Finset.mem_univ, true_and, perms,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hij, hik, hjk⟩, hset⟩
        have hi : i ∈ ({a, b, c} : Finset (Fin ℓ)) := by rw [← hset]; simp
        have hj : j ∈ ({a, b, c} : Finset (Fin ℓ)) := by rw [← hset]; simp
        have hk : k ∈ ({a, b, c} : Finset (Fin ℓ)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl <;> simp_all
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨hab, hac, hbc⟩, rfl⟩
        · exact ⟨⟨hac, hab, hbc.symm⟩, by ext z; simp; tauto⟩
        · exact ⟨⟨hab.symm, hbc, hac⟩, by ext z; simp; tauto⟩
        · exact ⟨⟨hbc, hab.symm, hac.symm⟩, by ext z; simp; tauto⟩
        · exact ⟨⟨hac.symm, hbc.symm, hab⟩, by ext z; simp; tauto⟩
        · exact ⟨⟨hbc.symm, hac.symm, hab.symm⟩, by ext z; simp; tauto⟩
    rw [hfib]
    have hcard_perms : #perms = 6 := by
      simp only [perms]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    have hconst : ∀ t ∈ perms, f t.1 t.2.1 t.2.2 = (x a + x b + x c) ^ r := by
      intro t ht
      simp only [perms, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [f] <;> ring_nf
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_perms, nsmul_eq_mul]
    norm_num
  -- Now express ∑ i, ∑ j, ∑ k, f i j k as T_dist + the 3 pair-coincidence pieces + diagonal
  have htotal : (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, f i j k) =
      (∑ t ∈ T_dist, f t.1 t.2.1 t.2.2)
      + 3 * (∑ i : Fin ℓ, ∑ j : Fin ℓ, (2 * x i + x j) ^ r)
      - 2 * (∑ i : Fin ℓ, (3 * x i) ^ r) := by
    have hS3 : (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, f i j k) =
        ∑ t ∈ T, f t.1 t.2.1 t.2.2 := by
      dsimp only [T]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
    -- Pointwise identity on T: f(i,j,k) = [distinct] + [i=j ∧ j≠k] + [i=k ∧ k≠j] + [j=k ∧ i≠j] + [i=j=k]
    have hpt : ∀ t ∈ T, f t.1 t.2.1 t.2.2 =
        (if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then f t.1 t.2.1 t.2.2 else 0)
        + (if t.1 = t.2.1 ∧ t.2.1 ≠ t.2.2 then f t.1 t.2.1 t.2.2 else 0)
        + (if t.1 = t.2.2 ∧ t.2.2 ≠ t.2.1 then f t.1 t.2.1 t.2.2 else 0)
        + (if t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1 then f t.1 t.2.1 t.2.2 else 0)
        + (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then f t.1 t.2.1 t.2.2 else 0) := by
      rintro ⟨i, j, k⟩ _
      by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hij; subst hik; simp
      · exfalso; exact hjk (hij.symm.trans hik)
      · exfalso; exact hik (hij.trans hjk)
      · subst hij; simp [hjk, Ne.symm hjk]
      · exfalso; exact hij (hik.trans hjk.symm)
      · subst hik; simp [hij, Ne.symm hij]
      · subst hjk; simp [hij]
      · simp [hij, hik, hjk]
    rw [hS3, Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib]
    have hD : (∑ t ∈ T, if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then f t.1 t.2.1 t.2.2 else 0) =
        ∑ t ∈ T_dist, f t.1 t.2.1 t.2.2 := by
      rw [← Finset.sum_filter]
    have hP1 : (∑ t ∈ T, if t.1 = t.2.1 ∧ t.2.1 ≠ t.2.2 then f t.1 t.2.1 t.2.2 else 0) =
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, (2 * x i + x j) ^ r) - (∑ i : Fin ℓ, (3 * x i) ^ r) := by
      have : (∑ t ∈ T, if t.1 = t.2.1 ∧ t.2.1 ≠ t.2.2 then f t.1 t.2.1 t.2.2 else 0) =
          ∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, if i = j ∧ j ≠ k then f i j k else 0 := by
        dsimp only [T]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
      rw [this]
      have hinner : ∀ i : Fin ℓ,
          (∑ j : Fin ℓ, ∑ k : Fin ℓ, if i = j ∧ j ≠ k then f i j k else 0) =
          (∑ k : Fin ℓ, (2 * x i + x k) ^ r) - (3 * x i) ^ r := by
        intro i
        have h1 : ∀ j : Fin ℓ, (∑ k : Fin ℓ, if i = j ∧ j ≠ k then f i j k else 0) =
            if i = j then ∑ k : Fin ℓ, if i ≠ k then (2 * x i + x k) ^ r else 0 else 0 := by
          intro j
          by_cases hij : i = j
          · subst hij; simp only [true_and, ↓reduceIte]; refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp [f, two_mul]
          · simp [hij]
        rw [Finset.sum_congr rfl fun j _ => h1 j]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have h2 : (∑ k : Fin ℓ, (2 * x i + x k) ^ r) =
            (∑ k : Fin ℓ, if i ≠ k then (2 * x i + x k) ^ r else 0) + (3 * x i) ^ r := by
          have : ∀ k : Fin ℓ, (2 * x i + x k) ^ r =
              (if i ≠ k then (2 * x i + x k) ^ r else 0) +
              (if i = k then (3 * x i) ^ r else 0) := by
            intro k; by_cases hik : i = k
            · subst hik; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]; ring_nf
            · simp [hik]
          conv_lhs => rw [Finset.sum_congr rfl fun k _ => this k]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp
        linarith
      rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_sub_distrib]
    have hP2 : (∑ t ∈ T, if t.1 = t.2.2 ∧ t.2.2 ≠ t.2.1 then f t.1 t.2.1 t.2.2 else 0) =
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, (2 * x i + x j) ^ r) - (∑ i : Fin ℓ, (3 * x i) ^ r) := by
      rw [← hP1]
      refine Finset.sum_nbij (fun t => (t.1, t.2.2, t.2.1))
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by
          rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl)
        (fun ⟨a, b, c⟩ _ => ⟨(a, c, b), Finset.mem_univ _, rfl⟩)
        (fun ⟨i, j, k⟩ _ => by simp only [f]; split_ifs <;> ring_nf)
    have hP3 : (∑ t ∈ T, if t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1 then f t.1 t.2.1 t.2.2 else 0) =
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, (2 * x i + x j) ^ r) - (∑ i : Fin ℓ, (3 * x i) ^ r) := by
      rw [← hP1]
      refine Finset.sum_nbij (fun t => (t.2.1, t.2.2, t.1))
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by
          rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl)
        (fun ⟨a, b, c⟩ _ => ⟨(c, a, b), Finset.mem_univ _, rfl⟩)
        (fun ⟨i, j, k⟩ _ => by
          have hiff : (j = k ∧ i ≠ j) ↔ (j = k ∧ k ≠ i) :=
            ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← h1]; exact h2.symm⟩,
             fun ⟨h1, h2⟩ => ⟨h1, by rw [h1]; exact h2.symm⟩⟩
          simp only [f, hiff]
          split_ifs <;> ring_nf)
    have hDiag : (∑ t ∈ T, if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then f t.1 t.2.1 t.2.2 else 0) =
        ∑ i : Fin ℓ, (3 * x i) ^ r := by
      have : (∑ t ∈ T, if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then f t.1 t.2.1 t.2.2 else 0) =
          ∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, if i = j ∧ j = k then f i j k else 0 := by
        dsimp only [T]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∀ j : Fin ℓ, (∑ k : Fin ℓ, if i = j ∧ j = k then f i j k else 0) =
          if i = j then (3 * x i) ^ r else 0 := by
        intro j; by_cases hij : i = j
        · subst hij; simp only [true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, f]
          ring_nf
        · simp [hij]
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_eq]
      simp
    rw [hD, hP1, hP2, hP3, hDiag]
    ring
  linarith

/-- Coefficient `C_3(ℓ, r) = 3ℓ² - 3ℓ(2^r + 1) + 2·3^r` in Selfridge-Straus. -/
def C3 (ℓ r : ℕ) : ℤ := 3 * (ℓ : ℤ) ^ 2 - 3 * (ℓ : ℤ) * (2 ^ r + 1) + 2 * 3 ^ r

lemma C3_ne_zero_range :
    ∀ ℓ ∈ Finset.Icc 4 26, ℓ ≠ 6 → ∀ r ∈ Finset.Icc 1 (2 * ℓ), C3 ℓ r ≠ 0 := by
  decide

/-- Power-sum extraction step: if `powSum x m = powSum y m` for all `m < r` (and `r ≥ 1`), then
`6 * (triplePowSum x r - triplePowSum y r) = C3 ℓ r * (powSum x r - powSum y r)`. -/
lemma selfridge_straus_step {ℓ r : ℕ} (hr : 1 ≤ r) (x y : Fin ℓ → ℝ)
    (hprev : ∀ m < r, powSum x m = powSum y m) :
    6 * (triplePowSum x r - triplePowSum y r) =
      (C3 ℓ r : ℝ) * (powSum x r - powSum y r) := by
  have hP0x : powSum x 0 = (ℓ : ℝ) := by simp [powSum]
  have hP0y : powSum y 0 = (ℓ : ℝ) := by simp [powSum]
  -- Helper: expand ∑ i, ∑ j, (a * x i + b * x j)^m in terms of powSum
  have hexp2 : ∀ (z : Fin ℓ → ℝ) (a b : ℝ) (m : ℕ),
      (∑ i : Fin ℓ, ∑ j : Fin ℓ, (a * z i + b * z j) ^ m) =
        ∑ u ∈ Finset.range (m + 1),
          (m.choose u : ℝ) * a ^ u * b ^ (m - u) * powSum z u * powSum z (m - u) := by
    intro z a b m
    have hpt : ∀ i j : Fin ℓ, (a * z i + b * z j) ^ m =
        ∑ u ∈ Finset.range (m + 1),
          (m.choose u : ℝ) * a ^ u * b ^ (m - u) * (z i) ^ u * (z j) ^ (m - u) := by
      intro i j
      rw [add_pow]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_pow, mul_pow]
      ring
    simp_rw [hpt]
    calc (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ u ∈ Finset.range (m + 1),
            (m.choose u : ℝ) * a ^ u * b ^ (m - u) * (z i) ^ u * (z j) ^ (m - u))
        = ∑ i : Fin ℓ, ∑ u ∈ Finset.range (m + 1), ∑ j : Fin ℓ,
            (m.choose u : ℝ) * a ^ u * b ^ (m - u) * (z i) ^ u * (z j) ^ (m - u) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u ∈ Finset.range (m + 1), ∑ i : Fin ℓ, ∑ j : Fin ℓ,
            (m.choose u : ℝ) * a ^ u * b ^ (m - u) * (z i) ^ u * (z j) ^ (m - u) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          calc ∑ i : Fin ℓ, ∑ j : Fin ℓ,
                (m.choose u : ℝ) * a ^ u * b ^ (m - u) * (z i) ^ u * (z j) ^ (m - u)
              = ∑ i : Fin ℓ, ((m.choose u : ℝ) * a ^ u * b ^ (m - u) * (z i) ^ u) * powSum z (m - u) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [powSum, Finset.mul_sum]
            _ = ((m.choose u : ℝ) * a ^ u * b ^ (m - u) * powSum z u) * powSum z (m - u) := by
                rw [← Finset.sum_mul]
                congr 1
                rw [powSum, Finset.mul_sum]
  -- Difference of double sums for (2 * x i + x j)^r
  have hdiff2 :
      (∑ i : Fin ℓ, ∑ j : Fin ℓ, (2 * x i + x j) ^ r) -
      (∑ i : Fin ℓ, ∑ j : Fin ℓ, (2 * y i + y j) ^ r) =
      (ℓ : ℝ) * ((2 : ℝ) ^ r + 1) * (powSum x r - powSum y r) := by
    have h1x := hexp2 x 2 1 r
    have h1y := hexp2 y 2 1 r
    simp only [one_mul, one_pow, mul_one] at h1x h1y
    rw [h1x, h1y, ← Finset.sum_sub_distrib]
    have hterm : ∀ u ∈ Finset.range (r + 1),
        ((r.choose u : ℝ) * (2 : ℝ) ^ u * powSum x u * powSum x (r - u) -
         (r.choose u : ℝ) * (2 : ℝ) ^ u * powSum y u * powSum y (r - u)) =
        (if u = 0 then (ℓ : ℝ) * (powSum x r - powSum y r) else 0) +
        (if u = r then (ℓ : ℝ) * (2 : ℝ) ^ r * (powSum x r - powSum y r) else 0) := by
      intro u hu
      have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      by_cases h0 : u = 0
      · subst h0
        have hr0 : (0 : ℕ) ≠ r := by omega
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
          hP0x, hP0y, ↓reduceIte, hr0, add_zero]
        ring
      · by_cases hrr : u = r
        · subst hrr
          simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hP0x, hP0y,
            h0, ↓reduceIte, zero_add]
          ring
        · have hu_lt : u < r := by omega
          have hru_lt : r - u < r := by omega
          rw [hprev u hu_lt, hprev (r - u) hru_lt]
          simp [h0, hrr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceIte]
    ring
  -- Difference of triple sums for (x i + x j + x k)^r
  have hdiff3 :
      (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, (x i + x j + x k) ^ r) -
      (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, (y i + y j + y k) ^ r) =
      3 * (ℓ : ℝ) ^ 2 * (powSum x r - powSum y r) := by
    have hexp3 : ∀ (z : Fin ℓ → ℝ),
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ, (z i + z j + z k) ^ r) =
        ∑ u ∈ Finset.range (r + 1),
          (r.choose u : ℝ) * (∑ i : Fin ℓ, ∑ j : Fin ℓ, (z i + z j) ^ u) * powSum z (r - u) := by
      intro z
      have hpt : ∀ i j k : Fin ℓ, (z i + z j + z k) ^ r =
          ∑ u ∈ Finset.range (r + 1), (r.choose u : ℝ) * (z i + z j) ^ u * (z k) ^ (r - u) := by
        intro i j k; rw [add_pow]
        refine Finset.sum_congr rfl fun u _ => by ring
      simp_rw [hpt]
      calc (∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ k : Fin ℓ,
              ∑ u ∈ Finset.range (r + 1), (r.choose u : ℝ) * (z i + z j) ^ u * (z k) ^ (r - u))
          = ∑ i : Fin ℓ, ∑ j : Fin ℓ, ∑ u ∈ Finset.range (r + 1),
              (r.choose u : ℝ) * (z i + z j) ^ u * powSum z (r - u) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => by rw [powSum, Finset.mul_sum]
        _ = ∑ i : Fin ℓ, ∑ u ∈ Finset.range (r + 1),
              ∑ j : Fin ℓ, (r.choose u : ℝ) * (z i + z j) ^ u * powSum z (r - u) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ u ∈ Finset.range (r + 1),
              ∑ i : Fin ℓ, ∑ j : Fin ℓ, (r.choose u : ℝ) * (z i + z j) ^ u * powSum z (r - u) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hexp3 x, hexp3 y, ← Finset.sum_sub_distrib]
    have hpair_lt : ∀ u < r,
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, (x i + x j) ^ u) =
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, (y i + y j) ^ u) := by
      intro u hu
      have hx' := hexp2 x 1 1 u
      have hy' := hexp2 y 1 1 u
      simp only [one_mul, one_pow, mul_one] at hx' hy'
      rw [hx', hy']
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvu : v ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      rw [hprev v (by omega), hprev (u - v) (by omega)]
    have hpair_r :
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, (x i + x j) ^ r) -
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, (y i + y j) ^ r) =
        2 * (ℓ : ℝ) * (powSum x r - powSum y r) := by
      have hx' := hexp2 x 1 1 r
      have hy' := hexp2 y 1 1 r
      simp only [one_mul, one_pow, mul_one] at hx' hy'
      rw [hx', hy', ← Finset.sum_sub_distrib]
      have ht : ∀ v ∈ Finset.range (r + 1),
          ((r.choose v : ℝ) * powSum x v * powSum x (r - v) -
           (r.choose v : ℝ) * powSum y v * powSum y (r - v)) =
          (if v = 0 then (ℓ : ℝ) * (powSum x r - powSum y r) else 0) +
          (if v = r then (ℓ : ℝ) * (powSum x r - powSum y r) else 0) := by
        intro v hv
        have hvr : v ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        by_cases h0 : v = 0
        · subst h0
          have hr0 : (0 : ℕ) ≠ r := by omega
          simp [hP0x, hP0y, hr0]; ring
        · by_cases hrr : v = r
          · subst hrr; simp [hP0x, hP0y, h0]; ring
          · rw [hprev v (by omega), hprev (r - v) (by omega)]; simp [h0, hrr]
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceIte]
      ring
    have hterm3 : ∀ u ∈ Finset.range (r + 1),
        ((r.choose u : ℝ) * (∑ i : Fin ℓ, ∑ j : Fin ℓ, (x i + x j) ^ u) * powSum x (r - u) -
         (r.choose u : ℝ) * (∑ i : Fin ℓ, ∑ j : Fin ℓ, (y i + y j) ^ u) * powSum y (r - u)) =
        (if u = 0 then (ℓ : ℝ) ^ 2 * (powSum x r - powSum y r) else 0) +
        (if u = r then 2 * (ℓ : ℝ) ^ 2 * (powSum x r - powSum y r) else 0) := by
      intro u hu
      have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      by_cases h0 : u = 0
      · subst h0
        have hr0 : (0 : ℕ) ≠ r := by omega
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ↓reduceIte, hr0, add_zero]
        ring
      · by_cases hrr : u = r
        · rw [hrr]
          simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hP0x, hP0y,
            hrr ▸ h0, ↓reduceIte, zero_add]
          calc (∑ i, ∑ j, (x i + x j) ^ r) * (ℓ : ℝ) - (∑ i, ∑ j, (y i + y j) ^ r) * (ℓ : ℝ)
              = ((∑ i, ∑ j, (x i + x j) ^ r) - (∑ i, ∑ j, (y i + y j) ^ r)) * (ℓ : ℝ) := by ring
            _ = 2 * (ℓ : ℝ) * (powSum x r - powSum y r) * (ℓ : ℝ) := by rw [hpair_r]
            _ = 2 * (ℓ : ℝ) ^ 2 * (powSum x r - powSum y r) := by ring
        · rw [hpair_lt u (by omega), hprev (r - u) (by omega)]
          simp [h0, hrr]
    rw [Finset.sum_congr rfl hterm3, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceIte]
    ring
  have hdiff1 : (∑ i : Fin ℓ, (3 * x i) ^ r) - (∑ i : Fin ℓ, (3 * y i) ^ r) =
      (3 : ℝ) ^ r * (powSum x r - powSum y r) := by
    simp only [mul_pow, ← Finset.mul_sum, powSum]
    ring
  have h6x := six_mul_triplePowSum x r
  have h6y := six_mul_triplePowSum y r
  have hC3 : (C3 ℓ r : ℝ) = 3 * (ℓ : ℝ) ^ 2 - 3 * (ℓ : ℝ) * ((2 : ℝ) ^ r + 1) + 2 * (3 : ℝ) ^ r := by
    unfold C3; push_cast; ring
  rw [hC3]
  linarith

lemma powersetCard_map {α β : Type*} (f : α → β) (s : Multiset α) :
    ∀ k, (s.map f).powersetCard k = (s.powersetCard k).map (Multiset.map f) := by
  induction s using Multiset.induction with
  | empty => intro k; cases k <;> simp [powersetCard_succ_zero']
  | cons a t ih =>
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Multiset.map_cons, Multiset.powersetCard_cons, ih, Multiset.map_add,
        Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun u _ => by simp

/-- Selfridge-Straus injectivity: `pre 3` is injective on partitions of length `ℓ ∈ {4..26} \ {6}`. -/
theorem pre_three_inj_of_len {n ℓ : ℕ} (hℓ4 : 4 ≤ ℓ) (hℓ26 : ℓ ≤ 26) (hℓ6 : ℓ ≠ 6)
    {p₁ p₂ : Nat.Partition n} (hp₁ : p₁.parts.card = ℓ) (hp₂ : p₂.parts.card = ℓ)
    (hpre : pre 3 p₁ = pre 3 p₂) : p₁ = p₂ := by
  -- Represent p₁.parts and p₂.parts as lists of length ℓ
  obtain ⟨l₁, hl₁⟩ := Quotient.exists_rep p₁.parts
  obtain ⟨l₂, hl₂⟩ := Quotient.exists_rep p₂.parts
  have hlen₁ : l₁.length = ℓ := by simpa [← hl₁] using hp₁
  have hlen₂ : l₂.length = ℓ := by simpa [← hl₂] using hp₂
  let f₁ : Fin ℓ → ℕ := fun i => l₁.get (i.cast hlen₁.symm)
  let f₂ : Fin ℓ → ℕ := fun i => l₂.get (i.cast hlen₂.symm)
  have hparts₁ : p₁.parts = (Finset.univ : Finset (Fin ℓ)).val.map f₁ := by
    rw [← hl₁]
    have : l₁ = List.ofFn f₁ := by
      refine List.ext_get (by simp [hlen₁]) fun i hi₁ hi₂ => ?_
      simp [f₁]
    conv_lhs => rw [this]
    simp [List.ofFn_eq_map]
  have hparts₂ : p₂.parts = (Finset.univ : Finset (Fin ℓ)).val.map f₂ := by
    rw [← hl₂]
    have : l₂ = List.ofFn f₂ := by
      refine List.ext_get (by simp [hlen₂]) fun i hi₁ hi₂ => ?_
      simp [f₂]
    conv_lhs => rw [this]
    simp [List.ofFn_eq_map]
  let x : Fin ℓ → ℝ := fun i => Real.log (f₁ i : ℝ)
  let y : Fin ℓ → ℝ := fun i => Real.log (f₂ i : ℝ)
  have hf₁_pos : ∀ i : Fin ℓ, 0 < f₁ i := fun i =>
    p₁.parts_pos (by rw [hparts₁]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hf₂_pos : ∀ i : Fin ℓ, 0 < f₂ i := fun i =>
    p₂.parts_pos (by rw [hparts₂]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  -- Connect triplePowSum x r to pre 3 p₁
  have htriple_eq : ∀ r : ℕ, triplePowSum x r = triplePowSum y r := by
    intro r
    have hlink : ∀ (p : Nat.Partition n) (f : Fin ℓ → ℕ)
        (hp : p.parts = (Finset.univ : Finset (Fin ℓ)).val.map f)
        (hf : ∀ i, 0 < f i),
        triplePowSum (fun i => Real.log (f i : ℝ)) r =
        ((pre 3 p).map fun (m : ℕ) => (Real.log (m : ℝ)) ^ r).sum := by
      intro p f hp hf
      unfold triplePowSum pre
      rw [hp, powersetCard_map, Multiset.map_map, Multiset.map_map]
      -- (Finset.univ.powersetCard 3).val = (Finset.univ.val.powersetCard 3).map Finset.val ?
      change (((Finset.univ : Finset (Fin ℓ)).powersetCard 3).val.map
          fun s => (∑ i ∈ s, Real.log (f i : ℝ)) ^ r).sum = _
      have hpc_val : ((Finset.univ : Finset (Fin ℓ)).powersetCard 3).val.map Finset.val =
          (Finset.univ : Finset (Fin ℓ)).val.powersetCard 3 := by
        simp [Finset.powersetCard, Multiset.map_pmap, Multiset.pmap_eq_map]
      rw [← hpc_val, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun s _ => ?_
      simp only [Function.comp]
      congr 1
      have hne0 : ∀ i ∈ s, (f i : ℝ) ≠ 0 := fun i _ => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hf i))
      rw [← Real.log_prod hne0]
      congr 1
      rw [Nat.cast_multiset_prod, Multiset.map_map]
      rfl
    rw [hlink p₁ f₁ hparts₁ hf₁_pos, hlink p₂ f₂ hparts₂ hf₂_pos, hpre]
  -- Strong induction on r ≤ 2 * ℓ: powSum x r = powSum y r
  have hpow : ∀ r ≤ 2 * ℓ, powSum x r = powSum y r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rcases r with _ | r'
      · simp [powSum]
      · have hprev : ∀ m < r' + 1, powSum x m = powSum y m := fun m hm => ih m hm (by omega)
        have hstep := selfridge_straus_step (by omega : 1 ≤ r' + 1) x y hprev
        rw [htriple_eq (r' + 1), sub_self, mul_zero] at hstep
        have hC_ne : C3 ℓ (r' + 1) ≠ 0 :=
          C3_ne_zero_range ℓ (Finset.mem_Icc.mpr ⟨hℓ4, hℓ26⟩) hℓ6 (r' + 1)
            (Finset.mem_Icc.mpr ⟨by omega, hr⟩)
        have hCR_ne : (C3 ℓ (r' + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hC_ne
        have hsub0 : powSum x (r' + 1) - powSum y (r' + 1) = 0 := by
          rcases mul_eq_zero.mp hstep.symm with h | h
          · exact absurd h hCR_ne
          · exact h
        linarith
  -- Vandermonde matrix on A = p₁.parts.toFinset ∪ p₂.parts.toFinset (size m ≤ 2 * ℓ)
  let A : Finset ℕ := p₁.parts.toFinset ∪ p₂.parts.toFinset
  have hA_card : #A ≤ 2 * ℓ := by
    have h1 : #p₁.parts.toFinset ≤ ℓ := le_trans (Multiset.toFinset_card_le _) (by omega)
    have h2 : #p₂.parts.toFinset ≤ ℓ := le_trans (Multiset.toFinset_card_le _) (by omega)
    have h3 : #A ≤ #p₁.parts.toFinset + #p₂.parts.toFinset := Finset.card_union_le _ _
    omega
  let m := #A
  let eA : Fin m ≃ A := (A.equivFin).symm
  let v : Fin m → ℝ := fun a => Real.log ((eA a : ℕ) : ℝ)
  let c : Fin m → ℝ := fun a => (p₁.parts.count (eA a : ℕ) : ℝ) - (p₂.parts.count (eA a : ℕ) : ℝ)
  have hv_inj : Function.Injective v := by
    intro a b hab
    have ha_pos : (0 : ℝ) < ((eA a : ℕ) : ℝ) := by
      have haA : (eA a : ℕ) ∈ A := (eA a).2
      rcases Finset.mem_union.mp haA with ha1 | ha2
      · exact Nat.cast_pos.mpr (p₁.parts_pos (Multiset.mem_toFinset.mp ha1))
      · exact Nat.cast_pos.mpr (p₂.parts_pos (Multiset.mem_toFinset.mp ha2))
    have hb_pos : (0 : ℝ) < ((eA b : ℕ) : ℝ) := by
      have hbA : (eA b : ℕ) ∈ A := (eA b).2
      rcases Finset.mem_union.mp hbA with hb1 | hb2
      · exact Nat.cast_pos.mpr (p₁.parts_pos (Multiset.mem_toFinset.mp hb1))
      · exact Nat.cast_pos.mpr (p₂.parts_pos (Multiset.mem_toFinset.mp hb2))
    have hreal : ((eA a : ℕ) : ℝ) = ((eA b : ℕ) : ℝ) := by
      have := congrArg Real.exp hab
      rwa [Real.exp_log ha_pos, Real.exp_log hb_pos] at this
    exact eA.injective (Subtype.ext (Nat.cast_injective hreal))
  have hmulVec : (Matrix.transpose (Matrix.vandermonde v)).mulVec c = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hlink_pow : ∀ (p : Nat.Partition n) (f : Fin ℓ → ℕ)
        (hp : p.parts = (Finset.univ : Finset (Fin ℓ)).val.map f)
        (hsub : p.parts.toFinset ⊆ A),
        powSum (fun i => Real.log (f i : ℝ)) r.val =
        ∑ a : Fin m, (v a) ^ r.val * (p.parts.count (eA a : ℕ) : ℝ) := by
      intro p f hp hsub
      have h1 : powSum (fun i => Real.log (f i : ℝ)) r.val =
          (p.parts.map fun (k : ℕ) => (Real.log (k : ℝ)) ^ r.val).sum := by
        rw [hp, Multiset.map_map]; rfl
      rw [h1]
      have hms_sum : ∀ (s : Multiset ℕ) (g : ℕ → ℝ),
          (s.map g).sum = ∑ k ∈ s.toFinset, (s.count k : ℝ) * g k := by
        intro s g
        induction s using Multiset.induction with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
          by_cases ha : a ∈ t.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            have ht : ∀ k ∈ t.toFinset, ((a ::ₘ t).count k : ℝ) * g k =
                (t.count k : ℝ) * g k + if k = a then g a else 0 := by
              intro k _
              by_cases hk : k = a
              · subst hk; simp [Multiset.count_cons_self]; ring
              · simp [Multiset.count_cons_of_ne hk, hk]
            rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib]
            simp [ha, add_comm]
          · rw [Finset.sum_insert ha]
            have hat : a ∉ t := fun h => ha (Multiset.mem_toFinset.mpr h)
            simp only [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hat, zero_add,
              Nat.cast_one, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k ≠ a := fun h => ha (h ▸ hk)
            rw [Multiset.count_cons_of_ne hne]
      rw [hms_sum]
      have hsub_sum : (∑ k ∈ p.parts.toFinset, (p.parts.count k : ℝ) * (Real.log (k : ℝ)) ^ r.val) =
          ∑ k ∈ A, (p.parts.count k : ℝ) * (Real.log (k : ℝ)) ^ r.val := by
        refine Finset.sum_subset hsub fun k _ hk => ?_
        have hk0 : k ∉ p.parts := fun h => hk (Multiset.mem_toFinset.mpr h)
        simp [Multiset.count_eq_zero.mpr hk0]
      rw [hsub_sum, ← Finset.sum_coe_sort A]
      rw [← Equiv.sum_comp eA]
      refine Finset.sum_congr rfl fun a _ => by simp [v, mul_comm]
    have hr_le : r.val ≤ 2 * ℓ := le_trans (Nat.le_of_lt r.isLt) hA_card
    have hpx := hlink_pow p₁ f₁ hparts₁ Finset.subset_union_left
    have hpy := hlink_pow p₂ f₂ hparts₂ Finset.subset_union_right
    have heq := hpow r.val hr_le
    rw [hpx, hpy] at heq
    have hsub0 : (∑ a : Fin m, (v a) ^ r.val * (p₁.parts.count (eA a : ℕ) : ℝ)) -
        (∑ a : Fin m, (v a) ^ r.val * (p₂.parts.count (eA a : ℕ) : ℝ)) = 0 := sub_eq_zero.mpr heq
    rw [← Finset.sum_sub_distrib] at hsub0
    convert hsub0 using 1
    refine Finset.sum_congr rfl fun a _ => by simp only [c]; ring
  have hdet_ne : (Matrix.transpose (Matrix.vandermonde v)).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hv_inj
  have hc0 : c = 0 := by
    have hunit : IsUnit (Matrix.transpose (Matrix.vandermonde v)).det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinj := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr hunit)
    exact hinj (by simpa using hmulVec)
  apply Nat.Partition.ext
  ext k
  by_cases hk : k ∈ A
  · set a := eA.symm ⟨k, hk⟩
    have hca := congrFun hc0 a
    simp only [c, Pi.zero_apply] at hca
    have ha_eq : (eA a : ℕ) = k := congrArg Subtype.val (Equiv.apply_symm_apply eA ⟨k, hk⟩)
    rw [ha_eq] at hca
    have hreal : (p₁.parts.count k : ℝ) = (p₂.parts.count k : ℝ) := sub_eq_zero.mp hca
    exact Nat.cast_injective hreal
  · have hk1 : k ∉ p₁.parts := fun h => hk (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have hk2 : k ∉ p₂.parts := fun h => hk (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    rw [Multiset.count_eq_zero.mpr hk1, Multiset.count_eq_zero.mpr hk2]

/-! ### Part 2: Small-n enumeration helpers & witnesses for `21 ≤ n ≤ 76` -/

/-- For `n ≤ 78`, any odd partition of `n` of length `≥ 27` must have at least two `1`s. -/
lemma count_one_ge_two_of_card_ge_27 {n : ℕ} (hn : n ≤ 78) {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) (hcard : 27 ≤ p.parts.card) : 2 ≤ p.parts.count 1 := by
  by_contra hlt
  push Not at hlt
  have hall_odd : ∀ x ∈ p.parts, Odd x := fun x hx =>
    Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp).2 x hx)
  -- Every part ≠ 1 is ≥ 3
  have hsplit : p.parts = Multiset.replicate (p.parts.count 1) 1 + p.parts.filter (· ≠ 1) := by
    ext x
    by_cases hx : x = 1
    · subst hx; simp
    · simp [Multiset.count_replicate, Ne.symm hx, Multiset.count_filter_of_pos (p := (· ≠ 1)) hx]
  have hge3 : ∀ x ∈ p.parts.filter (· ≠ 1), 3 ≤ x := by
    intro x hx
    have hmem := (Multiset.mem_filter.mp hx).1
    have hne1 := (Multiset.mem_filter.mp hx).2
    have hpos := p.parts_pos hmem
    rcases hall_odd x hmem with ⟨k, hk⟩
    omega
  have hsum_ge : 3 * (p.parts.filter (· ≠ 1)).card ≤ (p.parts.filter (· ≠ 1)).sum := by
    have hgen : ∀ s : Multiset ℕ, (∀ x ∈ s, 3 ≤ x) → 3 * s.card ≤ s.sum := by
      intro s hs
      induction s using Multiset.induction with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.card_cons, Multiset.sum_cons]
        have ha := hs a (Multiset.mem_cons_self a t)
        have ht := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
        omega
    exact hgen _ hge3
  have hcard_split := congrArg Multiset.card hsplit
  have hsum_split := congrArg Multiset.sum hsplit
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate,
    smul_eq_mul, mul_one, p.parts_sum] at hcard_split hsum_split
  omega

/-- Cardinality of `pre 3 p` determines `p.parts.card` for `3 ≤ p.parts.card`. -/
lemma card_eq_of_pre_three_eq {n : ℕ} {p₁ p₂ : Nat.Partition n}
    (h1 : 3 ≤ p₁.parts.card) (h2 : 3 ≤ p₂.parts.card) (hpre : pre 3 p₁ = pre 3 p₂) :
    p₁.parts.card = p₂.parts.card := by
  have hc := congrArg Multiset.card hpre
  simp only [pre, Multiset.card_map, Multiset.card_powersetCard] at hc
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := choose_strictMono_of_le (by omega) h1 hlt; omega
  · have := choose_strictMono_of_le (by omega) h2 hgt; omega

/-- Odd partitions of `n` of length 1 or 2. -/
lemma card_odds_len_le_two {n : ℕ} (hn : 3 ≤ n) :
    #((Nat.Partition.odds n).filter (fun p => p.parts.card ≤ 2)) =
      if Odd n then 1 else (n / 2 + 1) / 2 := by
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    -- Only {n} has length ≤ 2 (length 2 sum of two odd numbers is even!)
    let p0 : Nat.Partition n :=
      { parts := n ::ₘ 0, parts_pos := by intro x hx; simp at hx; omega, parts_sum := by simp }
    have heq : (Nat.Partition.odds n).filter (fun p => p.parts.card ≤ 2) = {p0} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hpO, hlen⟩
        have hall_odd : ∀ x ∈ p.parts, Odd x := fun x hx =>
          Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hpO).2 x hx)
        have hne0 : p.parts.card ≠ 0 := by
          intro h0; have := p.parts_sum; rw [Multiset.card_eq_zero.mp h0] at this; simp at this; omega
        have h12 : p.parts.card = 1 ∨ p.parts.card = 2 := by omega
        rcases h12 with hc | hc
        · rcases Multiset.card_eq_one.mp hc with ⟨x, hx⟩
          have hxn : x = n := by have := p.parts_sum; simp [hx] at this; exact this
          apply Nat.Partition.ext; simp [p0, hx, hxn]
        · rcases Multiset.card_eq_two.mp hc with ⟨x, y, hxy⟩
          have hxy' : p.parts = x ::ₘ y ::ₘ 0 := by simpa using hxy
          have hxO := hall_odd x (by rw [hxy']; exact Multiset.mem_cons_self _ _)
          have hyO := hall_odd y (by rw [hxy']; simp)
          have hsum : x + y = n := by have := p.parts_sum; simp [hxy'] at this; exact this
          have hev : Even n := by rw [← hsum]; exact hxO.add_odd hyO
          exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
      · rintro rfl
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, by simp [p0]⟩
        simp only [p0, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        subst hx; exact Nat.not_even_iff_odd.mpr hodd
    rw [heq]; simp
  · simp only [hodd, ↓reduceIte]
    have hev : Even n := Nat.even_or_odd n |>.resolve_right hodd
    -- Bijection with j ∈ range ((n / 2 + 1) / 2) ↦ {2*j + 1, n - (2*j + 1)}
    let K := (n / 2 + 1) / 2
    let g : ℕ → Nat.Partition n := fun j =>
      if h : 2 * j + 1 < n then
        { parts := (2 * j + 1) ::ₘ (n - (2 * j + 1)) ::ₘ 0
          parts_pos := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega
          parts_sum := by simp; omega }
      else
        { parts := Multiset.replicate n 1
          parts_pos := by intro x hx; rw [Multiset.eq_of_mem_replicate hx]; omega
          parts_sum := by simp }
    have heq : (Nat.Partition.odds n).filter (fun p => p.parts.card ≤ 2) = (Finset.range K).image g := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hpO, hlen⟩
        have hall_odd : ∀ x ∈ p.parts, Odd x := fun x hx =>
          Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hpO).2 x hx)
        have hne0 : p.parts.card ≠ 0 := by
          intro h0; have := p.parts_sum; rw [Multiset.card_eq_zero.mp h0] at this; simp at this; omega
        have hc2 : p.parts.card = 2 := by
          by_contra hne2
          have hc1 : p.parts.card = 1 := by omega
          rcases Multiset.card_eq_one.mp hc1 with ⟨x, hx⟩
          have hxn : x = n := by have := p.parts_sum; simp [hx] at this; exact this
          have := hall_odd n (by rw [hx, hxn]; simp)
          exact hodd this
        rcases Multiset.card_eq_two.mp hc2 with ⟨x, y, hxy⟩
        have hxy' : p.parts = x ::ₘ y ::ₘ 0 := by simpa using hxy
        have hxO := hall_odd x (by rw [hxy']; exact Multiset.mem_cons_self _ _)
        have hyO := hall_odd y (by rw [hxy']; simp)
        have hsum : x + y = n := by have := p.parts_sum; simp [hxy'] at this; exact this
        rcases le_total x y with hle | hle
        · rcases hxO with ⟨j, rfl⟩
          have hj_lt : j < K := by rcases hev with ⟨m, rfl⟩; omega
          have hj_n : 2 * j + 1 < n := by rcases hev with ⟨m, rfl⟩; omega
          refine ⟨j, hj_lt, ?_⟩
          apply Nat.Partition.ext
          dsimp only [g]
          rw [dite_eq_left_of_eq_true (eq_true hj_n)]
          dsimp only
          rw [hxy']
          have : n - (2 * j + 1) = y := by omega
          rw [this]
        · rcases hyO with ⟨j, rfl⟩
          have hj_lt : j < K := by rcases hev with ⟨m, rfl⟩; omega
          have hj_n : 2 * j + 1 < n := by rcases hev with ⟨m, rfl⟩; omega
          refine ⟨j, hj_lt, ?_⟩
          apply Nat.Partition.ext
          dsimp only [g]
          rw [dite_eq_left_of_eq_true (eq_true hj_n)]
          dsimp only
          rw [hxy', Multiset.cons_swap]
          have : n - (2 * j + 1) = x := by omega
          rw [this]
      · rintro ⟨j, hj, rfl⟩
        have hj_lt : 2 * j + 1 < n := by rcases hev with ⟨m, rfl⟩; omega
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true hj_lt)]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, by simp⟩
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
        · rcases hev with ⟨m, rfl⟩
          exact Nat.not_even_iff_odd.mpr ⟨m - j - 1, by omega⟩
    rw [heq, Finset.card_image_of_injOn]
    · simp [K]
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have h1 : 2 * j₁ + 1 < n := by rcases hev with ⟨m, rfl⟩; omega
      have h2 : 2 * j₂ + 1 < n := by rcases hev with ⟨m, rfl⟩; omega
      have hparts := congrArg Nat.Partition.parts hEq
      dsimp only [g] at hparts
      simp only [h1, h2, ↓reduceDIte] at hparts
      have hmem : 2 * j₁ + 1 ∈ ((2 * j₂ + 1) ::ₘ (n - (2 * j₂ + 1)) ::ₘ 0 : Multiset ℕ) := by
        rw [← hparts]; exact Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with h | h
      · omega
      · rcases hev with ⟨m, rfl⟩; omega

/-- Odd partitions of `n` of length `≥ 3` always leave `0` available in `oddCount 3 n`
(because at least one odd partition of length ≤ 2 exists for every `n ≥ 3`), and `0` never
equals `pre 3 p` for `3 ≤ p.parts.card`. -/
lemma oddCount_ge_one_add_card_image {n : ℕ} (hn : 3 ≤ n) (S : Finset (Nat.Partition n))
    (hS_odd : S ⊆ Nat.Partition.odds n) (hS_len : ∀ p ∈ S, 3 ≤ p.parts.card) :
    1 + #(S.image (pre 3)) ≤ oddCount 3 n := by
  let Oset : Set (Multiset ℕ) := {m | (∃ p : Nat.Partition n, pre 3 p = m) ∧ ∀ x ∈ m, Odd x}
  have hO_fin : Oset.Finite :=
    (Set.finite_range (pre 3 (n := n))).subset (fun m hm => ⟨hm.1.choose, hm.1.choose_spec⟩)
  have h0_mem : (0 : Multiset ℕ) ∈ Oset := by
    refine ⟨?_, by simp⟩
    by_cases hodd : Odd n
    · refine ⟨{ parts := n ::ₘ 0, parts_pos := by intro x hx; simp at hx; omega,
                parts_sum := by simp }, ?_⟩
      simp [pre]
    · refine ⟨{ parts := 1 ::ₘ (n - 1) ::ₘ 0,
                parts_pos := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega,
                parts_sum := by simp; omega }, ?_⟩
      simp [pre]
  have h0_not : (0 : Multiset ℕ) ∉ S.image (pre 3) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨p, hp, h0⟩
    have hc := congrArg Multiset.card h0
    simp only [pre, Multiset.card_map, Multiset.card_powersetCard, Multiset.card_zero] at hc
    have hpos := Nat.choose_pos (hS_len p hp)
    omega
  let T : Finset (Multiset ℕ) := insert (0 : Multiset ℕ) (S.image (pre 3))
  have hsub : (T : Set (Multiset ℕ)) ⊆ Oset := by
    intro m hm
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | hm'
    · exact h0_mem
    · rcases Finset.mem_image.mp hm' with ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, pre_three_odd_of_odds (hS_odd hp)⟩
  calc 1 + #(S.image (pre 3))
      = #T := by
          dsimp only [T]
          rw [Finset.card_insert_of_notMem h0_not, Nat.add_comm]
    _ = (T : Set (Multiset ℕ)).ncard := (Set.ncard_coe_finset T).symm
    _ ≤ Oset.ncard := Set.ncard_le_ncard hsub hO_fin
    _ = oddCount 3 n := rfl

/-- Partition-by-length lower bound: if `S_good` is `odds n` with length ≥ 3 excluding `(ℓ = 3, m₁ ≤ 1)`
and `(ℓ = 6, m₁ ≤ 1)`, then `pre 3` is injective on `S_good` for all `n ≤ 78`. -/
def O_good (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter fun p =>
    3 ≤ p.parts.card ∧ ¬ (p.parts.card = 3 ∧ p.parts.count 1 ≤ 1) ∧
    ¬ (p.parts.card = 6 ∧ p.parts.count 1 ≤ 1)

theorem pre_three_injOn_O_good {n : ℕ} (hn : n ≤ 78) :
    Set.InjOn (pre 3 (n := n)) (O_good n : Set (Nat.Partition n)) := by
  intro p₁ hp₁ p₂ hp₂ hpre
  rcases Finset.mem_filter.mp hp₁ with ⟨hp₁O, hlen₁, hno3₁, hno6₁⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂O, hlen₂, hno3₂, hno6₂⟩
  have hcard_eq : p₁.parts.card = p₂.parts.card := card_eq_of_pre_three_eq hlen₁ hlen₂ hpre
  set ℓ := p₁.parts.card
  by_cases h3 : ℓ = 3
  · have h1₁ : 2 ≤ p₁.parts.count 1 := by omega
    have h1₂ : 2 ≤ p₂.parts.count 1 := by omega
    exact pre_three_inj_of_two_ones h1₁ h1₂ hpre
  · by_cases h6 : ℓ = 6
    · have h1₁ : 2 ≤ p₁.parts.count 1 := by omega
      have h1₂ : 2 ≤ p₂.parts.count 1 := by omega
      exact pre_three_inj_of_two_ones h1₁ h1₂ hpre
    · by_cases h26 : ℓ ≤ 26
      · exact pre_three_inj_of_len (by omega) h26 h6 rfl hcard_eq.symm hpre
      · have h1₁ := count_one_ge_two_of_card_ge_27 hn hp₁O (by omega)
        have h1₂ := count_one_ge_two_of_card_ge_27 hn hp₂O (by omega)
        exact pre_three_inj_of_two_ones h1₁ h1₂ hpre

/-! ### Part 3: Computational counts for `ℓ = 3` and `ℓ = 6` odd partitions (pure kernel `decide`) -/

/-- Generate all sorted lists of `k` odd parts `≥ minP` summing to `n`. -/
def oddPartsList : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | k + 1, n, minP =>
    (List.range (n / (k + 1) + 1)).flatMap fun p =>
      if p ≥ minP && p % 2 == 1 && p ≤ n then
        (oddPartsList k (n - p) p).map (p :: ·)
      else []

lemma list_sum_ge_mul_length {l : List ℕ} {p : ℕ} (h : ∀ y ∈ l, p ≤ y) : p * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun y hy => h y (List.mem_cons_of_mem a hy)
    omega

lemma oddPartsList_mem_iff : ∀ k n minP (l : List ℕ),
    l ∈ oddPartsList k n minP ↔
      l.length = k ∧ l.sum = n ∧ l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, minP ≤ x ∧ Odd x := by
  intro k
  induction k with
  | zero =>
    intro n minP l
    cases n with
    | zero =>
      simp only [oddPartsList, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ n' =>
      simp only [oddPartsList, List.not_mem_nil, false_iff]
      rintro ⟨hlen, hsum, _, _⟩
      have := List.eq_nil_of_length_eq_zero hlen
      subst this; simp at hsum
  | succ k ih =>
    intro n minP l
    simp only [oddPartsList, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨p, hp_lt, hmem⟩
      split_ifs at hmem with hcond
      · rcases List.mem_map.mp hmem with ⟨rest, hrest, rfl⟩
        rcases (ih (n - p) p rest).mp hrest with ⟨hlen, hsum, hpw, hall⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hp_min, hp_odd⟩, hp_le⟩
        refine ⟨by simp [hlen], by simp [hsum]; omega, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨fun y hy => (hall y hy).1, hpw⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hp_min, Nat.odd_iff.mpr hp_odd⟩
          · exact ⟨le_trans hp_min (hall x hx').1, (hall x hx').2⟩
      · simp at hmem
    · rintro ⟨hlen, hsum, hpw, hall⟩
      cases l with
      | nil => simp at hlen
      | cons p rest =>
        simp only [List.length_cons, List.sum_cons, List.pairwise_cons, List.mem_cons,
          forall_eq_or_imp] at hlen hsum hpw hall
        have hsum_ge : p * rest.length ≤ rest.sum := list_sum_ge_mul_length hpw.1
        have hp_div : p ≤ n / (k + 1) := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
          have hlen' : rest.length = k := by omega
          rw [hlen'] at hsum_ge
          nlinarith
        refine ⟨p, by omega, ?_⟩
        have hcond : (p ≥ minP && p % 2 == 1 && p ≤ n) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨hall.1.1, Nat.odd_iff.mp hall.1.2⟩, by omega⟩
        simp only [hcond, ↓reduceIte, List.mem_map]
        refine ⟨rest, (ih (n - p) p rest).mpr ⟨by omega, by omega, hpw.2, fun y hy =>
          ⟨hpw.1 y hy, (hall.2 y hy).2⟩⟩, rfl⟩

/-- Computable `@[expose]` insertion sort on `List ℕ` (so kernel `decide` reduces cleanly). -/
def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (sortNat xs)

lemma insNat_perm (x : ℕ) : ∀ l : List ℕ, (insNat x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insNat
    split_ifs
    · exact List.Perm.refl _
    · exact ((insNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

lemma sortNat_perm : ∀ l : List ℕ, (sortNat l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insNat_perm x (sortNat xs)).trans ((sortNat_perm xs).cons x)

lemma insNat_sorted (x : ℕ) : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (insNat x l).Pairwise (· ≤ ·)
  | [], _ => by simp [insNat]
  | y :: ys, h => by
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold insNat
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact le_trans hxy (hy z hz'), List.pairwise_cons.mpr ⟨hy, hys⟩⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insNat_sorted x hys⟩
      have hmem : z ∈ x :: ys := (insNat_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hz'
      · omega
      · exact hy z hz'

lemma sortNat_sorted : ∀ l : List ℕ, (sortNat l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insNat_sorted x (sortNat_sorted xs)

/-- Computable `@[expose]` deduplication on `List ℕ`. -/
def dedupNat : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if x ∈ rest then rest else x :: rest

lemma mem_dedupNat (x : ℕ) : ∀ l : List ℕ, x ∈ dedupNat l ↔ x ∈ l
  | [] => by simp [dedupNat]
  | y :: ys => by
    unfold dedupNat
    dsimp only
    split_ifs with hy
    · rw [mem_dedupNat x ys]
      constructor
      · exact List.mem_cons_of_mem y
      · intro h; rcases List.mem_cons.mp h with rfl | h'
        · exact (mem_dedupNat x ys).mp hy
        · exact h'
    · simp only [List.mem_cons, mem_dedupNat x ys]

lemma nodup_dedupNat : ∀ l : List ℕ, (dedupNat l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedupNat
    dsimp only
    split_ifs with hx
    · exact nodup_dedupNat xs
    · exact List.nodup_cons.mpr ⟨hx, nodup_dedupNat xs⟩

/-- Symmetric polynomial-hash fingerprint of a `Multiset ℕ` (invariant under permutations). -/
def hashTerm (x : ℕ) : ℕ := (x * 1000003 + x * x * 17) % 1000000007

def symHash (m : Multiset ℕ) : ℕ := (m.map hashTerm).sum

/-- Fast symmetric hash of `pre 3` on a list of length 6 (zero sorting, scalar `ℕ` key!). -/
def symHash6 (l : List ℕ) : ℕ :=
  match l with
  | [a, b, c, d, e, f] =>
    hashTerm (a*b*c) + hashTerm (a*b*d) + hashTerm (a*b*e) + hashTerm (a*b*f) +
    hashTerm (a*c*d) + hashTerm (a*c*e) + hashTerm (a*c*f) + hashTerm (a*d*e) +
    hashTerm (a*d*f) + hashTerm (a*e*f) + hashTerm (b*c*d) + hashTerm (b*c*e) +
    hashTerm (b*c*f) + hashTerm (b*d*e) + hashTerm (b*d*f) + hashTerm (b*e*f) +
    hashTerm (c*d*e) + hashTerm (c*d*f) + hashTerm (c*e*f) + hashTerm (d*e*f)
  | _ => 0

lemma symHash6_eq_symHash {n : ℕ} (p : Nat.Partition n) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) (hlen : l.length = 6) :
    symHash6 l = symHash (pre 3 p) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  unfold symHash6 symHash pre
  rw [← hl]
  simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.powersetCard_cons,
    powersetCard_zero_left', powersetCard_succ_zero', Multiset.map_zero,
    Multiset.map_singleton, Multiset.map_add, Multiset.prod_cons, Multiset.prod_zero,
    mul_one, zero_add, add_zero, ← mul_assoc, Multiset.sum_add, Multiset.sum_singleton]
  ac_rfl

/-- Structural merge of two `List ℕ` under `<`. -/
def mergeNat : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | fuel + 1, x :: xs, y :: ys =>
    if x < y then x :: mergeNat fuel xs (y :: ys)
    else y :: mergeNat fuel (x :: xs) ys

lemma mergeNat_perm : ∀ fuel a b, (mergeNat fuel a b).Perm (a ++ b)
  | 0, a, b => List.Perm.refl _
  | _ + 1, [], b => List.Perm.refl _
  | _ + 1, a, [] => by cases a <;> simp [mergeNat]
  | fuel + 1, x :: xs, y :: ys => by
    unfold mergeNat
    split_ifs
    · exact (mergeNat_perm fuel xs (y :: ys)).cons x
    · exact ((mergeNat_perm fuel (x :: xs) ys).cons y).trans
        (List.perm_middle.symm.trans (List.Perm.refl _))

/-- Structural merge-sort on `List ℕ` (O(N log N) scalar comparisons). -/
def msortNat : ℕ → List ℕ → List ℕ
  | 0, l => l
  | fuel + 1, l =>
    match l with
    | [] => []
    | [x] => [x]
    | _ =>
      let h := l.length / 2
      let a := msortNat fuel (l.take h)
      let b := msortNat fuel (l.drop h)
      mergeNat (a.length + b.length) a b

lemma msortNat_perm : ∀ fuel l, (msortNat fuel l).Perm l
  | 0, _ => List.Perm.refl _
  | fuel + 1, [] => List.Perm.refl _
  | fuel + 1, [x] => List.Perm.refl _
  | fuel + 1, x :: y :: rest => by
    let l := x :: y :: rest
    change (mergeNat ((msortNat fuel (l.take (l.length / 2))).length +
        (msortNat fuel (l.drop (l.length / 2))).length)
        (msortNat fuel (l.take (l.length / 2)))
        (msortNat fuel (l.drop (l.length / 2)))).Perm l
    have hm := mergeNat_perm
      ((msortNat fuel (l.take (l.length / 2))).length + (msortNat fuel (l.drop (l.length / 2))).length)
      (msortNat fuel (l.take (l.length / 2)))
      (msortNat fuel (l.drop (l.length / 2)))
    have hp := (msortNat_perm fuel (l.take (l.length / 2))).append (msortNat_perm fuel (l.drop (l.length / 2)))
    rw [List.take_append_drop] at hp
    exact hm.trans hp

/-- Tail-recursive / accumulator check that adjacent elements strictly increase (`<`). -/
def adjLtNatGo : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => if prev < x then adjLtNatGo x xs else false

def adjLtNat : List ℕ → Bool
  | [] => true
  | x :: xs => adjLtNatGo x xs

lemma pairwise_of_adjLtNatGo : ∀ prev l, adjLtNatGo prev l = true →
    (prev :: l).Pairwise (· < ·)
  | prev, [], _ => List.pairwise_singleton _ _
  | prev, x :: xs, h => by
    unfold adjLtNatGo at h
    split_ifs at h with hlt
    have htail := pairwise_of_adjLtNatGo x xs h
    refine List.pairwise_cons.mpr ⟨?_, htail⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hlt
    · exact Nat.lt_trans hlt ((List.pairwise_cons.mp htail).1 c hc')

lemma pairwise_of_adjLtNat : ∀ l : List ℕ, adjLtNat l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => pairwise_of_adjLtNatGo x xs h

lemma nodup_of_msortNat_adjLt {l : List ℕ} (h : adjLtNat (msortNat 9 l) = true) : l.Nodup := by
  have hpw := pairwise_of_adjLtNat (msortNat 9 l) h
  have hnd : (msortNat 9 l).Nodup := hpw.imp (fun {a b} hab => Nat.ne_of_lt hab)
  exact (msortNat_perm 9 l).nodup_iff.mp hnd

/-- Bucketed `symHash6` collision check modulo 17: max bucket size is 11 (shallow kernel depth!). -/
def len6Bucket (n r : ℕ) : Bool :=
  adjLtNat (msortNat 5 (((oddPartsList 6 n 1).map symHash6).filter fun h => h % 17 == r))

def len6NoCollision (n : ℕ) : Bool :=
  (List.range 17).all (len6Bucket n)

lemma nodup_of_buckets17 {l : List ℕ}
    (hb : ∀ r < 17, (l.filter fun h => h % 17 == r).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hxr : (x % 17) < 17 := Nat.mod_lt x (by omega)
    have hfx := hb (x % 17) hxr
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.nodup_cons,
      List.mem_filter] at hfx
    refine List.nodup_cons.mpr ⟨fun hx => hfx.1 ⟨hx, trivial⟩, ih fun r hr => ?_⟩
    have hfr := hb r hr
    simp only [List.filter_cons] at hfr
    split_ifs at hfr
    · exact (List.nodup_cons.mp hfr).2
    · exact hfr

lemma nodup_of_len6NoCollision {n : ℕ} (h : len6NoCollision n = true) :
    ((oddPartsList 6 n 1).map symHash6).Nodup := by
  refine nodup_of_buckets17 fun r hr => ?_
  have hr_mem : r ∈ List.range 17 := List.mem_range.mpr hr
  have hbr : len6Bucket n r = true := (List.all_eq_true.mp h) r hr_mem
  have hpw := pairwise_of_adjLtNat _ hbr
  have hnd : (msortNat 5 (((oddPartsList 6 n 1).map symHash6).filter fun h => h % 17 == r)).Nodup :=
    hpw.imp (fun {a b} hab => Nat.ne_of_lt hab)
  exact (msortNat_perm 5 _).nodup_iff.mp hnd

lemma len6NoCollision_22 : len6NoCollision 22 = true := by decide
lemma len6NoCollision_24 : len6NoCollision 24 = true := by decide
lemma len6NoCollision_26 : len6NoCollision 26 = true := by decide
lemma len6NoCollision_28 : len6NoCollision 28 = true := by decide
lemma len6NoCollision_30 : len6NoCollision 30 = true := by decide
lemma len6NoCollision_32 : len6NoCollision 32 = true := by decide
lemma len6NoCollision_34 : len6NoCollision 34 = true := by decide
lemma len6NoCollision_36 : len6NoCollision 36 = true := by decide
lemma len6NoCollision_38 : len6NoCollision 38 = true := by decide

lemma len6NoCollision_evens :
    [22, 24, 26, 28, 30, 32, 34, 36, 38].all len6NoCollision = true := by
  simp [len6NoCollision_22, len6NoCollision_24, len6NoCollision_26, len6NoCollision_28,
        len6NoCollision_30, len6NoCollision_32, len6NoCollision_34, len6NoCollision_36,
        len6NoCollision_38]

/-- Fast integer counter of sorted odd partitions of `n` of length `k` with parts `≥ minP`. -/
def countOddParts : ℕ → ℕ → ℕ → ℕ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | k + 1, n, minP =>
    (List.range (n / (k + 1) + 1)).foldl (fun acc p =>
      if p ≥ minP && p % 2 == 1 && p ≤ n then acc + countOddParts k (n - p) p else acc) 0

lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

lemma oddPartsList_length_eq_countOddParts : ∀ k n minP,
    (oddPartsList k n minP).length = countOddParts k n minP
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | k + 1, n, minP => by
    unfold oddPartsList countOddParts
    rw [List.length_flatMap]
    have hstep : (fun acc p => if p ≥ minP && p % 2 == 1 && p ≤ n then acc + countOddParts k (n - p) p else acc) =
        (fun acc p => acc + (if p ≥ minP && p % 2 == 1 && p ≤ n then countOddParts k (n - p) p else 0)) := by
      funext acc p; split_ifs <;> omega
    rw [hstep, foldl_add_eq_sum, zero_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    split_ifs
    · rw [List.length_map, oddPartsList_length_eq_countOddParts k (n - p) p]
    · rfl

/-- Fast integer upper bound for `countOddLen3M1Le1` and `countOddLen6M1Le1` (zero list allocation!). -/
def fastOddLenM1Le1 (k n : ℕ) : ℕ :=
  countOddParts k n 3 + (if 1 ≤ n ∧ 1 ≤ k then countOddParts (k - 1) (n - 1) 3 else 0)

lemma countOddLen_m1_le_fast (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((oddPartsList k n 1).filter fun l => l.count 1 ≤ 1).length ≤ fastOddLenM1Le1 k n := by
  -- Every l in LHS either has 1 ∉ l (so l ∈ oddPartsList k n 3) or l = 1 :: rest with rest ∈ oddPartsList (k-1) (n-1) 3
  set L := (oddPartsList k n 1).filter fun l => l.count 1 ≤ 1
  set L0 := oddPartsList k n 3
  set L1 := (oddPartsList (k - 1) (n - 1) 3).map (1 :: ·)
  have hL_nd : L.Nodup := by
    have hnd : ∀ k n minP, (oddPartsList k n minP).Nodup := by
      intro k
      induction k with
      | zero => intro n minP; cases n <;> simp [oddPartsList]
      | succ k ih =>
        intro n minP
        unfold oddPartsList
        rw [List.nodup_flatMap]
        refine ⟨fun p _ => ?_, ?_⟩
        · split_ifs
          · exact (ih (n - p) p).map (fun _ _ h => (List.cons.inj h).2)
          · exact List.nodup_nil
        · refine (List.nodup_range (n := n / (k + 1) + 1)).imp fun {p₁ p₂} hne => ?_
          change List.Disjoint _ _
          rw [List.disjoint_left]
          intro l hl1 hl2
          dsimp only at hl1 hl2
          split_ifs at hl1 <;> [rcases List.mem_map.mp hl1 with ⟨_, _, rfl⟩; simp at hl1]
          split_ifs at hl2 <;> [rcases List.mem_map.mp hl2 with ⟨_, _, hEq⟩; simp at hl2]
          exact hne (List.cons.inj hEq).1.symm
    exact (hnd k n 1).filter _
  have hsub : L.toFinset ⊆ L0.toFinset ∪ L1.toFinset := by
    intro l hl
    rcases List.mem_filter.mp (List.mem_toFinset.mp hl) with ⟨hl_mem, hc1⟩
    rcases (oddPartsList_mem_iff k n 1 l).mp hl_mem with ⟨hlen, hsum, hpw, hall⟩
    simp only [decide_eq_true_eq] at hc1
    cases l with
    | nil => simp at hlen; omega
    | cons a rest =>
      simp only [List.length_cons, List.sum_cons, List.pairwise_cons, List.mem_cons,
        forall_eq_or_imp] at hlen hsum hpw hall
      by_cases ha1 : a = 1
      · subst ha1
        refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rest, ?_, rfl⟩))
        have h1not : 1 ∉ rest := by
          intro hmem
          have hpos : 1 ≤ rest.count 1 := List.count_pos_iff.mpr hmem
          simp only [List.count_cons_self] at hc1
          omega
        refine (oddPartsList_mem_iff (k - 1) (n - 1) 3 rest).mpr ⟨by omega, by omega, hpw.2, fun x hx => ?_⟩
        have hxne : x ≠ 1 := fun h => h1not (h ▸ hx)
        rcases (hall.2 x hx).2 with ⟨m, rfl⟩
        exact ⟨by omega, ⟨m, rfl⟩⟩
      · refine Finset.mem_union_left _ (List.mem_toFinset.mpr ((oddPartsList_mem_iff k n 3 (a :: rest)).mpr ?_))
        have ha3 : 3 ≤ a := by rcases hall.1.2 with ⟨m, rfl⟩; omega
        refine ⟨by simp [hlen], by simp [hsum], List.pairwise_cons.mpr hpw, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨ha3, hall.1.2⟩
        · exact ⟨le_trans ha3 (hpw.1 x hx'), (hall.2 x hx').2⟩
  calc L.length = #L.toFinset := (List.toFinset_card_of_nodup hL_nd).symm
    _ ≤ #(L0.toFinset ∪ L1.toFinset) := Finset.card_le_card hsub
    _ ≤ #L0.toFinset + #L1.toFinset := Finset.card_union_le _ _
    _ ≤ L0.length + L1.length := Nat.add_le_add (List.toFinset_card_le L0) (List.toFinset_card_le L1)
    _ = fastOddLenM1Le1 k n := by
        simp only [L0, L1, List.length_map, oddPartsList_length_eq_countOddParts,
          fastOddLenM1Le1, hk, hn, and_self, ↓reduceIte]

/-- Number of odd partitions of `n` of length 3 with `m₁ ≤ 1`, and length 6 with `m₁ ≤ 1`. -/
def countOddLen3M1Le1 (n : ℕ) : ℕ :=
  ((oddPartsList 3 n 1).filter fun l => l.count 1 ≤ 1).length

def countOddLen6M1Le1 (n : ℕ) : ℕ :=
  ((oddPartsList 6 n 1).filter fun l => l.count 1 ≤ 1).length

lemma countOddLen3M1Le1_le_fast {n : ℕ} (hn : 1 ≤ n) :
    countOddLen3M1Le1 n ≤ fastOddLenM1Le1 3 n := countOddLen_m1_le_fast 3 n (by omega) hn

lemma countOddLen6M1Le1_le_fast {n : ℕ} (hn : 1 ≤ n) :
    countOddLen6M1Le1 n ≤ fastOddLenM1Le1 6 n := countOddLen_m1_le_fast 6 n (by omega) hn

/-- Distinct products of length-3 odd partitions of `n` (for `n ∈ {21, 23, 25, 27, 29, 31}`). -/
def distinctOddLen3Prods (n : ℕ) : ℕ :=
  (dedupNat ((oddPartsList 3 n 1).map fun l => l.prod)).length

/-- Link `O_good n` cardinality to `q n` minus length ≤ 2 minus dropped `(ℓ=3, m₁≤1)` and `(ℓ=6, m₁≤1)`. -/
lemma card_filter_odds_len_le_count {n k : ℕ} :
    #((Nat.Partition.odds n).filter fun p => p.parts.card = k ∧ p.parts.count 1 ≤ 1) ≤
      ((oddPartsList k n 1).filter fun l => l.count 1 ≤ 1).length := by
  let S := (Nat.Partition.odds n).filter fun p => p.parts.card = k ∧ p.parts.count 1 ≤ 1
  let L := (oddPartsList k n 1).filter fun l => l.count 1 ≤ 1
  let toL : Nat.Partition n → List ℕ := fun p => p.parts.sort (· ≤ ·)
  have hmem : ∀ p ∈ S, toL p ∈ L := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpO, hcard, hc1⟩
    have hall_odd : ∀ x ∈ p.parts, Odd x := fun x hx =>
      Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hpO).2 x hx)
    refine List.mem_filter.mpr ⟨(oddPartsList_mem_iff k n 1 (toL p)).mpr ?_, ?_⟩
    · refine ⟨by simp [toL, hcard], ?_, Multiset.pairwise_sort _ _, ?_⟩
      · have hcoe : (toL p : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≤ ·)
        have hs := congrArg Multiset.sum hcoe
        simpa [p.parts_sum] using hs
      · intro x hx
        have hxp : x ∈ p.parts := (Multiset.mem_sort _).mp hx
        exact ⟨p.parts_pos hxp, hall_odd x hxp⟩
    · have : (toL p).count 1 = p.parts.count 1 := by
        have hcoe : (toL p : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≤ ·)
        rw [← hcoe]; exact (Multiset.coe_count 1 (toL p)).symm
      simp [this, hc1]
  have hinj : Set.InjOn toL (S : Set (Nat.Partition n)) := by
    intro p₁ _ p₂ _ hEq
    apply Nat.Partition.ext
    have h1 : (toL p₁ : Multiset ℕ) = p₁.parts := Multiset.sort_eq p₁.parts (· ≤ ·)
    have h2 : (toL p₂ : Multiset ℕ) = p₂.parts := Multiset.sort_eq p₂.parts (· ≤ ·)
    rw [← h1, ← h2, hEq]
  calc #S = #(S.image toL) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #L.toFinset := Finset.card_le_card fun l hl => by
        rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩
        exact List.mem_toFinset.mpr (hmem p hp)
    _ ≤ L.length := List.toFinset_card_le L

/-- For even `n ∈ {22, 24, ..., 38}`, `pre 3` is injective on ALL length-≥ 3 odd partitions of `n`! -/
lemma oddCount_ge_len_ge3_of_even_le38 {n : ℕ} (hn3 : 3 ≤ n) (hn78 : n ≤ 78)
    (heven : Even n) (hcol : len6NoCollision n = true) :
    1 + (q n - (n / 2 + 1) / 2) ≤ oddCount 3 n := by
  let S := (Nat.Partition.odds n).filter (fun p => 3 ≤ p.parts.card)
  have hS_inj : Set.InjOn (pre 3 (n := n)) (S : Set (Nat.Partition n)) := by
    intro p₁ hp₁ p₂ hp₂ hpre
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁O, hlen₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂O, hlen₂⟩
    have hcard_eq := card_eq_of_pre_three_eq hlen₁ hlen₂ hpre
    set ℓ := p₁.parts.card with hℓ_def
    have hne3 : ℓ ≠ 3 := by
      intro h3
      rcases Multiset.card_eq_three.mp h3 with ⟨a, b, c, habc⟩
      have hall := fun x hx => Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp₁O).2 x hx)
      have ha := hall a (by rw [habc]; simp)
      have hb := hall b (by rw [habc]; simp)
      have hc := hall c (by rw [habc]; simp)
      have hsum : a + b + c = n := by have := p₁.parts_sum; simp [habc] at this; omega
      have hodd : Odd n := by rw [← hsum]; exact (ha.add_odd hb).add_odd hc
      exact (Nat.not_even_iff_odd.mpr hodd) heven
    by_cases h6 : ℓ = 6
    · let l₁ := p₁.parts.sort (· ≤ ·)
      let l₂ := p₂.parts.sort (· ≤ ·)
      have hl₁_coe : (l₁ : Multiset ℕ) = p₁.parts := Multiset.sort_eq p₁.parts (· ≤ ·)
      have hl₂_coe : (l₂ : Multiset ℕ) = p₂.parts := Multiset.sort_eq p₂.parts (· ≤ ·)
      have hl₁_len : l₁.length = 6 := by rw [Multiset.length_sort, ← hℓ_def, h6]
      have hl₂_len : l₂.length = 6 := by rw [Multiset.length_sort, ← hcard_eq, h6]
      have hl₁_mem : l₁ ∈ oddPartsList 6 n 1 := (oddPartsList_mem_iff 6 n 1 l₁).mpr
        ⟨hl₁_len, by simpa [p₁.parts_sum] using congrArg Multiset.sum hl₁_coe,
         Multiset.pairwise_sort _ _, fun x hx =>
           ⟨p₁.parts_pos ((Multiset.mem_sort _).mp hx),
            Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp₁O).2 x ((Multiset.mem_sort _).mp hx))⟩⟩
      have hl₂_mem : l₂ ∈ oddPartsList 6 n 1 := (oddPartsList_mem_iff 6 n 1 l₂).mpr
        ⟨hl₂_len, by simpa [p₂.parts_sum] using congrArg Multiset.sum hl₂_coe,
         Multiset.pairwise_sort _ _, fun x hx =>
           ⟨p₂.parts_pos ((Multiset.mem_sort _).mp hx),
            Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp₂O).2 x ((Multiset.mem_sort _).mp hx))⟩⟩
      have hkey_eq : symHash6 l₁ = symHash6 l₂ := by
        rw [symHash6_eq_symHash p₁ l₁ hl₁_coe hl₁_len,
            symHash6_eq_symHash p₂ l₂ hl₂_coe hl₂_len, hpre]
      have hnd : ((oddPartsList 6 n 1).map symHash6).Nodup :=
        nodup_of_len6NoCollision hcol
      have hl_eq : l₁ = l₂ :=
        (List.nodup_map_iff_inj_on (List.Nodup.of_map symHash6 hnd)).mp hnd l₁ hl₁_mem l₂ hl₂_mem hkey_eq
      apply Nat.Partition.ext
      rw [← hl₁_coe, ← hl₂_coe, hl_eq]
    · by_cases h26 : ℓ ≤ 26
      · exact pre_three_inj_of_len (by omega) h26 h6 rfl hcard_eq.symm hpre
      · exact pre_three_inj_of_two_ones
          (count_one_ge_two_of_card_ge_27 hn78 hp₁O (by omega))
          (count_one_ge_two_of_card_ge_27 hn78 hp₂O (by omega)) hpre
  have hS_card : #S = q n - (n / 2 + 1) / 2 := by
    have hsplit : q n = #((Nat.Partition.odds n).filter (fun p => p.parts.card ≤ 2)) +
        #((Nat.Partition.odds n).filter (fun p => ¬ p.parts.card ≤ 2)) :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hle2 := card_odds_len_le_two hn3
    have hnotOdd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
    simp only [hnotOdd, ↓reduceIte] at hle2
    have hSeq : S = (Nat.Partition.odds n).filter (fun p => ¬ p.parts.card ≤ 2) := by
      ext p; simp only [S, Finset.mem_filter, Nat.not_le]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [← hSeq, hle2] at hsplit
    omega
  calc 1 + (q n - (n / 2 + 1) / 2) = 1 + #S := by rw [hS_card]
    _ = 1 + #(S.image (pre 3)) := by rw [Finset.card_image_of_injOn hS_inj]
    _ ≤ oddCount 3 n := oddCount_ge_one_add_card_image hn3 S (Finset.filter_subset _ _)
        (fun p hp => (Finset.mem_filter.mp hp).2)

/-- For odd `n ≤ 78`, lower bound `oddCount 3 n` using `O_good` plus distinct length-3 products! -/
lemma oddCount_ge_of_odd_le78 {n : ℕ} (hn3 : 3 ≤ n) (hn78 : n ≤ 78) (hodd : Odd n) :
    1 + (q n - 1 - countOddLen3M1Le1 n - 1) + distinctOddLen3Prods n ≤ oddCount 3 n := by
  let S4 := (Nat.Partition.odds n).filter (fun p => 4 ≤ p.parts.card)
  let S3 := (Nat.Partition.odds n).filter (fun p => p.parts.card = 3)
  have hS4_sub : S4 ⊆ O_good n := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpO, hlen⟩
    refine Finset.mem_filter.mpr ⟨hpO, by omega, by omega, ?_⟩
    rintro ⟨h6, _⟩
    obtain ⟨l, hl⟩ := Quotient.exists_rep p.parts
    have hlen_l : l.length = 6 := by simpa [← hl] using h6
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen_l
    have hall := fun x hx => Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hpO).2 x hx)
    have hsum : (a + b) + (c + d) + (e + f) = n := by
      have := p.parts_sum; rw [← hl] at this; simp at this; omega
    have hev : Even n := by
      rw [← hsum]
      have ha := hall a (by rw [← hl]; simp)
      have hb := hall b (by rw [← hl]; simp)
      have hc := hall c (by rw [← hl]; simp)
      have hd := hall d (by rw [← hl]; simp)
      have he := hall e (by rw [← hl]; simp)
      have hf := hall f (by rw [← hl]; simp)
      exact ((ha.add_odd hb).add (hc.add_odd hd)).add (he.add_odd hf)
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hS4_inj : Set.InjOn (pre 3 (n := n)) (S4 : Set (Nat.Partition n)) :=
    (pre_three_injOn_O_good hn78).mono hS4_sub
  have hdisj : Disjoint (S3.image (pre 3)) (S4.image (pre 3)) := by
    rw [Finset.disjoint_left]
    intro m hm3 hm4
    rcases Finset.mem_image.mp hm3 with ⟨p₃, hp₃, rfl⟩
    rcases Finset.mem_image.mp hm4 with ⟨p₄, hp₄, hEq⟩
    have hc := congrArg Multiset.card hEq
    simp only [pre, Multiset.card_map, Multiset.card_powersetCard,
      (Finset.mem_filter.mp hp₃).2] at hc
    have h4 : 4 ≤ p₄.parts.card := (Finset.mem_filter.mp hp₄).2
    have hlt := choose_strictMono_of_le (by omega : 1 ≤ 3) (by omega : 3 ≤ 3) (by omega : 3 < p₄.parts.card)
    omega
  have hS3_img : distinctOddLen3Prods n ≤ #(S3.image (pre 3)) := by
    let prods := dedupNat ((oddPartsList 3 n 1).map fun l => l.prod)
    have hsub : prods.toFinset.image (fun v => (v ::ₘ 0 : Multiset ℕ)) ⊆ S3.image (pre 3) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
      have hv' := (mem_dedupNat v _).mp (List.mem_toFinset.mp hv)
      rcases List.mem_map.mp hv' with ⟨l, hl, rfl⟩
      rcases (oddPartsList_mem_iff 3 n 1 l).mp hl with ⟨hlen, hsum, _, hall⟩
      let p : Nat.Partition n :=
        { parts := (l : Multiset ℕ)
          parts_pos := by intro x hx; exact (hall x (Multiset.mem_coe.mp hx)).1
          parts_sum := by simpa using hsum }
      have hpS3 : p ∈ S3 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx =>
          Nat.not_even_iff_odd.mpr (hall x (Multiset.mem_coe.mp hx)).2⟩, ?_⟩
        dsimp only [p]
        simpa using hlen
      refine Finset.mem_image.mpr ⟨p, hpS3, ?_⟩
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
      dsimp only [p, pre]
      simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.powersetCard_cons,
        powersetCard_zero_left', powersetCard_succ_zero', Multiset.map_zero,
        Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_zero, mul_one, zero_add, add_zero, List.prod_cons, List.prod_nil]
      rfl
    calc distinctOddLen3Prods n = prods.length := rfl
      _ = #prods.toFinset := (List.toFinset_card_of_nodup (nodup_dedupNat _)).symm
      _ = #(prods.toFinset.image fun v => (v ::ₘ 0 : Multiset ℕ)) := by
          rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      _ ≤ #(S3.image (pre 3)) := Finset.card_le_card hsub
  have hS3_le : #S3 ≤ countOddLen3M1Le1 n + 1 := by
    have hsp : #S3 = #(S3.filter fun p => p.parts.count 1 ≤ 1) +
        #(S3.filter fun p => ¬ p.parts.count 1 ≤ 1) :=
      (Finset.card_filter_add_card_filter_not _).symm
    have h1 : #(S3.filter fun p => p.parts.count 1 ≤ 1) ≤ countOddLen3M1Le1 n := by
      have heq : S3.filter (fun p => p.parts.count 1 ≤ 1) =
          (Nat.Partition.odds n).filter (fun p => p.parts.card = 3 ∧ p.parts.count 1 ≤ 1) := by
        ext p; simp [S3, and_assoc]
      rw [heq]; exact card_filter_odds_len_le_count
    have h2 : #(S3.filter fun p => ¬ p.parts.count 1 ≤ 1) ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      rcases Finset.mem_filter.mp hp₁ with ⟨hp₁3, hm₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂3, hm₂⟩
      have hc1₁ : 2 ≤ p₁.parts.count 1 := by omega
      have hc1₂ : 2 ≤ p₂.parts.count 1 := by omega
      have hlen₁ : p₁.parts.card = 3 := (Finset.mem_filter.mp hp₁3).2
      have hlen₂ : p₂.parts.card = 3 := (Finset.mem_filter.mp hp₂3).2
      have hrep₁ : Multiset.replicate 2 1 ≤ p₁.parts := Multiset.le_count_iff_replicate_le.mp hc1₁
      have hrep₂ : Multiset.replicate 2 1 ≤ p₂.parts := Multiset.le_count_iff_replicate_le.mp hc1₂
      have hs₁ := add_tsub_cancel_of_le hrep₁
      have hs₂ := add_tsub_cancel_of_le hrep₂
      have hrc₁ : (p₁.parts - Multiset.replicate 2 1).card = 1 := by
        have h := congrArg Multiset.card hs₁
        rw [Multiset.card_add, Multiset.card_replicate, hlen₁] at h
        omega
      have hrc₂ : (p₂.parts - Multiset.replicate 2 1).card = 1 := by
        have h := congrArg Multiset.card hs₂
        rw [Multiset.card_add, Multiset.card_replicate, hlen₂] at h
        omega
      rcases Multiset.card_eq_one.mp hrc₁ with ⟨a, ha⟩
      rcases Multiset.card_eq_one.mp hrc₂ with ⟨b, hb⟩
      have ha_eq : a = n - 2 := by
        have h := congrArg Multiset.sum hs₁
        rw [Multiset.sum_add, Multiset.sum_replicate, ha, p₁.parts_sum] at h
        simp at h; omega
      have hb_eq : b = n - 2 := by
        have h := congrArg Multiset.sum hs₂
        rw [Multiset.sum_add, Multiset.sum_replicate, hb, p₂.parts_sum] at h
        simp at h; omega
      apply Nat.Partition.ext
      rw [← hs₁, ← hs₂, ha, hb, ha_eq, hb_eq]
    omega
  have hS4_ge : q n - 1 - countOddLen3M1Le1 n - 1 ≤ #S4 := by
    have hsplit1 : q n = #((Nat.Partition.odds n).filter (fun p => p.parts.card ≤ 2)) +
        #((Nat.Partition.odds n).filter (fun p => ¬ p.parts.card ≤ 2)) :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hle2 := card_odds_len_le_two hn3
    simp only [hodd, ↓reduceIte] at hle2
    have hsplit2 : #((Nat.Partition.odds n).filter (fun p => ¬ p.parts.card ≤ 2)) = #S3 + #S4 := by
      have hunion : (Nat.Partition.odds n).filter (fun p => ¬ p.parts.card ≤ 2) = S3 ∪ S4 := by
        ext p
        simp only [S3, S4, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hO, hgt⟩
          by_cases h3 : p.parts.card = 3
          · exact Or.inl ⟨hO, h3⟩
          · exact Or.inr ⟨hO, by omega⟩
        · rintro (⟨hO, h3⟩ | ⟨hO, h4⟩) <;> exact ⟨hO, by omega⟩
      have hd : Disjoint S3 S4 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hunion, Finset.card_union_of_disjoint hd]
    rw [hle2, hsplit2] at hsplit1
    omega
  have htot := oddCount_ge_one_add_card_image hn3 (S3 ∪ S4)
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (fun p hp => by rcases Finset.mem_union.mp hp with h | h <;>
      [have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h).2] <;> omega)
  rw [Finset.image_union, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hS4_inj] at htot
  omega

/-- For even `40 ≤ n ≤ 76`, `O_good n` already beats `distinctCount 3 n`! -/
lemma oddCount_ge_of_even_le78 {n : ℕ} (hn3 : 3 ≤ n) (hn78 : n ≤ 78) (heven : Even n) :
    1 + (q n - (n / 2 + 1) / 2 - countOddLen6M1Le1 n) ≤ oddCount 3 n := by
  have hS_inj := pre_three_injOn_O_good hn78
  have hcard : q n - (n / 2 + 1) / 2 - countOddLen6M1Le1 n ≤ #(O_good n) := by
    have hsplit1 : q n = #((Nat.Partition.odds n).filter (fun p => p.parts.card ≤ 2)) +
        #((Nat.Partition.odds n).filter (fun p => ¬ p.parts.card ≤ 2)) :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hle2 := card_odds_len_le_two hn3
    have hnotOdd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
    simp only [hnotOdd, ↓reduceIte] at hle2
    let Sge3 := (Nat.Partition.odds n).filter (fun p => ¬ p.parts.card ≤ 2)
    let S6bad := (Nat.Partition.odds n).filter (fun p => p.parts.card = 6 ∧ p.parts.count 1 ≤ 1)
    have hsub : Sge3 \ S6bad ⊆ O_good n := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hp3, hnot6⟩
      rcases Finset.mem_filter.mp hp3 with ⟨hpO, hlen⟩
      refine Finset.mem_filter.mpr ⟨hpO, by omega, ?_, fun h6 => hnot6 (Finset.mem_filter.mpr ⟨hpO, h6⟩)⟩
      rintro ⟨h3, _⟩
      rcases Multiset.card_eq_three.mp h3 with ⟨a, b, c, habc⟩
      have hall := fun x hx => Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hpO).2 x hx)
      have hsum : a + b + c = n := by have := p.parts_sum; simp [habc] at this; omega
      have hodd : Odd n := by
        rw [← hsum]
        exact ((hall a (by rw [habc]; simp)).add_odd (hall b (by rw [habc]; simp))).add_odd
          (hall c (by rw [habc]; simp))
      exact hnotOdd hodd
    have hle_diff : #Sge3 - #S6bad ≤ #(Sge3 \ S6bad) := by
      have h1 := Finset.card_sdiff_add_card_inter Sge3 S6bad
      have h2 : #(Sge3 ∩ S6bad) ≤ #S6bad := Finset.card_le_card Finset.inter_subset_right
      omega
    have hle6 : #S6bad ≤ countOddLen6M1Le1 n := card_filter_odds_len_le_count
    have hleO := Finset.card_le_card hsub
    have hq_eq : q n = (n / 2 + 1) / 2 + #Sge3 := by rw [← hle2]; exact hsplit1
    omega
  calc 1 + (q n - (n / 2 + 1) / 2 - countOddLen6M1Le1 n)
      ≤ 1 + #(O_good n) := Nat.add_le_add_left hcard 1
    _ = 1 + #((O_good n).image (pre 3)) := by rw [Finset.card_image_of_injOn hS_inj]
    _ ≤ oddCount 3 n := oddCount_ge_one_add_card_image hn3 (O_good n) (Finset.filter_subset _ _)
        (fun p hp => (Finset.mem_filter.mp hp).2.1)

/-! ### Part 4: Explicit bad `G_le1` witnesses for `n = 22` (1 witness) and `n = 24` (2 witnesses) -/

/-- Two distinct 3-submultisets of `p.parts` with equal product witness `¬ (pre 3 p).Nodup`. -/
lemma not_nodup_pre_of_two_triples {n : ℕ} {p : Nat.Partition n} {s₁ s₂ : Multiset ℕ}
    (hs₁_le : s₁ ≤ p.parts) (hs₂_le : s₂ ≤ p.parts)
    (hs₁_c : s₁.card = 3) (hs₂_c : s₂.card = 3)
    (hne : s₁ ≠ s₂) (hprod : s₁.prod = s₂.prod) : ¬ (pre 3 p).Nodup := by
  intro hnd
  have hm₁ : s₁ ∈ p.parts.powersetCard 3 := Multiset.mem_powersetCard.mpr ⟨hs₁_le, hs₁_c⟩
  have hm₂ : s₂ ∈ p.parts.powersetCard 3 := Multiset.mem_powersetCard.mpr ⟨hs₂_le, hs₂_c⟩
  have hpair : (s₁ ::ₘ s₂ ::ₘ 0) ≤ p.parts.powersetCard 3 := by
    refine (Multiset.le_iff_subset (by simp [hne])).mpr fun x hx => ?_
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hmap : (s₁.prod ::ₘ s₂.prod ::ₘ 0) ≤ pre 3 p := by
    simpa [pre] using Multiset.map_le_map (f := Multiset.prod) hpair
  have hcnt : 2 ≤ (pre 3 p).count s₁.prod := by
    have := Multiset.le_iff_count.mp hmap s₁.prod
    rw [← hprod] at this
    simpa using this
  have hle1 := Multiset.nodup_iff_count_le_one.mp hnd s₁.prod
  omega

private lemma not_inA_two : ¬ inA 2 := by
  intro h; have := h.2; norm_num [Nat.Prime.factorization_self Nat.prime_two] at this

private def w22 : Nat.Partition 22 :=
  { parts := 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 12 ::ₘ 0
    parts_pos := by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
    parts_sum := by simp only [Multiset.sum_cons, Multiset.sum_zero]; rfl }

private lemma distinctCount_le_G_le1_sub_one_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hndiv : ¬ 3 ∣ n)
    (w : Nat.Partition n) (hw_G : w ∈ G_le1 n) (hw_card : 3 ≤ w.parts.card)
    (hw_bad : ¬ (pre 3 w).Nodup) : distinctCount 3 n ≤ #(G_le1 n) - 1 := by
  have h := distinctCount_le_G_le1_sub hn {w}
    (by intro p hp; rcases Finset.mem_singleton.mp hp with rfl; exact hw_G)
    (by intro p hp; rcases Finset.mem_singleton.mp hp with rfl; exact hw_card)
    (by intro p hp; rcases Finset.mem_singleton.mp hp with rfl; exact hw_bad)
  rw [Finset.card_singleton] at h
  simp only [hndiv, ↓reduceIte, add_zero] at h
  exact h

lemma distinctCount_22_le : distinctCount 3 22 ≤ #(G_le1 22) - 1 := by
  have hw_nd : w22.parts.Nodup := by
    simp only [w22, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
      Multiset.nodup_zero, or_false, not_or]
    norm_num
  have hw_G : w22 ∈ G_le1 22 := by
    rw [G_le1, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nd⟩, ?_⟩
    have hsub : badPairs w22 ⊆ {1} := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ham, haA, h2am⟩
      have hmem : a ∈ (1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 12 ::ₘ 0 : Multiset ℕ) := Multiset.mem_toFinset.mp ham
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      simp only [w22, Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2am
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd haA not_inA_two
      · omega
      · omega
      · omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hw_bad : ¬ (pre 3 w22).Nodup := by
    refine not_nodup_pre_of_two_triples (s₁ := 1 ::ₘ 2 ::ₘ 12 ::ₘ 0) (s₂ := 2 ::ₘ 3 ::ₘ 4 ::ₘ 0)
      ?_ ?_ (by simp) (by simp) ?_ (by simp)
    · refine (Multiset.le_iff_subset (by
        simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
          Multiset.nodup_zero, or_false, not_or]; norm_num)).mpr fun x hx => ?_
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [w22]
    · refine (Multiset.le_iff_subset (by
        simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
          Multiset.nodup_zero, or_false, not_or]; norm_num)).mpr fun x hx => ?_
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [w22]
    · intro h
      have h1 : (1 : ℕ) ∈ (2 ::ₘ 3 ::ₘ 4 ::ₘ 0 : Multiset ℕ) := h ▸ (by simp)
      simp at h1
  have hw_card : 3 ≤ w22.parts.card := by
    simp only [w22, Multiset.card_cons, Multiset.card_zero]; omega
  exact distinctCount_le_G_le1_sub_one_of_not_dvd (by omega) (by omega) w22 hw_G hw_card hw_bad

lemma distinctCount_24_le : distinctCount 3 24 ≤ #(G_le1 24) - 2 + 4 := by
  let w₁ : Nat.Partition 24 :=
    { parts := 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 10 ::ₘ 0
      parts_pos := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
      parts_sum := by simp }
  let w₂ : Nat.Partition 24 :=
    { parts := 2 ::ₘ 3 ::ₘ 4 ::ₘ 6 ::ₘ 9 ::ₘ 0
      parts_pos := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
      parts_sum := by simp }
  have hw₁_nd : w₁.parts.Nodup := by
    simp only [w₁, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
      Multiset.nodup_zero, or_false, not_or]
    norm_num
  have hw₂_nd : w₂.parts.Nodup := by
    simp only [w₂, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
      Multiset.nodup_zero, or_false, not_or]
    norm_num
  have hw_ne : w₁ ≠ w₂ := by
    intro h
    have : 5 ∈ w₂.parts := h ▸ (by simp [w₁] : 5 ∈ w₁.parts)
    simp [w₂] at this
  have hnotA2 : ¬ inA 2 := by
    intro h; have := h.2; norm_num [Nat.Prime.factorization_self Nat.prime_two] at this
  have hw₁_G : w₁ ∈ G_le1 24 := by
    rw [G_le1, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_nd⟩, ?_⟩
    have hsub : badPairs w₁ ⊆ {5} := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ham, haA, h2am⟩
      have hmem : a ∈ (2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 10 ::ₘ 0 : Multiset ℕ) := Multiset.mem_toFinset.mp ham
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      simp only [w₁, Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2am
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact absurd haA hnotA2
      · omega
      · omega
      · simp
      · omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hw₂_G : w₂ ∈ G_le1 24 := by
    rw [G_le1, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂_nd⟩, ?_⟩
    have hsub : badPairs w₂ ⊆ {3} := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ham, haA, h2am⟩
      have hmem : a ∈ (2 ::ₘ 3 ::ₘ 4 ::ₘ 6 ::ₘ 9 ::ₘ 0 : Multiset ℕ) := Multiset.mem_toFinset.mp ham
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      simp only [w₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2am
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact absurd haA hnotA2
      · simp
      · omega
      · omega
      · omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hw₁_bad : ¬ (pre 3 w₁).Nodup := by
    refine not_nodup_pre_of_two_triples (s₁ := 2 ::ₘ 3 ::ₘ 10 ::ₘ 0) (s₂ := 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)
      ?_ ?_ (by simp) (by simp) ?_ (by simp)
    · refine (Multiset.le_iff_subset (by simp)).mpr fun x hx => ?_
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [w₁]
    · refine (Multiset.le_iff_subset (by simp)).mpr fun x hx => ?_
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [w₁]
    · intro h
      have h1 : (2 : ℕ) ∈ (3 ::ₘ 4 ::ₘ 5 ::ₘ 0 : Multiset ℕ) := h ▸ (by simp)
      simp at h1
  have hw₂_bad : ¬ (pre 3 w₂).Nodup := by
    refine not_nodup_pre_of_two_triples (s₁ := 2 ::ₘ 4 ::ₘ 9 ::ₘ 0) (s₂ := 3 ::ₘ 4 ::ₘ 6 ::ₘ 0)
      ?_ ?_ (by simp) (by simp) ?_ (by simp)
    · refine (Multiset.le_iff_subset (by simp)).mpr fun x hx => ?_
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [w₂]
    · refine (Multiset.le_iff_subset (by simp)).mpr fun x hx => ?_
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [w₂]
    · intro h
      have h1 : (2 : ℕ) ∈ (3 ::ₘ 4 ::ₘ 6 ::ₘ 0 : Multiset ℕ) := h ▸ (by simp)
      simp at h1
  have h := distinctCount_le_G_le1_sub (by omega : 3 ≤ 24) {w₁, w₂}
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> simp [w₁, w₂])
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
  have hcard2 : #({w₁, w₂} : Finset (Nat.Partition 24)) = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hw_ne]), Finset.card_singleton]
  rw [hcard2] at h
  simpa using h

end Arxiv240813346
