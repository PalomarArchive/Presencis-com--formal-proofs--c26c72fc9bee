module

public import Mathlib

@[expose] public section

/-!
# Basic combinatorial infrastructure for `arXiv:2408.13346`

Contains:
1. Exact verbatim definitions `pre`, `oddCount`, `distinctCount` matching
   `ChallengeArxiv240813346.lean` and `FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`.
2. Monotonicity of `q n = #(Nat.Partition.odds n) = #(Nat.Partition.distincts n)` for `n ≥ 1`.
3. Injectivity of `pre 3` on partitions with at least two `1`s, yielding `q (n - 2) ≤ oddCount 3 n`
   for all `n ≥ 3`.
4. Disjoint `{a, 2a}` pairing indexed by `A = {a ≥ 1 | Even (a.factorization 2)}` and the exact
   cancellation upper bound `distinctCount 3 n ≤ #(G_le1 n) - #E + (if 3 ∣ n then n / 6 else 0)`.
5. Euler's exact recurrence `m * q m = ∑ k ∈ Finset.Icc 1 m, sigmaOdd k * q (m - k)`.
-/

open Finset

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

/-- `q n` is the number of partitions of `n` into odd parts (equivalently distinct parts). -/
def q (n : ℕ) : ℕ := #(Nat.Partition.odds n)

theorem q_eq_distincts (n : ℕ) : q n = #(Nat.Partition.distincts n) :=
  Nat.Partition.card_odds_eq_card_distincts n

/-- Sum of odd divisors of `k`. -/
def sigmaOdd (k : ℕ) : ℕ := ∑ u ∈ k.divisors.filter Odd, u

/-! ### Part 1: Monotonicity of `q` -/

theorem q_le_q_succ {m : ℕ} (hm : 1 ≤ m) : q m ≤ q (m + 1) := by
  rw [q_eq_distincts, q_eq_distincts]
  let f : Nat.Partition m → Nat.Partition (m + 1) := fun p =>
    if hne : p.parts.toFinset.Nonempty then
      let M := p.parts.toFinset.max' hne
      { parts := (M + 1) ::ₘ p.parts.erase M
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · omega
          · exact p.parts_pos (Multiset.mem_of_mem_erase hx')
        parts_sum := by
          have hM : M ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
          have hsum : M + (p.parts.erase M).sum = m := by
            simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hM)
          simp only [Multiset.sum_cons]
          omega }
    else
      { parts := Multiset.replicate (m + 1) 1
        parts_pos := by intro x hx; rw [Multiset.eq_of_mem_replicate hx]; omega
        parts_sum := by simp [Nat.add_comm] }
  have hf_mem : ∀ p ∈ Nat.Partition.distincts m, f p ∈ Nat.Partition.distincts (m + 1) := by
    intro p hp
    have hnodup : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    have hne_ms : p.parts ≠ 0 := by
      intro h0; have := p.parts_sum; simp [h0] at this; omega
    have hne : p.parts.toFinset.Nonempty := by
      rcases Multiset.exists_mem_of_ne_zero hne_ms with ⟨x, hx⟩
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    simp only [f, hne, ↓reduceDIte, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [Multiset.nodup_cons]
    refine ⟨?_, hnodup.erase _⟩
    intro hmem
    have hle := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hmem))
    omega
  have hf_inj : Set.InjOn f (Nat.Partition.distincts m : Set (Nat.Partition m)) := by
    intro p₁ _ p₂ _ hEq
    have hne₁ : p₁.parts.toFinset.Nonempty := by
      have h0 : p₁.parts ≠ 0 := by intro h; have := p₁.parts_sum; simp [h] at this; omega
      rcases Multiset.exists_mem_of_ne_zero h0 with ⟨x, hx⟩
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    have hne₂ : p₂.parts.toFinset.Nonempty := by
      have h0 : p₂.parts ≠ 0 := by intro h; have := p₂.parts_sum; simp [h] at this; omega
      rcases Multiset.exists_mem_of_ne_zero h0 with ⟨x, hx⟩
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    have hparts : (p₁.parts.toFinset.max' hne₁ + 1) ::ₘ p₁.parts.erase (p₁.parts.toFinset.max' hne₁) =
        (p₂.parts.toFinset.max' hne₂ + 1) ::ₘ p₂.parts.erase (p₂.parts.toFinset.max' hne₂) := by
      have h := congrArg Nat.Partition.parts hEq
      simp only [f, hne₁, hne₂, ↓reduceDIte] at h
      exact h
    set M₁ := p₁.parts.toFinset.max' hne₁
    set M₂ := p₂.parts.toFinset.max' hne₂
    have hM_eq : M₁ = M₂ := by
      have h1 : M₁ + 1 ∈ (M₂ + 1) ::ₘ p₂.parts.erase M₂ := by
        rw [← hparts]; exact Multiset.mem_cons_self _ _
      have h2 : M₂ + 1 ∈ (M₁ + 1) ::ₘ p₁.parts.erase M₁ := by
        rw [hparts]; exact Multiset.mem_cons_self _ _
      have hle1 : M₁ ≤ M₂ := by
        rcases Multiset.mem_cons.mp h1 with h | h
        · omega
        · have := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
          omega
      have hle2 : M₂ ≤ M₁ := by
        rcases Multiset.mem_cons.mp h2 with h | h
        · omega
        · have := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
          omega
      omega
    have herase : p₁.parts.erase M₁ = p₂.parts.erase M₂ := by
      rw [hM_eq] at hparts ⊢
      exact (Multiset.cons_inj_right (M₂ + 1)).mp hparts
    have hM1_mem : M₁ ∈ p₁.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne₁)
    have hM2_mem : M₂ ∈ p₂.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne₂)
    apply Nat.Partition.ext
    rw [← Multiset.cons_erase hM1_mem, ← Multiset.cons_erase hM2_mem, herase, hM_eq]
  exact Finset.card_le_card_of_injOn f hf_mem hf_inj

theorem q_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : q m ≤ q n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact le_trans ih (q_le_q_succ (le_trans hm hmk))

/-! ### Part 2: Injectivity of `pre 3` on partitions with ≥ 2 ones and `q (n - 2) ≤ oddCount 3 n` -/

lemma prod_eq_one_of_pos {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) :
    s.prod = 1 ↔ ∀ x ∈ s, x = 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.prod_cons, Multiset.mem_cons, forall_eq_or_imp]
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    rw [mul_eq_one, ih ht]

lemma powersetCard_zero_left' {α : Type*} (s : Multiset α) :
    s.powersetCard 0 = {0} := by
  simp

lemma powersetCard_succ_zero' {α : Type*} (k : ℕ) :
    (0 : Multiset α).powersetCard (k + 1) = 0 := by
  rw [← Multiset.card_eq_zero, Multiset.card_powersetCard, Multiset.card_zero]
  simp

lemma powersetCard_replicate_eq {α : Type*} (m : ℕ) (a : α) :
    ∀ k, (Multiset.replicate m a).powersetCard k =
      Multiset.replicate (m.choose k) (Multiset.replicate k a) := by
  induction m with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k' => simp [powersetCard_succ_zero']
  | succ m ihm =>
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      rw [Multiset.replicate_succ, Multiset.powersetCard_cons, ihm (k' + 1), ihm k',
          Multiset.map_replicate, ← Multiset.replicate_succ, Nat.choose_succ_succ',
          add_comm (m.choose k'), ← Multiset.replicate_add (m.choose (k' + 1))]

lemma bind_singleton_eq {α : Type*} (s : Multiset α) :
    s.bind (fun a => ({a} : Multiset α)) = s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.cons_bind, ih]
    rfl

lemma multiset_range_succ_eq (n : ℕ) :
    Multiset.range (n + 1) = 0 ::ₘ (Multiset.range n).map (· + 1) := by
  induction n with
  | zero => decide
  | succ m ihm =>
    conv_lhs => rw [Multiset.range_succ, ihm]
    conv_rhs => rw [Multiset.range_succ, Multiset.map_cons]
    rw [Multiset.cons_swap]

lemma multiset_bind_range_zero_ite {α : Type*} (k : ℕ) (f : ℕ → Multiset α) (v : Multiset α)
    (hf : ∀ i ∈ Multiset.range (k + 1), f i = if i = 0 then v else 0) :
    (Multiset.range (k + 1)).bind f = v := by
  rw [multiset_range_succ_eq, Multiset.cons_bind, hf 0 (Multiset.mem_range.mpr (Nat.zero_lt_succ k))]
  simp only [↓reduceIte]
  have hrest : ((Multiset.range k).map (· + 1)).bind f = 0 := by
    rw [Multiset.bind_map, Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [Multiset.mem_bind] at hx
    rcases hx with ⟨j, hj, hxj⟩
    have hj' : j + 1 ∈ Multiset.range (k + 1) :=
      Multiset.mem_range.mpr (Nat.succ_lt_succ (Multiset.mem_range.mp hj))
    rw [hf (j + 1) hj'] at hxj
    simp at hxj
  rw [hrest, add_zero]

/-- `powersetCard` of a sum of two multisets. -/
lemma powersetCard_add_eq {α : Type*} (s t : Multiset α) :
    ∀ k, (s + t).powersetCard k =
      (Multiset.range (k + 1)).bind fun i =>
        (s.powersetCard i).bind fun u =>
          (t.powersetCard (k - i)).map (u + ·) := by
  induction s using Multiset.induction with
  | empty =>
    intro k
    rw [zero_add]
    symm
    refine multiset_bind_range_zero_ite k _ (t.powersetCard k) fun i _ => ?_
    cases i with
    | zero => simp
    | succ i' => simp [powersetCard_succ_zero']
  | cons a s ih =>
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      rw [Multiset.cons_add, Multiset.powersetCard_cons, ih (k' + 1), ih k']
      have h1 : ((Multiset.range (k' + 1)).bind fun j =>
          (s.powersetCard j).bind fun u =>
            (t.powersetCard (k' - j)).map (u + ·)).map (a ::ₘ ·) =
        (Multiset.range (k' + 1)).bind fun j =>
          ((s.powersetCard j).map (a ::ₘ ·)).bind fun u =>
            (t.powersetCard (k' + 1 - (j + 1))).map (u + ·) := by
        rw [Multiset.map_bind]
        refine Multiset.bind_congr fun j _ => ?_
        rw [Multiset.map_bind, Multiset.bind_map]
        refine Multiset.bind_congr fun u _ => ?_
        rw [Multiset.map_map]
        simp only [Nat.add_sub_add_right]
        refine Multiset.map_congr rfl fun v _ => ?_
        simp [Multiset.cons_add]
      rw [h1]
      have hr : Multiset.range (k' + 2) = 0 ::ₘ (Multiset.range (k' + 1)).map (· + 1) :=
        multiset_range_succ_eq (k' + 1)
      rw [hr]
      simp only [Multiset.cons_bind, powersetCard_zero_left', Nat.sub_zero,
        Multiset.singleton_bind, zero_add, Multiset.map_id', Multiset.bind_map]
      rw [add_assoc, ← Multiset.bind_add]
      congr 1
      refine Multiset.bind_congr fun j _ => ?_
      rw [Multiset.powersetCard_cons, Multiset.add_bind, Multiset.bind_map]

lemma sum_map_range_ite_eq (k c : ℕ) :
    ((Multiset.range (k + 1)).map fun i => if i = k then c else 0).sum = c := by
  have h : (Multiset.range (k + 1)).map (fun i => if i = k then c else 0) =
      (Finset.range (k + 1)).val.map (fun i => if i = k then c else 0) := rfl
  rw [h]
  change ∑ i ∈ Finset.range (k + 1), (if i = k then c else 0) = c
  simp

lemma powersetCard_count_prod_one {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) (k : ℕ) :
    ((s.powersetCard k).map Multiset.prod).count 1 = (s.count 1).choose k := by
  have hsplit : s = Multiset.replicate (s.count 1) 1 + s.filter (· ≠ 1) := by
    ext x
    by_cases hx : x = 1
    · subst hx; simp
    · simp [Multiset.count_replicate, Ne.symm hx, Multiset.count_filter_of_pos (p := (· ≠ 1)) hx]
  have h1 : ∀ t ∈ s.powersetCard k, (1 = t.prod) ↔ (Multiset.replicate k 1 = t) := by
    intro t ht
    have hle : t ≤ s := (Multiset.mem_powersetCard.mp ht).1
    have hcard : t.card = k := (Multiset.mem_powersetCard.mp ht).2
    rw [eq_comm, prod_eq_one_of_pos (fun x hx => hpos x (Multiset.mem_of_le hle hx))]
    constructor
    · intro hall
      have hrep : t = Multiset.replicate t.card 1 := Multiset.eq_replicate_card.mpr hall
      rw [hcard] at hrep
      exact hrep.symm
    · intro hrep x hx
      rw [← hrep] at hx
      exact Multiset.eq_of_mem_replicate hx
  rw [Multiset.count_map]
  have hfilt : (s.powersetCard k).filter (fun t => 1 = t.prod) =
      (s.powersetCard k).filter (fun t => Multiset.replicate k 1 = t) :=
    Multiset.filter_congr (fun t ht => h1 t ht)
  rw [hfilt, ← Multiset.count_eq_card_filter_eq]
  conv_lhs => rw [hsplit]
  rw [powersetCard_add_eq, Multiset.count_bind]
  have hterm : ∀ i ∈ Multiset.range (k + 1),
      ((Multiset.powersetCard i (Multiset.replicate (s.count 1) 1)).bind fun t₁ =>
        (Multiset.powersetCard (k - i) (s.filter (· ≠ 1))).map (t₁ + ·)).count
          (Multiset.replicate k 1) =
      if i = k then (s.count 1).choose k else 0 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Multiset.mem_range.mp hi)
    by_cases h : i = k
    · subst h
      simp only [Nat.sub_self, powersetCard_zero_left', Multiset.map_singleton, add_zero,
        ↓reduceIte, powersetCard_replicate_eq, bind_singleton_eq]
      simp
    · simp only [h, ↓reduceIte]
      rw [Multiset.count_eq_zero]
      intro hmem
      rw [Multiset.mem_bind] at hmem
      rcases hmem with ⟨t₁, _, hmem₂⟩
      rw [Multiset.mem_map] at hmem₂
      rcases hmem₂ with ⟨t₂, ht₂, hsum⟩
      have hcard₂ : t₂.card = k - i := (Multiset.mem_powersetCard.mp ht₂).2
      rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t₂.card) with ⟨y, hy⟩
      have hy_ne1 : y ≠ 1 :=
        (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht₂).1 hy)).2
      have hy_in : y ∈ Multiset.replicate k 1 := by
        rw [← hsum]; exact Multiset.mem_add.mpr (Or.inr hy)
      exact hy_ne1 (Multiset.eq_of_mem_replicate hy_in)
  rw [Multiset.map_congr rfl hterm, sum_map_range_ite_eq]

lemma pow_card_le_prod {t : Multiset ℕ} {x : ℕ} (hge : ∀ y ∈ t, x ≤ y) :
    x ^ t.card ≤ t.prod := by
  induction t using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hge a (Multiset.mem_cons_self a s))
      (ih fun y hy => hge y (Multiset.mem_cons_of_mem hy))

lemma count_pre_three_ge_two {n x : ℕ} (p : Nat.Partition n) (hx : 2 ≤ x) :
    (pre 3 p).count x =
      (p.parts.count 1).choose 2 * p.parts.count x +
      (((p.parts.filter (· < x)).powersetCard 3).map Multiset.prod).count x := by
  have hsplit : p.parts = p.parts.filter (· < x) + p.parts.filter (fun y => ¬ y < x) :=
    (Multiset.filter_add_not (· < x) p.parts).symm
  unfold pre
  conv_lhs => rw [hsplit]
  rw [powersetCard_add_eq, Multiset.map_bind, Multiset.count_bind]
  have hrange : Multiset.range 4 = 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0 := by decide
  rw [hrange]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    add_zero, Nat.reduceSub]
  have hgt_ge2 : ∀ (m : ℕ), 2 ≤ m → ∀ t₁ ∈ (p.parts.filter (· < x)).powersetCard (3 - m),
      ∀ t₂ ∈ (p.parts.filter (fun y => ¬ y < x)).powersetCard m, (t₁ + t₂).prod ≠ x := by
    intro m hm t₁ ht₁ t₂ ht₂
    have hpos₁ : 0 < t₁.prod := Multiset.prod_pos fun y hy =>
      p.parts_pos (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht₁).1 hy)).1
    have hcard₂ : t₂.card = m := (Multiset.mem_powersetCard.mp ht₂).2
    have hge_x : ∀ y ∈ t₂, x ≤ y := fun y hy =>
      Nat.le_of_not_lt (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht₂).1 hy)).2
    have hprod₂ : x ^ 2 ≤ t₂.prod := by
      have h1 := pow_card_le_prod hge_x
      rw [hcard₂] at h1
      exact le_trans (Nat.pow_le_pow_right (by omega) hm) h1
    rw [Multiset.prod_add]
    have hxx : x < x ^ 2 := by nlinarith
    have : x < t₁.prod * t₂.prod := by
      calc x < x ^ 2 := hxx
        _ ≤ t₂.prod := hprod₂
        _ = 1 * t₂.prod := (one_mul _).symm
        _ ≤ t₁.prod * t₂.prod := Nat.mul_le_mul_right _ hpos₁
    omega
  have h0 : (Multiset.map Multiset.prod
      (((p.parts.filter (· < x)).powersetCard 0).bind fun t₁ =>
        ((p.parts.filter (fun y => ¬ y < x)).powersetCard 3).map (t₁ + ·))).count x = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    rw [Multiset.mem_map] at hmem
    rcases hmem with ⟨u, hu, hprod⟩
    rw [Multiset.mem_bind] at hu
    rcases hu with ⟨t₁, ht₁, hu₂⟩
    rw [Multiset.mem_map] at hu₂
    rcases hu₂ with ⟨t₂, ht₂, rfl⟩
    exact hgt_ge2 3 (by omega) t₁ ht₁ t₂ ht₂ hprod
  have h1 : (Multiset.map Multiset.prod
      (((p.parts.filter (· < x)).powersetCard 1).bind fun t₁ =>
        ((p.parts.filter (fun y => ¬ y < x)).powersetCard 2).map (t₁ + ·))).count x = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    rw [Multiset.mem_map] at hmem
    rcases hmem with ⟨u, hu, hprod⟩
    rw [Multiset.mem_bind] at hu
    rcases hu with ⟨t₁, ht₁, hu₂⟩
    rw [Multiset.mem_map] at hu₂
    rcases hu₂ with ⟨t₂, ht₂, rfl⟩
    exact hgt_ge2 2 (by omega) t₁ ht₁ t₂ ht₂ hprod
  have h3 : (Multiset.map Multiset.prod
      (((p.parts.filter (· < x)).powersetCard 3).bind fun t₁ =>
        ((p.parts.filter (fun y => ¬ y < x)).powersetCard 0).map (t₁ + ·))).count x =
      (((p.parts.filter (· < x)).powersetCard 3).map Multiset.prod).count x := by
    have hbind : (((p.parts.filter (· < x)).powersetCard 3).bind fun t₁ =>
        ((p.parts.filter (fun y => ¬ y < x)).powersetCard 0).map (t₁ + ·)) =
        (p.parts.filter (· < x)).powersetCard 3 := by
      simp only [powersetCard_zero_left', Multiset.map_singleton, add_zero, bind_singleton_eq]
    rw [hbind]
  have h2 : (Multiset.map Multiset.prod
      (((p.parts.filter (· < x)).powersetCard 2).bind fun t₁ =>
        ((p.parts.filter (fun y => ¬ y < x)).powersetCard 1).map (t₁ + ·))).count x =
      (p.parts.count 1).choose 2 * p.parts.count x := by
    rw [Multiset.map_bind, Multiset.count_bind]
    have hinner : ∀ t₁ ∈ (p.parts.filter (· < x)).powersetCard 2,
        ((((p.parts.filter (fun y => ¬ y < x)).powersetCard 1).map (t₁ + ·)).map Multiset.prod).count x =
        if t₁.prod = 1 then p.parts.count x else 0 := by
      intro t₁ ht₁
      have hpos₁ : 0 < t₁.prod := Multiset.prod_pos fun y hy =>
        p.parts_pos (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht₁).1 hy)).1
      rw [Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
      have hcomp : ((Multiset.prod ∘ (t₁ + ·)) ∘ singleton) = fun y => t₁.prod * y := by
        ext y; simp [Function.comp, mul_comm]
      rw [hcomp]
      by_cases hp1 : t₁.prod = 1
      · simp only [hp1, one_mul, ↓reduceIte, Multiset.map_id']
        rw [Multiset.count_filter_of_pos (p := fun y => ¬ y < x) (by omega)]
      · simp only [hp1, ↓reduceIte]
        rw [Multiset.count_eq_zero]
        intro hmem
        rw [Multiset.mem_map] at hmem
        rcases hmem with ⟨y, hy, hmul⟩
        have hyx : x ≤ y := Nat.le_of_not_lt (Multiset.mem_filter.mp hy).2
        have h2prod : 2 ≤ t₁.prod := by omega
        have : x < t₁.prod * y := by nlinarith
        omega
    rw [Multiset.map_congr rfl hinner]
    have hsum_ite : ∀ (S : Multiset (Multiset ℕ)) (c : ℕ),
        (S.map fun t₁ => if t₁.prod = 1 then c else 0).sum =
        (S.filter fun t₁ => t₁.prod = 1).card * c := by
      intro S c
      induction S using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
        split_ifs <;> simp [ih, Nat.add_mul, Nat.add_comm]
    rw [hsum_ite]
    have hcnt1 : (((p.parts.filter (· < x)).powersetCard 2).filter (fun t₁ => t₁.prod = 1)).card =
        (p.parts.count 1).choose 2 := by
      have hposF : ∀ y ∈ p.parts.filter (· < x), 0 < y := fun y hy =>
        p.parts_pos (Multiset.mem_filter.mp hy).1
      have hrep := powersetCard_count_prod_one hposF 2
      rw [Multiset.count_map] at hrep
      have heq_f : ((p.parts.filter (· < x)).powersetCard 2).filter (fun t₁ => t₁.prod = 1) =
          ((p.parts.filter (· < x)).powersetCard 2).filter (fun t₁ => 1 = t₁.prod) :=
        Multiset.filter_congr fun _ _ => eq_comm
      rw [heq_f, hrep, Multiset.count_filter_of_pos (p := (· < x)) (by omega)]
    rw [hcnt1]
  rw [h0, h1, h2, h3]
  omega

lemma choose_strictMono_of_le {k a b : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  have hstep : ∀ m, k ≤ m → m.choose k < (m + 1).choose k := by
    intro m hkm
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : 0 < m.choose k' := Nat.choose_pos (by omega)
      rw [Nat.choose_succ_succ']
      omega
  induction hab with
  | refl => exact hstep a hka
  | @step m hm ih => exact lt_trans ih (hstep m (le_trans hka (Nat.le_of_succ_le hm)))

/-- `pre 3` is injective on partitions of `n` having at least two `1`s. -/
theorem pre_three_inj_of_two_ones {n : ℕ} {p₁ p₂ : Nat.Partition n}
    (h1₁ : 2 ≤ p₁.parts.count 1) (h1₂ : 2 ≤ p₂.parts.count 1)
    (hpre : pre 3 p₁ = pre 3 p₂) : p₁ = p₂ := by
  have hc1_eq : p₁.parts.count 1 = p₂.parts.count 1 := by
    have h := congrArg (Multiset.count 1) hpre
    rw [pre, pre, powersetCard_count_prod_one (fun _ hx => p₁.parts_pos hx) 3,
        powersetCard_count_prod_one (fun _ hx => p₂.parts_pos hx) 3] at h
    set a := p₁.parts.count 1
    set b := p₂.parts.count 1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hb3 : 3 ≤ b := by omega
      have : a.choose 3 < b.choose 3 := by
        by_cases ha3 : 3 ≤ a
        · exact choose_strictMono_of_le (by omega) ha3 hab
        · have ha0 : a.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hb0 : 0 < b.choose 3 := Nat.choose_pos hb3
          omega
      omega
    · have ha3 : 3 ≤ a := by omega
      have : b.choose 3 < a.choose 3 := by
        by_cases hb3 : 3 ≤ b
        · exact choose_strictMono_of_le (by omega) hb3 hba
        · have hb0 : b.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have ha0 : 0 < a.choose 3 := Nat.choose_pos ha3
          omega
      omega
  have hcount : ∀ x, p₁.parts.count x = p₂.parts.count x := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      rcases x with _ | _ | x'
      · have h0₁ : 0 ∉ p₁.parts := fun h => absurd (p₁.parts_pos h) (by omega)
        have h0₂ : 0 ∉ p₂.parts := fun h => absurd (p₂.parts_pos h) (by omega)
        rw [Multiset.count_eq_zero.mpr h0₁, Multiset.count_eq_zero.mpr h0₂]
      · exact hc1_eq
      · set m := x' + 2
        have hm2 : 2 ≤ m := by omega
        have hfilt : p₁.parts.filter (· < m) = p₂.parts.filter (· < m) := by
          ext y
          by_cases hy : y < m
          · rw [Multiset.count_filter_of_pos (p := (· < m)) hy,
                Multiset.count_filter_of_pos (p := (· < m)) hy]
            exact ih y hy
          · rw [Multiset.count_filter_of_neg (p := (· < m)) hy,
                Multiset.count_filter_of_neg (p := (· < m)) hy]
        have h := congrArg (Multiset.count m) hpre
        rw [count_pre_three_ge_two p₁ hm2, count_pre_three_ge_two p₂ hm2, hc1_eq, hfilt] at h
        have hch_pos : 0 < (p₂.parts.count 1).choose 2 := Nat.choose_pos h1₂
        exact Nat.eq_of_mul_eq_mul_left hch_pos (Nat.add_right_cancel h)
  exact Nat.Partition.ext (Multiset.ext.mpr hcount)

lemma pre_three_odd_of_odds {n : ℕ} {p : Nat.Partition n} (hp : p ∈ Nat.Partition.odds n) :
    ∀ x ∈ pre 3 p, Odd x := by
  have hall : ∀ y ∈ p.parts, Odd y := fun y hy =>
    Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp).2 y hy)
  intro x hx
  rw [pre, Multiset.mem_map] at hx
  rcases hx with ⟨t, ht, rfl⟩
  have hle : t ≤ p.parts := (Multiset.mem_powersetCard.mp ht).1
  clear ht
  induction t using Multiset.induction with
  | empty => exact odd_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hall a (Multiset.mem_of_le hle (Multiset.mem_cons_self a s))).mul
      (ih (le_trans (Multiset.le_cons_self s a) hle))

/-- Core lower bound: `q (n - 2) ≤ oddCount 3 n` for all `n ≥ 3`. -/
theorem q_sub_two_le_oddCount {n : ℕ} (hn : 3 ≤ n) : q (n - 2) ≤ oddCount 3 n := by
  let S : Set (Multiset ℕ) := {m | (∃ p : Nat.Partition n, pre 3 p = m) ∧ ∀ x ∈ m, Odd x}
  have hS_fin : S.Finite := by
    refine (Set.finite_range (pre 3 (n := n))).subset ?_
    rintro m ⟨⟨p, rfl⟩, _⟩
    exact ⟨p, rfl⟩
  let f : Nat.Partition (n - 2) → Nat.Partition n := fun p =>
    { parts := 1 ::ₘ 1 ::ₘ p.parts
      parts_pos := by
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · rcases Multiset.mem_cons.mp hx with rfl | hx
          · omega
          · exact p.parts_pos hx
      parts_sum := by
        simp only [Multiset.sum_cons, p.parts_sum]
        omega }
  have hf_odds : ∀ p ∈ Nat.Partition.odds (n - 2), f p ∈ Nat.Partition.odds n := by
    intro p hp
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · decide
    · rcases Multiset.mem_cons.mp hx with rfl | hx
      · decide
      · exact hp x hx
  have hmap_sub :
      (Finset.image (fun p => pre 3 (f p)) (Nat.Partition.odds (n - 2)) : Set (Multiset ℕ)) ⊆ S := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    exact ⟨⟨f p, rfl⟩, pre_three_odd_of_odds (hf_odds p hp)⟩
  have hinj :
      Set.InjOn (fun p => pre 3 (f p)) (Nat.Partition.odds (n - 2) : Set (Nat.Partition (n - 2))) := by
    intro p₁ _ p₂ _ hEq
    have h1₁ : 2 ≤ (f p₁).parts.count 1 := by simp [f]
    have h1₂ : 2 ≤ (f p₂).parts.count 1 := by simp [f]
    have hfEq := pre_three_inj_of_two_ones h1₁ h1₂ hEq
    have hparts := congrArg Nat.Partition.parts hfEq
    simp only [f] at hparts
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp ((Multiset.cons_inj_right 1).mp hparts))
  calc q (n - 2)
      = #(Nat.Partition.odds (n - 2)) := rfl
    _ = #((Nat.Partition.odds (n - 2)).image (fun p => pre 3 (f p))) :=
        (Finset.card_image_of_injOn hinj).symm
    _ = ((Finset.image (fun p => pre 3 (f p)) (Nat.Partition.odds (n - 2)) : Set (Multiset ℕ))).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hmap_sub hS_fin
    _ = oddCount 3 n := rfl

/-! ### Part 3: Disjoint `{a, 2a}` pairing & exact cancellation upper bound on `distinctCount 3 n` -/

/-- `inA a` holds iff `a ≥ 1` and the 2-adic valuation `a.factorization 2` is even. -/
def inA (a : ℕ) : Prop := a ≠ 0 ∧ Even (a.factorization 2)

instance : DecidablePred inA := fun a => by
  unfold inA
  infer_instance

lemma not_inA_two_mul {a : ℕ} (ha : inA a) : ¬ inA (2 * a) := by
  intro ⟨_, hev⟩
  have hval : (2 * a).factorization 2 = a.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) ha.1, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, add_comm]
  rw [hval] at hev
  exact (Nat.not_even_iff_odd.mpr (Even.add_one ha.2)) hev

/-- Bad pairs `{a, 2a}` with `a ∈ A` contained in a partition `p`. -/
def badPairs {n : ℕ} (p : Nat.Partition n) : Finset ℕ :=
  p.parts.toFinset.filter (fun a => inA a ∧ 2 * a ∈ p.parts)

/-- Distinct partitions of `n` containing at most one pair `{a, 2a}` with `a ∈ A`. -/
def G_le1 (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter (fun p => #(badPairs p) ≤ 1)

lemma sum_le_sum_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  have := congrArg Multiset.sum (add_tsub_cancel_of_le h)
  simp only [Multiset.sum_add] at this
  omega

lemma nodup_of_card_ge_four_nodup_pre {n : ℕ} {p : Nat.Partition n}
    (hcard : 4 ≤ p.parts.card) (hnd : (pre 3 p).Nodup) : p.parts.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hgt
  push Not at hgt
  have ha2 : Multiset.replicate 2 a ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hgt
  set rest := p.parts - Multiset.replicate 2 a
  have hsum_ms : Multiset.replicate 2 a + rest = p.parts := add_tsub_cancel_of_le ha2
  have hrest_card : 2 ≤ rest.card := by
    have := congrArg Multiset.card hsum_ms
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < rest.card) with ⟨b, hb⟩
  set rest2 := rest.erase b
  have hrest2_card : 1 ≤ rest2.card := by
    have h1 : rest2.card = rest.card - 1 := by
      rw [show rest2 = rest.erase b from rfl, Multiset.card_erase_of_mem hb, Nat.pred_eq_sub_one]
    omega
  rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < rest2.card) with ⟨c, hc⟩
  have h4 : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) ≤ p.parts := by
    rw [← hsum_ms]
    have hbc : (b ::ₘ c ::ₘ 0) ≤ rest := by
      rw [← Multiset.cons_erase hb]
      exact Multiset.cons_le_cons b (Multiset.singleton_le.mpr hc)
    have hrep2 : Multiset.replicate 2 a + rest = a ::ₘ a ::ₘ rest := by
      simp [Multiset.replicate_succ]
    rw [hrep2]
    exact Multiset.cons_le_cons a (Multiset.cons_le_cons a hbc)
  have hle_pc : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3 ≤ p.parts.powersetCard 3 :=
    Multiset.powersetCard_mono 3 h4
  have hle_pre : ((a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3).map Multiset.prod ≤ pre 3 p :=
    Multiset.map_le_map hle_pc
  have hcnt2 :
      2 ≤ (((a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3).map Multiset.prod).count (a * b * c) := by
    have hpc : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3 =
        (a ::ₘ b ::ₘ c ::ₘ 0) ::ₘ (a ::ₘ b ::ₘ c ::ₘ 0) ::ₘ
        (a ::ₘ a ::ₘ c ::ₘ 0) ::ₘ (a ::ₘ a ::ₘ b ::ₘ 0) ::ₘ 0 := by
      simp only [Multiset.powersetCard_cons, powersetCard_zero_left', powersetCard_succ_zero',
        Multiset.map_zero, Multiset.map_singleton, Multiset.map_add, zero_add, add_zero]
      simp only [← Multiset.singleton_add]
      ac_rfl
    rw [hpc]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
      mul_one, ← mul_assoc, Multiset.count_cons_self]
    omega
  have hle1 : (pre 3 p).count (a * b * c) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd _
  have := le_trans hcnt2 (Multiset.le_iff_count.mp hle_pre (a * b * c))
  omega

lemma mem_G_le1_of_card_ge_five {n : ℕ} {p : Nat.Partition n}
    (hcard : 5 ≤ p.parts.card) (hnd : (pre 3 p).Nodup) : p ∈ G_le1 n := by
  have hpnd : p.parts.Nodup := nodup_of_card_ge_four_nodup_pre (by omega) hnd
  rw [G_le1, Finset.mem_filter]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpnd⟩, ?_⟩
  by_contra hgt
  push Not at hgt
  rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
  rcases Finset.mem_filter.mp ha with ⟨ha_mem, haA, h2a_mem⟩
  rcases Finset.mem_filter.mp hb with ⟨hb_mem, hbA, h2b_mem⟩
  have ha_p : a ∈ p.parts := Multiset.mem_toFinset.mp ha_mem
  have hb_p : b ∈ p.parts := Multiset.mem_toFinset.mp hb_mem
  have h2a_ne_a : 2 * a ≠ a := by have := haA.1; omega
  have h2b_ne_b : 2 * b ≠ b := by have := hbA.1; omega
  have h2a_ne_b : 2 * a ≠ b := fun h => not_inA_two_mul haA (h ▸ hbA)
  have h2b_ne_a : 2 * b ≠ a := fun h => not_inA_two_mul hbA (h ▸ haA)
  have h2a_ne_2b : 2 * a ≠ 2 * b := fun h => hab (by omega)
  let F4 : Finset ℕ := {a, 2 * a, b, 2 * b}
  have hF4_sub : F4 ⊆ p.parts.toFinset := by
    intro x hx
    simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Multiset.mem_toFinset.mpr (by assumption)
  have hF4_card : #F4 ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
    simp
  have hto_card : 5 ≤ #p.parts.toFinset := by
    rwa [Multiset.toFinset_card_of_nodup hpnd]
  have hsdiff : (p.parts.toFinset \ F4).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hF4_sub]
    omega
  rcases hsdiff with ⟨e, he⟩
  have he_p : e ∈ p.parts := Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp he).1
  have he_not : e ∉ F4 := (Finset.mem_sdiff.mp he).2
  have he_ne_a : e ≠ a := fun h => he_not (by simp [F4, h])
  have he_ne_2a : e ≠ 2 * a := fun h => he_not (by simp [F4, h])
  have he_ne_b : e ≠ b := fun h => he_not (by simp [F4, h])
  have he_ne_2b : e ≠ 2 * b := fun h => he_not (by simp [F4, h])
  let s₁ : Multiset ℕ := a ::ₘ (2 * b) ::ₘ e ::ₘ 0
  let s₂ : Multiset ℕ := (2 * a) ::ₘ b ::ₘ e ::ₘ 0
  have hs₁_nd : s₁.Nodup := by
    simp only [s₁, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
      Multiset.nodup_zero, and_true]
    exact ⟨by push Not; exact ⟨h2b_ne_a.symm, he_ne_a.symm⟩, he_ne_2b.symm, not_false⟩
  have hs₂_nd : s₂.Nodup := by
    simp only [s₂, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
      Multiset.nodup_zero, and_true]
    exact ⟨by push Not; exact ⟨h2a_ne_b, he_ne_2a.symm⟩, he_ne_b.symm, not_false⟩
  have hs₁_le : s₁ ≤ p.parts := (Multiset.le_iff_subset hs₁_nd).mpr fun x hx => by
    simp only [s₁, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hs₂_le : s₂ ≤ p.parts := (Multiset.le_iff_subset hs₂_nd).mpr fun x hx => by
    simp only [s₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hs₁_mem : s₁ ∈ p.parts.powersetCard 3 := Multiset.mem_powersetCard.mpr ⟨hs₁_le, by simp [s₁]⟩
  have hs₂_mem : s₂ ∈ p.parts.powersetCard 3 := Multiset.mem_powersetCard.mpr ⟨hs₂_le, by simp [s₂]⟩
  have hs_ne : s₁ ≠ s₂ := by
    intro h
    have : a ∈ s₂ := h ▸ Multiset.mem_cons_self a _
    simp only [s₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at this
    rcases this with h1 | h2 | h3
    · exact h2a_ne_a h1.symm
    · exact hab h2
    · exact he_ne_a h3.symm
  have hprod_eq : s₁.prod = s₂.prod := by
    simp only [s₁, s₂, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    ring
  have hpair_le : (s₁ ::ₘ s₂ ::ₘ 0) ≤ p.parts.powersetCard 3 := by
    refine (Multiset.le_iff_subset ?_).mpr ?_
    · simp [hs_ne]
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
  have hmap_le : (s₁.prod ::ₘ s₂.prod ::ₘ 0) ≤ pre 3 p := by
    simpa [pre] using Multiset.map_le_map (f := Multiset.prod) hpair_le
  have hcnt : 2 ≤ (pre 3 p).count s₁.prod := by
    have := Multiset.le_iff_count.mp hmap_le s₁.prod
    rw [← hprod_eq] at this
    simpa using this
  have hle1 := Multiset.nodup_iff_count_le_one.mp hnd s₁.prod
  omega

/-- Exact count of distinct partitions of `n` of length ≤ 2 (all of which belong to `G_le1 n`). -/
lemma card_G_le1_len_le_two {n : ℕ} (hn : 3 ≤ n) :
    #((G_le1 n).filter (fun p => p.parts.card ≤ 2)) = 1 + (n - 1) / 2 := by
  let I := Finset.range (1 + (n - 1) / 2)
  let g : ℕ → Nat.Partition n := fun a =>
    if h0 : a = 0 then
      { parts := n ::ₘ 0, parts_pos := by intro x hx; simp at hx; omega, parts_sum := by simp }
    else if ha : a < n - a then
      { parts := a ::ₘ (n - a) ::ₘ 0
        parts_pos := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega
        parts_sum := by simp; omega }
    else
      { parts := n ::ₘ 0, parts_pos := by intro x hx; simp at hx; omega, parts_sum := by simp }
  have hbij : ((G_le1 n).filter (fun p => p.parts.card ≤ 2)) = I.image g := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, I, Finset.mem_range]
    constructor
    · rintro ⟨hpG, hlen⟩
      have hpnd : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hpG).1).2
      have hne0 : p.parts.card ≠ 0 := by
        intro hc
        have := p.parts_sum
        rw [Multiset.card_eq_zero.mp hc] at this
        simp at this; omega
      have h12 : p.parts.card = 1 ∨ p.parts.card = 2 := by omega
      rcases h12 with hc | hc
      · rcases Multiset.card_eq_one.mp hc with ⟨x, hx⟩
        have hxn : x = n := by have := p.parts_sum; simp [hx] at this; exact this
        refine ⟨0, by omega, ?_⟩
        apply Nat.Partition.ext
        simp [g, hx, hxn]
      · rcases Multiset.card_eq_two.mp hc with ⟨x, y, hxy⟩
        have hxy' : p.parts = x ::ₘ y ::ₘ 0 := by simpa using hxy
        have hxpos := p.parts_pos (hxy' ▸ Multiset.mem_cons_self x _)
        have hypos := p.parts_pos (hxy' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self y 0))
        have hsum : x + y = n := by have := p.parts_sum; simp [hxy'] at this; exact this
        have hne_xy : x ≠ y := by
          rw [hxy', Multiset.nodup_cons] at hpnd
          exact fun h => hpnd.1 (by simp [h])
        rcases lt_or_gt_of_ne hne_xy with hlt | hgt
        · refine ⟨x, by omega, ?_⟩
          have hx0 : x ≠ 0 := by omega
          have hxa : x < n - x := by omega
          apply Nat.Partition.ext
          simp only [g, hx0, ↓reduceDIte, hxa, hxy']
          have : n - x = y := by omega
          rw [this]
        · refine ⟨y, by omega, ?_⟩
          have hy0 : y ≠ 0 := by omega
          have hya : y < n - y := by omega
          apply Nat.Partition.ext
          simp only [g, hy0, ↓reduceDIte, hya, hxy']
          have : n - y = x := by omega
          rw [this, Multiset.cons_swap]
    · rintro ⟨a, ha_lt, rfl⟩
      by_cases h0 : a = 0
      · subst h0
        simp only [g, ↓reduceDIte, G_le1, Nat.Partition.distincts, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨⟨by simp, ?_⟩, by simp⟩
        refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
        simp
      · have hxa : a < n - a := by omega
        simp only [g, h0, ↓reduceDIte, hxa, G_le1, Nat.Partition.distincts, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, by simp⟩
        · rw [Multiset.nodup_cons]; simp [show a ≠ n - a by omega]
        · by_contra hgt
          push Not at hgt
          rcases Finset.one_lt_card.mp hgt with ⟨u, hu, v, hv, huv⟩
          have hu_in := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1
          have hv_in := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hv).1
          have h2u_in := (Finset.mem_filter.mp hu).2.2
          have h2v_in := (Finset.mem_filter.mp hv).2.2
          have hu_pos : 0 < u := Nat.pos_of_ne_zero (Finset.mem_filter.mp hu).2.1.1
          have hv_pos : 0 < v := Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2.1.1
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hu_in hv_in h2u_in h2v_in
          omega
  rw [hbij, Finset.card_image_of_injOn]
  · simp [I]
  · intro a₁ ha₁ a₂ ha₂ hEq
    simp only [Finset.mem_coe, I, Finset.mem_range] at ha₁ ha₂
    have hparts := congrArg Nat.Partition.parts hEq
    by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
    · omega
    · have ha2 : a₂ < n - a₂ := by omega
      simp only [g, h1, h2, ha2, ↓reduceDIte] at hparts
      have := congrArg Multiset.card hparts
      simp at this
    · have ha1 : a₁ < n - a₁ := by omega
      simp only [g, h1, h2, ha1, ↓reduceDIte] at hparts
      have := congrArg Multiset.card hparts
      simp at this
    · have ha1 : a₁ < n - a₁ := by omega
      have ha2 : a₂ < n - a₂ := by omega
      simp only [g, h1, h2, ha1, ha2, ↓reduceDIte] at hparts
      have hmem : a₁ ∈ (a₂ ::ₘ (n - a₂) ::ₘ 0 : Multiset ℕ) := by
        rw [← hparts]; exact Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with rfl | hmem
      · rfl
      · have hmem2 : a₂ ∈ (a₁ ::ₘ (n - a₁) ::ₘ 0 : Multiset ℕ) := by
          rw [hparts]; exact Multiset.mem_cons_self _ _
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem2
        omega

/-- Partitions of `n` of length 3 with a repeated part: at most `(n - 1) / 2`. -/
lemma card_len3_rep_le (n : ℕ) :
    #(Finset.univ.filter (fun p : Nat.Partition n => p.parts.card = 3 ∧ ¬ p.parts.Nodup)) ≤
      (n - 1) / 2 := by
  let S := Finset.univ.filter (fun p : Nat.Partition n => p.parts.card = 3 ∧ ¬ p.parts.Nodup)
  let f : ℕ → Nat.Partition n := fun a =>
    if h : 1 ≤ a ∧ 2 * a < n then
      { parts := a ::ₘ a ::ₘ (n - 2 * a) ::ₘ 0
        parts_pos := by
          intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega
        parts_sum := by simp; omega }
    else
      { parts := Multiset.replicate n 1
        parts_pos := by intro x hx; rw [Multiset.eq_of_mem_replicate hx]; omega
        parts_sum := by simp }
  have hsub : S ⊆ (Finset.Icc 1 ((n - 1) / 2)).image f := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hc3, hnd⟩
    rw [Multiset.nodup_iff_count_le_one] at hnd
    push Not at hnd
    rcases hnd with ⟨a, ha2⟩
    have ha_le : Multiset.replicate 2 a ≤ p.parts := Multiset.le_count_iff_replicate_le.mp ha2
    set rest := p.parts - Multiset.replicate 2 a
    have hsum_ms : Multiset.replicate 2 a + rest = p.parts := add_tsub_cancel_of_le ha_le
    have hrest_c : rest.card = 1 := by
      have := congrArg Multiset.card hsum_ms
      simp only [Multiset.card_add, Multiset.card_replicate, hc3] at this
      omega
    rcases Multiset.card_eq_one.mp hrest_c with ⟨b, hb⟩
    have hp_eq : p.parts = a ::ₘ a ::ₘ b ::ₘ 0 := by
      rw [← hsum_ms, hb]; simp [Multiset.replicate_succ]
    have ha_pos : 0 < a := p.parts_pos (by rw [hp_eq]; exact Multiset.mem_cons_self a _)
    have hb_pos : 0 < b := p.parts_pos (by rw [hp_eq]; simp)
    have hsum : 2 * a + b = n := by
      have := p.parts_sum; simp [hp_eq] at this; omega
    have ha_cond : 1 ≤ a ∧ 2 * a < n := ⟨ha_pos, by omega⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha_pos, by omega⟩, ?_⟩
    apply Nat.Partition.ext
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true ha_cond)]
    dsimp only
    rw [hp_eq]
    have : n - 2 * a = b := by omega
    rw [this]
  calc #S ≤ #((Finset.Icc 1 ((n - 1) / 2)).image f) := Finset.card_le_card hsub
    _ ≤ #(Finset.Icc 1 ((n - 1) / 2)) := Finset.card_image_le
    _ = (n - 1) / 2 := by simp

/-- Helper: if a distinct 4-part partition has two distinct bad pairs `x, y`, then its parts are
`{x, 2x, y, 2y}` and `3 * (x + y) = n`. -/
lemma len4_two_badPairs_eq {n : ℕ} {p : Nat.Partition n}
    (hc4 : p.parts.card = 4) {x y : ℕ}
    (hx : x ∈ badPairs p) (hy : y ∈ badPairs p) (hxy : x ≠ y) :
    p.parts = x ::ₘ (2 * x) ::ₘ y ::ₘ (2 * y) ::ₘ 0 ∧ 3 * (x + y) = n := by
  rcases Finset.mem_filter.mp hx with ⟨hx_m, hxA, h2x_m⟩
  rcases Finset.mem_filter.mp hy with ⟨hy_m, hyA, h2y_m⟩
  have hx_p := Multiset.mem_toFinset.mp hx_m
  have hy_p := Multiset.mem_toFinset.mp hy_m
  have h2x_ne_x : 2 * x ≠ x := by have := hxA.1; omega
  have h2y_ne_y : 2 * y ≠ y := by have := hyA.1; omega
  have h2x_ne_y : 2 * x ≠ y := fun h => not_inA_two_mul hxA (h ▸ hyA)
  have h2y_ne_x : 2 * y ≠ x := fun h => not_inA_two_mul hyA (h ▸ hxA)
  have h2x_ne_2y : 2 * x ≠ 2 * y := fun h => hxy (by omega)
  let ms : Multiset ℕ := x ::ₘ (2 * x) ::ₘ y ::ₘ (2 * y) ::ₘ 0
  have hms_nd : ms.Nodup := by
    simp only [ms, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
      Multiset.nodup_zero, and_true]
    refine ⟨?_, ?_, h2y_ne_y.symm, not_false⟩
    · push Not; exact ⟨h2x_ne_x.symm, hxy, h2y_ne_x.symm⟩
    · push Not; exact ⟨h2x_ne_y, h2x_ne_2y⟩
  have hms_le : ms ≤ p.parts := (Multiset.le_iff_subset hms_nd).mpr fun z hz => by
    simp only [ms, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hms_eq : p.parts = ms :=
    (Multiset.eq_of_le_of_card_le hms_le (by simp [ms, hc4])).symm
  have hsum : 3 * (x + y) = n := by
    have := p.parts_sum
    simp only [hms_eq, ms, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this
    omega
  exact ⟨hms_eq, hsum⟩

/-- Distinct partitions of `n` of length 4 with ≥ 2 bad pairs: at most `n / 6` (and `0` if `¬ 3 ∣ n`). -/
lemma card_len4_two_pairs_le (n : ℕ) :
    #(Finset.univ.filter (fun p : Nat.Partition n =>
        p.parts.card = 4 ∧ p.parts.Nodup ∧ 2 ≤ #(badPairs p))) ≤
      if 3 ∣ n then n / 6 else 0 := by
  let S := Finset.univ.filter (fun p : Nat.Partition n =>
    p.parts.card = 4 ∧ p.parts.Nodup ∧ 2 ≤ #(badPairs p))
  by_cases h3 : 3 ∣ n
  · simp only [h3, ↓reduceIte]
    let f : ℕ → Nat.Partition n := fun a =>
      if h : 1 ≤ a ∧ 6 * a < n then
        let b := n / 3 - a
        { parts := a ::ₘ (2 * a) ::ₘ b ::ₘ (2 * b) ::ₘ 0
          parts_pos := by
            intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega
          parts_sum := by
            rcases h3 with ⟨m, rfl⟩
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
            omega }
      else
        { parts := Multiset.replicate n 1
          parts_pos := by intro x hx; rw [Multiset.eq_of_mem_replicate hx]; omega
          parts_sum := by simp }
    have hsub : S ⊆ (Finset.Icc 1 (n / 6)).image f := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hc4, _, hbp⟩
      rcases Finset.one_lt_card.mp hbp with ⟨u, hu, v, hv, huv⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rcases len4_two_badPairs_eq hc4 hu hv huv with ⟨hpeq, hsum⟩
        have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero (Finset.mem_filter.mp hu).2.1.1
        have hu_cond : 1 ≤ u ∧ 6 * u < n := ⟨hu_pos, by omega⟩
        refine Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu_pos, by omega⟩, ?_⟩
        apply Nat.Partition.ext
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hu_cond)]
        dsimp only
        rw [hpeq]
        have : n / 3 - u = v := by omega
        rw [this]
      · rcases len4_two_badPairs_eq hc4 hv hu huv.symm with ⟨hpeq, hsum⟩
        have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2.1.1
        have hv_cond : 1 ≤ v ∧ 6 * v < n := ⟨hv_pos, by omega⟩
        refine Finset.mem_image.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv_pos, by omega⟩, ?_⟩
        apply Nat.Partition.ext
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hv_cond)]
        dsimp only
        rw [hpeq]
        have : n / 3 - v = u := by omega
        rw [this]
    calc #S ≤ #((Finset.Icc 1 (n / 6)).image f) := Finset.card_le_card hsub
      _ ≤ #(Finset.Icc 1 (n / 6)) := Finset.card_image_le
      _ = n / 6 := by simp
  · simp only [h3, ↓reduceIte, Nat.le_zero]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hc4, _, hbp⟩
    rcases Finset.one_lt_card.mp hbp with ⟨u, hu, v, hv, huv⟩
    rcases len4_two_badPairs_eq hc4 hu hv huv with ⟨_, hsum⟩
    exact h3 ⟨u + v, hsum.symm⟩

/-- Strengthened cancellation upper bound allowing exclusion of a known finset `E ⊆ G_le1 n` of
partitions of length ≥ 3 whose `pre 3` fails `Nodup`. -/
theorem distinctCount_le_G_le1_sub {n : ℕ} (hn : 3 ≤ n) (E : Finset (Nat.Partition n))
    (hE_sub : E ⊆ G_le1 n) (hE_len : ∀ p ∈ E, 3 ≤ p.parts.card)
    (hE_bad : ∀ p ∈ E, ¬ (pre 3 p).Nodup) :
    distinctCount 3 n ≤ #(G_le1 n) - #E + (if 3 ∣ n then n / 6 else 0) := by
  let Dset : Set (Multiset ℕ) := {m | (∃ p : Nat.Partition n, pre 3 p = m) ∧ m.Nodup}
  let Gge3 : Finset (Nat.Partition n) := ((G_le1 n).filter (fun p => 3 ≤ p.parts.card)) \ E
  let L3rep : Finset (Nat.Partition n) :=
    Finset.univ.filter (fun p => p.parts.card = 3 ∧ ¬ p.parts.Nodup)
  let L4bad : Finset (Nat.Partition n) :=
    Finset.univ.filter (fun p => p.parts.card = 4 ∧ p.parts.Nodup ∧ 2 ≤ #(badPairs p))
  let Cover : Finset (Multiset ℕ) :=
    insert (0 : Multiset ℕ) ((Gge3 ∪ L3rep ∪ L4bad).image (pre 3))
  have hsub : Dset ⊆ (Cover : Set (Multiset ℕ)) := by
    rintro m ⟨⟨p, rfl⟩, hnd⟩
    simp only [Finset.mem_coe, Cover, Finset.mem_insert, Finset.mem_image, Finset.mem_union]
    by_cases hlen : p.parts.card ≤ 2
    · left
      have hpc0 : p.parts.powersetCard 3 = 0 := by
        rw [← Multiset.card_eq_zero, Multiset.card_powersetCard,
            Nat.choose_eq_zero_of_lt (by omega)]
      simp [pre, hpc0]
    · right
      refine ⟨p, ?_, rfl⟩
      by_cases h3 : p.parts.card = 3
      · by_cases hpnd : p.parts.Nodup
        · have hpG : p ∈ G_le1 n := by
            rw [G_le1, Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpnd⟩, ?_⟩
            by_contra hgt
            push Not at hgt
            rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
            rcases Finset.mem_filter.mp ha with ⟨ha_m, haA, h2a_m⟩
            rcases Finset.mem_filter.mp hb with ⟨hb_m, hbA, h2b_m⟩
            have h2a_ne_a : 2 * a ≠ a := by have := haA.1; omega
            have h2b_ne_b : 2 * b ≠ b := by have := hbA.1; omega
            have h2a_ne_b : 2 * a ≠ b := fun h => not_inA_two_mul haA (h ▸ hbA)
            have h2b_ne_a : 2 * b ≠ a := fun h => not_inA_two_mul hbA (h ▸ haA)
            have h2a_ne_2b : 2 * a ≠ 2 * b := by omega
            let F4 : Finset ℕ := {a, 2 * a, b, 2 * b}
            have hF4_sub : F4 ⊆ p.parts.toFinset := by
              intro x hx
              simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact ha_m
              · exact Multiset.mem_toFinset.mpr h2a_m
              · exact hb_m
              · exact Multiset.mem_toFinset.mpr h2b_m
            have hF4_card : #F4 = 4 := by
              simp [F4, h2a_ne_a.symm, hab, h2b_ne_a.symm, h2a_ne_b, h2a_ne_2b, h2b_ne_b.symm]
            have hle := Finset.card_le_card hF4_sub
            rw [hF4_card, Multiset.toFinset_card_of_nodup hpnd, h3] at hle
            omega
          left; left
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpG, by omega⟩,
            fun hpE => hE_bad p hpE hnd⟩
        · left; right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, hpnd⟩
      · by_cases h4 : p.parts.card = 4
        · have hpnd : p.parts.Nodup := nodup_of_card_ge_four_nodup_pre (by omega) hnd
          by_cases hbp : #(badPairs p) ≤ 1
          · left; left
            have hpG : p ∈ G_le1 n :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpnd⟩, hbp⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpG, by omega⟩,
              fun hpE => hE_bad p hpE hnd⟩
          · right
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, hpnd, by omega⟩
        · left; left
          have hpG : p ∈ G_le1 n := mem_G_le1_of_card_ge_five (by omega) hnd
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpG, by omega⟩,
            fun hpE => hE_bad p hpE hnd⟩
  have hsplit : #(G_le1 n) =
      #((G_le1 n).filter (fun p => p.parts.card ≤ 2)) +
      #((G_le1 n).filter (fun p => ¬ p.parts.card ≤ 2)) :=
    (Finset.card_filter_add_card_filter_not (fun p : Nat.Partition n => p.parts.card ≤ 2)).symm
  have heq_ge3 : (G_le1 n).filter (fun p => 3 ≤ p.parts.card) =
      (G_le1 n).filter (fun p => ¬ p.parts.card ≤ 2) := by
    congr 1; ext p; omega
  have hE_sub_ge3 : E ⊆ (G_le1 n).filter (fun p => 3 ≤ p.parts.card) := fun p hp =>
    Finset.mem_filter.mpr ⟨hE_sub hp, hE_len p hp⟩
  have hle2 := card_G_le1_len_le_two hn
  have hsplit' : #(G_le1 n) = (1 + (n - 1) / 2) + #((G_le1 n).filter (fun p => 3 ≤ p.parts.card)) := by
    rw [heq_ge3, ← hle2]; exact hsplit
  have hleE : #E ≤ #((G_le1 n).filter (fun p => 3 ≤ p.parts.card)) := Finset.card_le_card hE_sub_ge3
  have hGge3_card : #Gge3 = #((G_le1 n).filter (fun p => 3 ≤ p.parts.card)) - #E :=
    Finset.card_sdiff_of_subset hE_sub_ge3
  have hle_cover : distinctCount 3 n ≤ #Cover := by
    calc distinctCount 3 n = Dset.ncard := rfl
      _ ≤ (Cover : Set (Multiset ℕ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet Cover)
      _ = #Cover := Set.ncard_coe_finset Cover
  have hcover_le : #Cover ≤ 1 + #Gge3 + #L3rep + #L4bad := by
    have h1 : #Cover ≤ #((Gge3 ∪ L3rep ∪ L4bad).image (pre 3)) + 1 :=
      Finset.card_insert_le (0 : Multiset ℕ) _
    have h2 : #((Gge3 ∪ L3rep ∪ L4bad).image (pre 3)) ≤ #(Gge3 ∪ L3rep ∪ L4bad) :=
      Finset.card_image_le
    have h3 : #(Gge3 ∪ L3rep ∪ L4bad) ≤ #(Gge3 ∪ L3rep) + #L4bad := Finset.card_union_le _ _
    have h4 : #(Gge3 ∪ L3rep) ≤ #Gge3 + #L3rep := Finset.card_union_le _ _
    omega
  have hL3 : #L3rep ≤ (n - 1) / 2 := card_len3_rep_le n
  have hL4 : #L4bad ≤ if 3 ∣ n then n / 6 else 0 := card_len4_two_pairs_le n
  omega

/-- Exact cancellation upper bound: `distinctCount 3 n ≤ #(G_le1 n) + (if 3 ∣ n then n / 6 else 0)`. -/
theorem distinctCount_le_G_le1 {n : ℕ} (hn : 3 ≤ n) :
    distinctCount 3 n ≤ #(G_le1 n) + (if 3 ∣ n then n / 6 else 0) := by
  simpa using distinctCount_le_G_le1_sub hn ∅ (Finset.empty_subset _) (by simp) (by simp)

/-! ### Part 4: Euler's exact recurrence `m * q m = ∑ k ∈ Icc 1 m, sigmaOdd k * q (m - k)` -/

lemma multiset_sum_eq_sum_toFinset_count_mul (s : Multiset ℕ) :
    s.sum = ∑ x ∈ s.toFinset, s.count x * x := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hterm : ∀ x ∈ t.toFinset, (a ::ₘ t).count x * x =
          t.count x * x + if x = a then a else 0 := by
        intro x _
        by_cases hx : x = a
        · subst hx; simp [Multiset.count_cons_self, Nat.add_mul]
        · simp [Multiset.count_cons_of_ne hx, hx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp [ha, Nat.add_comm]
    · rw [Finset.sum_insert ha]
      have ha_t : a ∉ t := fun h => ha (Multiset.mem_toFinset.mpr h)
      rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha_t]
      simp only [zero_add, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      rw [Multiset.count_cons_of_ne hne]

theorem euler_recurrence (m : ℕ) :
    m * q m = ∑ k ∈ Finset.Icc 1 m, sigmaOdd k * q (m - k) := by
  have hLHS : m * q m = ∑ p ∈ Nat.Partition.odds m,
      ∑ u ∈ (Finset.Icc 1 m).filter Odd, p.parts.count u * u := by
    rw [q, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hall_odd : ∀ x ∈ p.parts, Odd x := fun x hx =>
      Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp).2 x hx)
    have hsub : p.parts.toFinset ⊆ (Finset.Icc 1 m).filter Odd := by
      intro x hx
      have hx' := Multiset.mem_toFinset.mp hx
      have hle : x ≤ m := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hx'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hx', hle⟩, hall_odd x hx'⟩
    calc m = p.parts.sum := p.parts_sum.symm
      _ = ∑ x ∈ p.parts.toFinset, p.parts.count x * x :=
          multiset_sum_eq_sum_toFinset_count_mul p.parts
      _ = ∑ x ∈ (Finset.Icc 1 m).filter Odd, p.parts.count x * x := by
          refine Finset.sum_subset hsub fun x _ hx => ?_
          have hx0 : x ∉ p.parts := fun h => hx (Multiset.mem_toFinset.mpr h)
          simp [Multiset.count_eq_zero.mpr hx0]
  have hstep1 : (∑ p ∈ Nat.Partition.odds m, ∑ u ∈ (Finset.Icc 1 m).filter Odd,
      p.parts.count u * u) =
      ∑ u ∈ (Finset.Icc 1 m).filter Odd, ∑ r ∈ Finset.Icc 1 m,
        u * #((Nat.Partition.odds m).filter (fun p => r ≤ p.parts.count u)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have hinner : ∀ p ∈ Nat.Partition.odds m,
        p.parts.count u * u = ∑ r ∈ Finset.Icc 1 m, if r ≤ p.parts.count u then u else 0 := by
      intro p _
      have hc_le : p.parts.count u ≤ m := by
        have hrep : Multiset.replicate (p.parts.count u) u ≤ p.parts :=
          Multiset.le_count_iff_replicate_le.mp le_rfl
        have h1 : p.parts.count u * u ≤ p.parts.sum := by
          have := sum_le_sum_of_le hrep
          simpa [Multiset.sum_replicate, smul_eq_mul] using this
        rw [p.parts_sum] at h1
        exact le_trans (Nat.le_mul_of_pos_right _ hu1) h1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      congr 1
      have hfilt : (Finset.Icc 1 m).filter (fun r => r ≤ p.parts.count u) =
          Finset.Icc 1 (p.parts.count u) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]; simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_ur : ∀ u ∈ (Finset.Icc 1 m).filter Odd, ∀ r ∈ Finset.Icc 1 m,
      #((Nat.Partition.odds m).filter (fun p => r ≤ p.parts.count u)) =
        if r * u ≤ m then q (m - r * u) else 0 := by
    intro u hu r _
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have hu_odd : Odd u := (Finset.mem_filter.mp hu).2
    by_cases hle : r * u ≤ m
    · simp only [hle, ↓reduceIte, q]
      refine Finset.card_bij
        (fun p hp =>
          { parts := p.parts - Multiset.replicate r u
            parts_pos := by
              intro x hx
              exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
            parts_sum := by
              have hrep : Multiset.replicate r u ≤ p.parts :=
                Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2
              have hs := congrArg Multiset.sum (add_tsub_cancel_of_le hrep)
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
              omega })
        ?_ ?_ ?_
      · intro p hp
        have hp_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx =>
          hp_odd x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hrep₁ : Multiset.replicate r u ≤ p₁.parts :=
          Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp₁).2
        have hrep₂ : Multiset.replicate r u ≤ p₂.parts :=
          Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp₂).2
        have hparts : p₁.parts - Multiset.replicate r u = p₂.parts - Multiset.replicate r u :=
          congrArg Nat.Partition.parts hEq
        apply Nat.Partition.ext
        rw [← add_tsub_cancel_of_le hrep₁, ← add_tsub_cancel_of_le hrep₂, hparts]
      · intro p' hp'
        let p : Nat.Partition m :=
          { parts := Multiset.replicate r u + p'.parts
            parts_pos := by
              intro x hx
              rcases Multiset.mem_add.mp hx with hx | hx
              · rw [Multiset.eq_of_mem_replicate hx]; exact hu1
              · exact p'.parts_pos hx
            parts_sum := by
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p'.parts_sum]
              omega }
        have hp_mem : p ∈ (Nat.Partition.odds m).filter (fun p => r ≤ p.parts.count u) := by
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
            rcases Multiset.mem_add.mp hx with hx | hx
            · rw [Multiset.eq_of_mem_replicate hx]; exact Nat.not_even_iff_odd.mpr hu_odd
            · exact (Finset.mem_filter.mp hp').2 x hx
          · simp [p]
        refine ⟨p, hp_mem, ?_⟩
        apply Nat.Partition.ext
        simp [p]
    · simp only [hle, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hrep : Multiset.replicate r u ≤ p.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2
      have hs := sum_le_sum_of_le hrep
      simp only [Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
      omega
  rw [hLHS, hstep1]
  have hstep2 : (∑ u ∈ (Finset.Icc 1 m).filter Odd, ∑ r ∈ Finset.Icc 1 m,
      u * #((Nat.Partition.odds m).filter (fun p => r ≤ p.parts.count u))) =
      ∑ u ∈ (Finset.Icc 1 m).filter Odd, ∑ r ∈ Finset.Icc 1 m,
        if r * u ≤ m then u * q (m - r * u) else 0 := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun r hr => ?_
    rw [hcard_ur u hu r hr]
    split_ifs <;> simp
  rw [hstep2]
  have hRHS : (∑ k ∈ Finset.Icc 1 m, sigmaOdd k * q (m - k)) =
      ∑ k ∈ Finset.Icc 1 m, ∑ u ∈ k.divisors.filter Odd, u * q (m - k) :=
    Finset.sum_congr rfl fun k _ => by rw [sigmaOdd, Finset.sum_mul]
  rw [hRHS]
  have hL_eq : (∑ u ∈ (Finset.Icc 1 m).filter Odd, ∑ r ∈ Finset.Icc 1 m,
      if r * u ≤ m then u * q (m - r * u) else 0) =
      ∑ x ∈ (((Finset.Icc 1 m).filter Odd).sigma fun _ => Finset.Icc 1 m).filter
        (fun x => x.2 * x.1 ≤ m), x.1 * q (m - x.2 * x.1) := by
    symm
    rw [Finset.sum_filter, Finset.sum_sigma]
  have hR_eq : (∑ k ∈ Finset.Icc 1 m, ∑ u ∈ k.divisors.filter Odd, u * q (m - k)) =
      ∑ y ∈ (Finset.Icc 1 m).sigma (fun k => k.divisors.filter Odd), y.2 * q (m - y.1) := by
    rw [Finset.sum_sigma']
  rw [hL_eq, hR_eq]
  refine Finset.sum_nbij (fun x => ⟨x.2 * x.1, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxs, hle⟩
    rcases Finset.mem_sigma.mp hxs with ⟨hu, hr⟩
    rcases Finset.mem_filter.mp hu with ⟨huI, huOdd⟩
    rcases Finset.mem_Icc.mp huI with ⟨hu1, _⟩
    rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
    have hpos : 1 ≤ x.2 * x.1 := Nat.mul_pos hr1 hu1
    have hne0 : x.2 * x.1 ≠ 0 := Nat.ne_of_gt hpos
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left x.1 x.2, hne0⟩, huOdd⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hu1 : 1 ≤ x₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Finset.mem_sigma.mp (Finset.mem_filter.mp hx₁).1).1).1).1
    have hfst : x₁.2 * x₁.1 = x₂.2 * x₂.1 := congrArg Sigma.fst hEq
    have hsnd : x₁.1 = x₂.1 := by
      have := congrArg Sigma.snd hEq
      simpa using this
    rw [← hsnd] at hfst
    have hr_eq : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_right hu1 hfst
    exact Sigma.ext hsnd (heq_of_eq hr_eq)
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨hkI, huD⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkm⟩
    rcases Finset.mem_filter.mp huD with ⟨huDiv, huOdd⟩
    rcases Nat.mem_divisors.mp huDiv with ⟨⟨r, hkr⟩, _⟩
    have hu1 : 1 ≤ y.2 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hkr; omega
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hkr; omega
    have hru : r * y.2 = y.1 := by rw [mul_comm]; exact hkr.symm
    have hum : y.2 ≤ m := le_trans (by rw [← hru]; exact Nat.le_mul_of_pos_left _ hr1) hkm
    have hrm : r ≤ m := le_trans (by rw [← hru]; exact Nat.le_mul_of_pos_right _ hu1) hkm
    refine ⟨⟨y.2, r⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hum⟩, huOdd⟩,
         Finset.mem_Icc.mpr ⟨hr1, hrm⟩⟩, ?_⟩
      simpa [hru] using hkm
    · exact Sigma.ext hru (heq_of_eq rfl)
  · intro _ _; rfl

end Arxiv240813346
