module

public import Mathlib

@[expose] public section

/-!
# Proof of Conjecture 2.9 of `arXiv:2603.16004` (Permutation Avoidance Game)

Complete, self-contained Lean 4 proof of `Arxiv260316004.reverse_strategy_wins` (Conjecture 2.9)
and `Arxiv260316004.second_player_wins` from Henning Ulfarsson,
*A Permutation Avoidance Game with Reverse Replies and Monotone Traps* (`arXiv:2603.16004`).

## Proof overview
For any pattern length `k ≥ 2` and any `n ≥ k + (k + 1) ^ 2 * (k - 1) ^ 2 + 1`:
1. Every reachable state after Player II's reply is `Av n F = {σ | ∀ q ∈ F, ¬ Contains σ q}`
   for a reverse-closed finite set `F ⊆ S_k`.
2. If `p` is legal in `Av n F`, pick `σ ∈ Av n F` containing `p`. Partitioning the remaining
   `n - k` entries of `σ` into the `(k + 1) ^ 2` grid cells determined by that copy of `p`,
   pigeonhole and Erdős–Szekeres extract a `k`-element monotone run inside a single cell,
   yielding an `F`-avoiding one-point monotone inflation `inflVal α i₀ inc k` containing `p`
   with `m = k` outside points.
3. Choose an `F`-avoiding one-point monotone inflation `inflVal α i₀ inc k` containing `p` with
   the *minimum* number `m` of outside points.
4. Any embedding of `p` into either `inflVal α i₀ inc k` or its reversal
   `inflVal (reversePattern α) (Fin.rev i₀) (!inc) k` must hit every outside point (otherwise
   deleting one missed outside point strictly decreases `m`).
5. Since every embedding hitting all `m` outside points and `k - m` block points realizes the
   unique pattern `inflVal α i₀ inc (k - m)`, if the reversal also contained `p` then
   `p = reversePattern p`, impossible for `k ≥ 2`.
6. Extending the monotone block of the reversal from `k` to `n - m ≥ k` preserves the set of
   contained length-`k` patterns and yields `τ ∈ Av n (F ∪ {p})` containing `reversePattern p`.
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

/-! ### Section 1: Basic properties of `reversePattern`, `ContainsSeq`, and standardization -/

private lemma reversePattern_apply {k : ℕ} (p : Equiv.Perm (Fin k)) (i : Fin k) :
    reversePattern p i = p (Fin.rev i) := rfl

private lemma reversePattern_reversePattern {k : ℕ} (p : Equiv.Perm (Fin k)) :
    reversePattern (reversePattern p) = p := by
  ext i
  simp [reversePattern]

private lemma reversePattern_ne_self {k : ℕ} (hk : 2 ≤ k) (p : Equiv.Perm (Fin k)) :
    reversePattern p ≠ p := by
  intro h
  have h0 : p (Fin.rev ⟨0, by omega⟩) = p ⟨0, by omega⟩ := by
    have := congrArg (fun q : Equiv.Perm (Fin k) => q ⟨0, by omega⟩) h
    simpa [reversePattern] using this
  have hrev : Fin.rev (⟨0, by omega⟩ : Fin k) = ⟨0, by omega⟩ := p.injective h0
  have hval := congrArg Fin.val hrev
  simp [Fin.val_rev] at hval
  omega

/-- Pattern containment inside an arbitrary sequence into a linear order. -/
private def ContainsSeq {N k : ℕ} {β : Type*} [LinearOrder β] (v : Fin N → β)
    (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin N, StrictMono f ∧ ∀ i j, p i < p j ↔ v (f i) < v (f j)

/-- Standardization of an injective function `v : Fin N → β` into `Equiv.Perm (Fin N)`. -/
private noncomputable def std {N : ℕ} {β : Type*} [LinearOrder β]
    (v : Fin N → β) (hv : Function.Injective v) : Equiv.Perm (Fin N) := by
  classical
  let S : Finset β := Finset.univ.image v
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
  let e : Fin N ≃o S := S.orderIsoOfFin hcard
  refine Equiv.ofBijective
    (fun i => e.symm ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩) ?_
  have hinj : Function.Injective
      (fun i => e.symm ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩) := by
    intro a b hab
    have hsub : (⟨v a, Finset.mem_image_of_mem v (Finset.mem_univ a)⟩ : S) =
        ⟨v b, Finset.mem_image_of_mem v (Finset.mem_univ b)⟩ := e.symm.injective hab
    exact hv (congrArg Subtype.val hsub)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private lemma std_lt_iff {N : ℕ} {β : Type*} [LinearOrder β]
    (v : Fin N → β) (hv : Function.Injective v) (i j : Fin N) :
    std v hv i < std v hv j ↔ v i < v j := by
  classical
  have hcard : (Finset.univ.image v).card = N := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
  let e : Fin N ≃o (Finset.univ.image v) := (Finset.univ.image v).orderIsoOfFin hcard
  change e.symm ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ <
      e.symm ⟨v j, Finset.mem_image_of_mem v (Finset.mem_univ j)⟩ ↔ v i < v j
  rw [OrderIso.lt_iff_lt]
  rfl

private lemma contains_std_iff {N k : ℕ} {β : Type*} [LinearOrder β]
    (v : Fin N → β) (hv : Function.Injective v) (p : Equiv.Perm (Fin k)) :
    Contains (std v hv) p ↔ ContainsSeq v p := by
  constructor
  · rintro ⟨f, hf, hord⟩
    exact ⟨f, hf, fun i j => (hord i j).trans (std_lt_iff v hv (f i) (f j))⟩
  · rintro ⟨f, hf, hord⟩
    exact ⟨f, hf, fun i j => (hord i j).trans (std_lt_iff v hv (f i) (f j)).symm⟩

private lemma containsSeq_congr {N k : ℕ} {β₁ β₂ : Type*} [LinearOrder β₁] [LinearOrder β₂]
    {v₁ : Fin N → β₁} {v₂ : Fin N → β₂} (h : ∀ i j, v₁ i < v₁ j ↔ v₂ i < v₂ j)
    {p : Equiv.Perm (Fin k)} :
    ContainsSeq v₁ p ↔ ContainsSeq v₂ p := by
  constructor <;> rintro ⟨f, hf, hord⟩ <;> exact ⟨f, hf, fun i j => by rw [hord, h]⟩

private lemma containsSeq_comp_strictMono {M N k : ℕ} {β : Type*} [LinearOrder β]
    {v : Fin N → β} {g : Fin M → Fin N} (hg : StrictMono g) {p : Equiv.Perm (Fin k)}
    (h : ContainsSeq (v ∘ g) p) : ContainsSeq v p := by
  rcases h with ⟨f, hf, hord⟩
  exact ⟨g ∘ f, hg.comp hf, hord⟩

private lemma containsSeq_rev_iff {N k : ℕ} {β : Type*} [LinearOrder β]
    (v : Fin N → β) (p : Equiv.Perm (Fin k)) :
    ContainsSeq (fun x => v (Fin.rev x)) p ↔ ContainsSeq v (reversePattern p) := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i => Fin.rev (f (Fin.rev i)), ?_, ?_⟩
    · intro a b hab
      exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
    · intro i j
      simp only [reversePattern_apply]
      exact hord (Fin.rev i) (Fin.rev j)
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i => Fin.rev (f (Fin.rev i)), ?_, ?_⟩
    · intro a b hab
      exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
    · intro i j
      have := hord (Fin.rev i) (Fin.rev j)
      simpa [reversePattern_apply, Fin.rev_rev] using this

private lemma perm_eq_of_lt_iff {k : ℕ} {p q : Equiv.Perm (Fin k)}
    (h : ∀ i j, p i < p j ↔ q i < q j) : p = q := by
  ext i
  have hcard : ∀ (r : Equiv.Perm (Fin k)) (a : Fin k),
      (Finset.univ.filter fun b : Fin k => r b < r a).card = (r a).val := by
    intro r a
    have hbij : (Finset.univ.filter fun b : Fin k => r b < r a).card =
        (Finset.univ.filter fun x : Fin k => x < r a).card := by
      refine Finset.card_bij (fun b _ => r b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb
      · intro b₁ _ b₂ _ hb
        exact r.injective hb
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨r.symm x, by simp [hx], r.apply_symm_apply x⟩
    rw [hbij]
    have hfin : (Finset.univ.filter fun x : Fin k => x < r a) = Finset.Iio (r a) := by
      ext x; simp
    rw [hfin, Fin.card_Iio]
  rw [← hcard p i, ← hcard q i]
  congr 1
  ext j
  simp [h j i]

/-! ### Section 2: One-point monotone inflations `inflVal` -/

/-- The `ℕ`-valued sequence representing the one-point monotone inflation of `α : Perm (Fin (m+1))`
at index `i₀` by a monotone run of length `t` (increasing if `inc = true`, decreasing if
`inc = false`). -/
private def inflVal {m : ℕ} (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1))
    (inc : Bool) (t : ℕ) (x : Fin (m + t)) : ℕ :=
  if h1 : x.val < i₀.val then
    (α ⟨x.val, by omega⟩).val * (t + 1)
  else if h2 : x.val < i₀.val + t then
    (α i₀).val * (t + 1) + if inc then (x.val - i₀.val) else (t - 1 - (x.val - i₀.val))
  else
    (α ⟨x.val - t + 1, by omega⟩).val * (t + 1)

/-- The base index in `Fin (m + 1)` associated with a position `x : Fin (m + t)`. -/
private def inflBase {m : ℕ} (i₀ : Fin (m + 1)) (t : ℕ) (x : Fin (m + t)) : Fin (m + 1) :=
  if h1 : x.val < i₀.val then ⟨x.val, by omega⟩
  else if h2 : x.val < i₀.val + t then i₀
  else ⟨x.val - t + 1, by omega⟩

/-- The intra-block remainder of a position `x : Fin (m + t)` (always `< t + 1`). -/
private def inflRem {m : ℕ} (i₀ : Fin (m + 1)) (inc : Bool) (t : ℕ) (x : Fin (m + t)) : ℕ :=
  if x.val < i₀.val then 0
  else if x.val < i₀.val + t then
    if inc then (x.val - i₀.val) else (t - 1 - (x.val - i₀.val))
  else 0

private lemma inflVal_eq_decomp {m : ℕ} (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1))
    (inc : Bool) (t : ℕ) (x : Fin (m + t)) :
    inflVal α i₀ inc t x = (α (inflBase i₀ t x)).val * (t + 1) + inflRem i₀ inc t x := by
  unfold inflVal inflBase inflRem
  split_ifs <;> omega

private lemma inflRem_lt {m : ℕ} (i₀ : Fin (m + 1)) (inc : Bool) (t : ℕ) (x : Fin (m + t)) :
    inflRem i₀ inc t x < t + 1 := by
  unfold inflRem
  split_ifs <;> omega

private lemma mul_add_lt_mul_add_iff {a b c d M : ℕ} (hc : c < M) (hd : d < M) :
    a * M + c < b * M + d ↔ a < b ∨ (a = b ∧ c < d) := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact Or.inl hab
    · by_cases heq : a = b
      · subst heq
        exact Or.inr ⟨rfl, by omega⟩
      · have hba : b + 1 ≤ a := by omega
        have h1 : (b + 1) * M ≤ a * M := Nat.mul_le_mul_right M hba
        have h2 : b * M + M ≤ a * M := by simpa [Nat.add_mul] using h1
        omega
  · rintro (hab | ⟨rfl, hcd⟩)
    · have h1 : (a + 1) * M ≤ b * M := Nat.mul_le_mul_right M hab
      have h2 : a * M + M ≤ b * M := by simpa [Nat.add_mul] using h1
      omega
    · omega

private lemma inflVal_lt_iff {m : ℕ} (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1))
    (inc : Bool) (t : ℕ) (x y : Fin (m + t)) :
    inflVal α i₀ inc t x < inflVal α i₀ inc t y ↔
      α (inflBase i₀ t x) < α (inflBase i₀ t y) ∨
        (inflBase i₀ t x = inflBase i₀ t y ∧
          (if inc then x.val < y.val else y.val < x.val)) := by
  rw [inflVal_eq_decomp, inflVal_eq_decomp,
    mul_add_lt_mul_add_iff (inflRem_lt i₀ inc t x) (inflRem_lt i₀ inc t y)]
  have heq_iff : (α (inflBase i₀ t x)).val = (α (inflBase i₀ t y)).val ↔
      inflBase i₀ t x = inflBase i₀ t y := by
    constructor
    · intro h; exact α.injective (Fin.ext h)
    · intro h; rw [h]
  rw [Fin.lt_def, heq_iff]
  refine or_congr_right (and_congr_right fun hbase => ?_)
  unfold inflBase at hbase
  unfold inflRem
  split_ifs at hbase ⊢
  all_goals
    try (exfalso; have := congrArg Fin.val hbase; dsimp at this; omega)
  all_goals
    try (have hxy : x.val = y.val := by have := congrArg Fin.val hbase; dsimp at this; omega)
  all_goals omega

private lemma inflVal_injective {m : ℕ} (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1))
    (inc : Bool) (t : ℕ) : Function.Injective (inflVal α i₀ inc t) := by
  intro x y h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : inflVal α i₀ inc t x ≠ inflVal α i₀ inc t y := by
      by_cases hb : inflBase i₀ t x = inflBase i₀ t y
      · cases inc
        · exact ne_of_gt ((inflVal_lt_iff α i₀ false t y x).mpr (Or.inr ⟨hb.symm, hlt⟩))
        · exact ne_of_lt ((inflVal_lt_iff α i₀ true t x y).mpr (Or.inr ⟨hb, hlt⟩))
      · rcases lt_or_gt_of_ne (fun he => hb (α.injective he)) with hα | hα
        · exact ne_of_lt ((inflVal_lt_iff α i₀ inc t x y).mpr (Or.inl hα))
        · exact ne_of_gt ((inflVal_lt_iff α i₀ inc t y x).mpr (Or.inl hα))
    exact hlt' h
  · have hgt' : inflVal α i₀ inc t y ≠ inflVal α i₀ inc t x := by
      by_cases hb : inflBase i₀ t y = inflBase i₀ t x
      · cases inc
        · exact ne_of_gt ((inflVal_lt_iff α i₀ false t x y).mpr (Or.inr ⟨hb.symm, hgt⟩))
        · exact ne_of_lt ((inflVal_lt_iff α i₀ true t y x).mpr (Or.inr ⟨hb, hgt⟩))
      · rcases lt_or_gt_of_ne (fun he => hb (α.injective he)) with hα | hα
        · exact ne_of_lt ((inflVal_lt_iff α i₀ inc t y x).mpr (Or.inl hα))
        · exact ne_of_gt ((inflVal_lt_iff α i₀ inc t x y).mpr (Or.inl hα))
    exact hgt' h.symm

/-- Pointwise reversal identity for `inflVal`. -/
private lemma inflVal_rev {m : ℕ} (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1))
    (inc : Bool) (t : ℕ) (x : Fin (m + t)) :
    inflVal α i₀ inc t (Fin.rev x) =
      inflVal (reversePattern α) (Fin.rev i₀) (!inc) t x := by
  have hxlt : x.val < m + t := x.isLt
  have hi₀lt : i₀.val < m + 1 := i₀.isLt
  have hrevx : (Fin.rev x).val = m + t - 1 - x.val := by rw [Fin.val_rev]; omega
  have hrevi : (Fin.rev i₀).val = m - i₀.val := by rw [Fin.val_rev]; omega
  by_cases h1 : x.val < (Fin.rev i₀).val
  · -- Left outside in reversed = right outside in original
    have hL1 : ¬ (Fin.rev x).val < i₀.val := by omega
    have hL2 : ¬ (Fin.rev x).val < i₀.val + t := by omega
    unfold inflVal
    simp only [hL1, hL2, h1, ↓reduceDIte, reversePattern_apply]
    have hidx : (⟨(Fin.rev x).val - t + 1, by omega⟩ : Fin (m + 1)) = Fin.rev ⟨x.val, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rw [hidx]
  · by_cases h2 : x.val < (Fin.rev i₀).val + t
    · -- Block in reversed = block in original
      have hL1 : ¬ (Fin.rev x).val < i₀.val := by omega
      have hL2 : (Fin.rev x).val < i₀.val + t := by omega
      unfold inflVal
      simp only [hL1, hL2, h1, h2, ↓reduceDIte, reversePattern_apply, Fin.rev_rev]
      cases inc <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    · -- Right outside in reversed = left outside in original
      have hL1 : (Fin.rev x).val < i₀.val := by omega
      unfold inflVal
      simp only [hL1, h1, h2, ↓reduceDIte, reversePattern_apply]
      have hidx : (⟨(Fin.rev x).val, by omega⟩ : Fin (m + 1)) = Fin.rev ⟨x.val - t + 1, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [hidx]

/-- Stability of length-`k` pattern containment under resizing the monotone block to any `t₂ ≥ k`. -/
private lemma containsSeq_inflVal_transfer {m k t₁ t₂ : ℕ}
    (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1)) (inc : Bool)
    (ht₂ : k ≤ t₂) {q : Equiv.Perm (Fin k)}
    (h : ContainsSeq (inflVal α i₀ inc t₁) q) :
    ContainsSeq (inflVal α i₀ inc t₂) q := by
  rcases h with ⟨f, hf, hord⟩
  have hi₀lt : i₀.val < m + 1 := i₀.isLt
  let cnt : Fin k → ℕ := fun j =>
    (Finset.univ.filter fun j' : Fin k =>
      j' < j ∧ i₀.val ≤ (f j').val ∧ (f j').val < i₀.val + t₁).card
  have hcnt_lt : ∀ j : Fin k, cnt j < k := by
    intro j
    have hsub : (Finset.univ.filter fun j' : Fin k =>
        j' < j ∧ i₀.val ≤ (f j').val ∧ (f j').val < i₀.val + t₁) ⊆ Finset.Iio j := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj' ⊢
      exact hj'.1
    calc cnt j ≤ (Finset.Iio j).card := Finset.card_le_card hsub
      _ = j.val := Fin.card_Iio j
      _ < k := j.isLt
  have hcnt_mono : ∀ {a b : Fin k}, a < b → i₀.val ≤ (f a).val → (f a).val < i₀.val + t₁ →
      cnt a < cnt b := by
    intro a b hab ha1 ha2
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      exact ⟨lt_trans hj'.1 hab, hj'.2.1, hj'.2.2⟩
    · intro hsub
      have ha_mem : a ∈ Finset.univ.filter (fun j' : Fin k =>
          j' < b ∧ i₀.val ≤ (f j').val ∧ (f j').val < i₀.val + t₁) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hab, ha1, ha2⟩
      have ha_in := hsub ha_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
      exact lt_irrefl a ha_in.1
  let g : Fin k → Fin (m + t₂) := fun j =>
    if h1 : (f j).val < i₀.val then ⟨(f j).val, by omega⟩
    else if h2 : (f j).val < i₀.val + t₁ then ⟨i₀.val + cnt j, by have := hcnt_lt j; omega⟩
    else ⟨(f j).val - t₁ + t₂, by have := (f j).isLt; omega⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    have hfab : (f a).val < (f b).val := hf hab
    have hfa : (f a).val < m + t₁ := (f a).isLt
    have hfb : (f b).val < m + t₁ := (f b).isLt
    have hca : cnt a < k := hcnt_lt a
    have hcb : cnt b < k := hcnt_lt b
    change (g a).val < (g b).val
    by_cases ha1 : (f a).val < i₀.val
    · by_cases hb1 : (f b).val < i₀.val
      · simp only [g, ha1, hb1, ↓reduceDIte]; exact hfab
      · by_cases hb2 : (f b).val < i₀.val + t₁
        · simp only [g, ha1, hb1, hb2, ↓reduceDIte]; omega
        · simp only [g, ha1, hb1, hb2, ↓reduceDIte]; omega
    · by_cases ha2 : (f a).val < i₀.val + t₁
      · have hb1 : ¬ (f b).val < i₀.val := by omega
        by_cases hb2 : (f b).val < i₀.val + t₁
        · have hcm : cnt a < cnt b := hcnt_mono hab (by omega) ha2
          simp only [g, ha1, ha2, hb1, hb2, ↓reduceDIte]; omega
        · simp only [g, ha1, ha2, hb1, hb2, ↓reduceDIte]; omega
      · have hb1 : ¬ (f b).val < i₀.val := by omega
        have hb2 : ¬ (f b).val < i₀.val + t₁ := by omega
        simp only [g, ha1, ha2, hb1, hb2, ↓reduceDIte]; omega
  have hg_base : ∀ j : Fin k, inflBase i₀ t₂ (g j) = inflBase i₀ t₁ (f j) := by
    intro j
    have hfj : (f j).val < m + t₁ := (f j).isLt
    have hcj : cnt j < k := hcnt_lt j
    by_cases h1 : (f j).val < i₀.val
    · have h1' : (g j).val < i₀.val := by simp only [g, h1, ↓reduceDIte]
      unfold inflBase
      simp only [h1', h1, ↓reduceDIte]
      ext; simp only [g, h1, ↓reduceDIte]
    · by_cases h2 : (f j).val < i₀.val + t₁
      · have h1' : ¬ (g j).val < i₀.val := by simp only [g, h1, h2, ↓reduceDIte]; omega
        have h2' : (g j).val < i₀.val + t₂ := by simp only [g, h1, h2, ↓reduceDIte]; omega
        unfold inflBase
        simp only [h1', h2', h1, h2, ↓reduceDIte]
      · have h1' : ¬ (g j).val < i₀.val := by simp only [g, h1, h2, ↓reduceDIte]; omega
        have h2' : ¬ (g j).val < i₀.val + t₂ := by simp only [g, h1, h2, ↓reduceDIte]; omega
        unfold inflBase
        simp only [h1', h2', h1, h2, ↓reduceDIte]
        ext; simp only [g, h1, h2, ↓reduceDIte]; omega
  refine ⟨g, hg_mono, fun a b => ?_⟩
  rw [hord a b, inflVal_lt_iff, inflVal_lt_iff, hg_base a, hg_base b]
  refine or_congr_right (and_congr_right fun _ => ?_)
  cases inc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => hg_mono (hf.lt_iff_lt.mp h), fun h => hf (hg_mono.lt_iff_lt.mp h)⟩
  · simp only [↓reduceIte]
    exact ⟨fun h => hg_mono (hf.lt_iff_lt.mp h), fun h => hf (hg_mono.lt_iff_lt.mp h)⟩

/-- Position in `Fin (m + t)` of an outside base index `r : Fin (m + 1)` with `r ≠ i₀`. -/
private def outPos {m : ℕ} (i₀ : Fin (m + 1)) (t : ℕ) (r : Fin (m + 1)) (hr : r ≠ i₀) : Fin (m + t) :=
  if h : r.val < i₀.val then ⟨r.val, by omega⟩
  else ⟨r.val + t - 1, by
    have hne : r.val ≠ i₀.val := fun he => hr (Fin.ext he)
    have hrlt : r.val < m + 1 := r.isLt
    omega⟩

private lemma inflBase_outPos {m : ℕ} (i₀ : Fin (m + 1)) (t : ℕ) (r : Fin (m + 1)) (hr : r ≠ i₀) :
    inflBase i₀ t (outPos i₀ t r hr) = r := by
  have hne : r.val ≠ i₀.val := fun h => hr (Fin.ext h)
  have hrlt : r.val < m + 1 := r.isLt
  have hilt : i₀.val < m + 1 := i₀.isLt
  by_cases h : r.val < i₀.val
  · unfold inflBase outPos
    simp only [h, ↓reduceDIte]
  · have h1 : ¬ (r.val + t - 1) < i₀.val := by omega
    have h2 : ¬ (r.val + t - 1) < i₀.val + t := by omega
    unfold inflBase outPos
    simp only [h, h1, h2, ↓reduceDIte]
    ext; dsimp; omega

private lemma outPos_eq_of_inflBase {m : ℕ} (i₀ : Fin (m + 1)) (t : ℕ)
    (x : Fin (m + t)) (r : Fin (m + 1)) (hr : r ≠ i₀) (hx : inflBase i₀ t x = r) :
    x = outPos i₀ t r hr := by
  have hne : r.val ≠ i₀.val := fun h => hr (Fin.ext h)
  have hxlt : x.val < m + t := x.isLt
  have hrlt : r.val < m + 1 := r.isLt
  have hilt : i₀.val < m + 1 := i₀.isLt
  by_cases h1 : x.val < i₀.val
  · unfold inflBase at hx; simp only [h1, ↓reduceDIte] at hx
    have hrv : r.val = x.val := (congrArg Fin.val hx).symm
    have h1r : r.val < i₀.val := by omega
    unfold outPos; simp only [h1r, ↓reduceDIte]; ext; exact hrv.symm
  · by_cases h2 : x.val < i₀.val + t
    · unfold inflBase at hx; simp only [h1, h2, ↓reduceDIte] at hx
      exact (hr hx.symm).elim
    · unfold inflBase at hx; simp only [h1, h2, ↓reduceDIte] at hx
      have hrv : r.val = x.val - t + 1 := (congrArg Fin.val hx).symm
      have h1r : ¬ r.val < i₀.val := by omega
      unfold outPos; simp only [h1r, ↓reduceDIte]; ext; dsimp; omega

/-- If an embedding `f` of `p` into `inflVal α i₀ inc k` hits all `m` outside positions, then
`m ≤ k` and `p` is order-isomorphic to `inflVal α i₀ inc (k - m)`. -/
private lemma containsSeq_inflVal_all_outside {m k : ℕ}
    (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1)) (inc : Bool)
    {p : Equiv.Perm (Fin k)}
    (f : Fin k → Fin (m + k)) (hf : StrictMono f)
    (hord : ∀ i j, p i < p j ↔ inflVal α i₀ inc k (f i) < inflVal α i₀ inc k (f j))
    (hall : ∀ (r : Fin (m + 1)) (hr : r ≠ i₀), ∃ j : Fin k, f j = outPos i₀ k r hr) :
    ∃ hmk : m + (k - m) = k,
      ∀ a b : Fin k, p a < p b ↔
        inflVal α i₀ inc (k - m) (Fin.cast hmk.symm a) <
          inflVal α i₀ inc (k - m) (Fin.cast hmk.symm b) := by
  have hi₀lt : i₀.val < m + 1 := i₀.isLt
  let outsideSet : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k => inflBase i₀ k (f j) ≠ i₀
  let blockSet : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k => inflBase i₀ k (f j) = i₀
  have hout_card : outsideSet.card = m := by
    have hbij : outsideSet.card = (Finset.univ.erase i₀).card := by
      refine Finset.card_bij (fun j _ => inflBase i₀ k (f j)) ?_ ?_ ?_
      · intro j hj
        simp only [outsideSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [outsideSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have h1 := outPos_eq_of_inflBase i₀ k (f j₁) _ hj₁ rfl
        have h2 := outPos_eq_of_inflBase i₀ k (f j₂) _ hj₁ heq.symm
        exact hf.injective (h1.trans h2.symm)
      · intro r hr
        have hne : r ≠ i₀ := (Finset.mem_erase.mp hr).1
        rcases hall r hne with ⟨j, hj⟩
        refine ⟨j, ?_, ?_⟩
        · simp only [outsideSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hj, inflBase_outPos i₀ k r hne]
          exact hne
        · rw [hj, inflBase_outPos i₀ k r hne]
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    omega
  have hpart : outsideSet.card + blockSet.card = k := by
    have hdisj : Disjoint outsideSet blockSet := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [outsideSet, blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hj1 hj2
    have hunion : outsideSet ∪ blockSet = Finset.univ := by
      ext j
      simp only [outsideSet, blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ne_or_eq _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hm_le : m ≤ k := by omega
  have hblock_card : blockSet.card = k - m := by omega
  have hmk : m + (k - m) = k := by omega
  let cnt : Fin k → ℕ := fun j =>
    (Finset.univ.filter fun j' : Fin k => j' < j ∧ inflBase i₀ k (f j') = i₀).card
  have hcnt_lt : ∀ j : Fin k, inflBase i₀ k (f j) = i₀ → cnt j < k - m := by
    intro j hj
    have hlt : (Finset.univ.filter fun j' : Fin k => j' < j ∧ inflBase i₀ k (f j') = i₀) ⊂
        blockSet := by
      refine ⟨?_, ?_⟩
      · intro j' hj'
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
        exact hj'.2
      · intro hsub
        have hj_mem : j ∈ blockSet := by
          simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
        have := hsub hj_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact lt_irrefl j this.1
    rw [← hblock_card]
    exact Finset.card_lt_card hlt
  have hcnt_mono : ∀ {a b : Fin k}, a < b → inflBase i₀ k (f a) = i₀ → cnt a < cnt b := by
    intro a b hab ha
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      exact ⟨lt_trans hj'.1 hab, hj'.2⟩
    · intro hsub
      have ha_mem : a ∈ Finset.univ.filter (fun j' : Fin k =>
          j' < b ∧ inflBase i₀ k (f j') = i₀) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hab, ha⟩
      have := hsub ha_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact lt_irrefl a this.1
  have hblock_iff : ∀ j : Fin k,
      inflBase i₀ k (f j) = i₀ ↔ (i₀.val ≤ (f j).val ∧ (f j).val < i₀.val + k) := by
    intro j
    have hfj : (f j).val < m + k := (f j).isLt
    unfold inflBase
    split_ifs with h1 h2
    · constructor
      · intro he; have := congrArg Fin.val he; dsimp at this; omega
      · omega
    · exact ⟨fun _ => ⟨by omega, h2⟩, fun _ => rfl⟩
    · constructor
      · intro he; have := congrArg Fin.val he; dsimp at this; omega
      · omega
  let g : Fin k → Fin (m + (k - m)) := fun j =>
    if h1 : (f j).val < i₀.val then ⟨(f j).val, by omega⟩
    else if h2 : (f j).val < i₀.val + k then
      ⟨i₀.val + cnt j, by
        have := hcnt_lt j ((hblock_iff j).mpr ⟨by omega, h2⟩)
        omega⟩
    else ⟨(f j).val - k + (k - m), by have := (f j).isLt; omega⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    have hfab : (f a).val < (f b).val := hf hab
    have hfa : (f a).val < m + k := (f a).isLt
    have hfb : (f b).val < m + k := (f b).isLt
    change (g a).val < (g b).val
    by_cases ha1 : (f a).val < i₀.val
    · by_cases hb1 : (f b).val < i₀.val
      · simp only [g, ha1, hb1, ↓reduceDIte]; exact hfab
      · by_cases hb2 : (f b).val < i₀.val + k
        · simp only [g, ha1, hb1, hb2, ↓reduceDIte]; omega
        · simp only [g, ha1, hb1, hb2, ↓reduceDIte]; omega
    · by_cases ha2 : (f a).val < i₀.val + k
      · have hca : cnt a < k - m := hcnt_lt a ((hblock_iff a).mpr ⟨by omega, ha2⟩)
        have hb1 : ¬ (f b).val < i₀.val := by omega
        by_cases hb2 : (f b).val < i₀.val + k
        · have hcm : cnt a < cnt b := hcnt_mono hab ((hblock_iff a).mpr ⟨by omega, ha2⟩)
          simp only [g, ha1, ha2, hb1, hb2, ↓reduceDIte]; omega
        · simp only [g, ha1, ha2, hb1, hb2, ↓reduceDIte]; omega
      · have hb1 : ¬ (f b).val < i₀.val := by omega
        have hb2 : ¬ (f b).val < i₀.val + k := by omega
        simp only [g, ha1, ha2, hb1, hb2, ↓reduceDIte]; omega
  have hg_eq : ∀ j : Fin k, g j = Fin.cast hmk.symm j := by
    have hval_eq : ∀ j : Fin k, (g j).val = j.val := by
      have hge : ∀ n : ℕ, ∀ (j : Fin k), j.val = n → n ≤ (g j).val := by
        intro n
        induction n with
        | zero => intro j _; omega
        | succ n ih =>
          intro j hj
          have hjlt : j.val < k := j.isLt
          let j' : Fin k := ⟨n, by omega⟩
          have h1 : n ≤ (g j').val := ih j' rfl
          have hlt : j' < j := Fin.lt_def.mpr (by dsimp [j']; omega)
          have h2 : (g j').val < (g j).val := hg_mono hlt
          omega
      have hle : ∀ n : ℕ, ∀ (j : Fin k), k - 1 - j.val = n → (g j).val ≤ j.val := by
        intro n
        induction n with
        | zero =>
          intro j hj
          have hjlt : j.val < k := j.isLt
          have hglt : (g j).val < m + (k - m) := (g j).isLt
          omega
        | succ n ih =>
          intro j hj
          have hjlt : j.val < k := j.isLt
          let j' : Fin k := ⟨j.val + 1, by omega⟩
          have h1 : (g j').val ≤ j'.val := ih j' (by dsimp [j']; omega)
          have hlt : j < j' := Fin.lt_def.mpr (by dsimp [j']; omega)
          have h2 : (g j).val < (g j').val := hg_mono hlt
          dsimp [j'] at h1 h2
          omega
      intro j
      exact le_antisymm (hle (k - 1 - j.val) j rfl) (hge j.val j rfl)
    intro j
    ext
    simpa using hval_eq j
  have hg_base : ∀ j : Fin k, inflBase i₀ (k - m) (g j) = inflBase i₀ k (f j) := by
    intro j
    have hfj : (f j).val < m + k := (f j).isLt
    by_cases h1 : (f j).val < i₀.val
    · have h1' : (g j).val < i₀.val := by simp only [g, h1, ↓reduceDIte]
      unfold inflBase
      simp only [h1', h1, ↓reduceDIte]
      ext; simp only [g, h1, ↓reduceDIte]
    · by_cases h2 : (f j).val < i₀.val + k
      · have hcj : cnt j < k - m := hcnt_lt j ((hblock_iff j).mpr ⟨by omega, h2⟩)
        have h1' : ¬ (g j).val < i₀.val := by simp only [g, h1, h2, ↓reduceDIte]; omega
        have h2' : (g j).val < i₀.val + (k - m) := by simp only [g, h1, h2, ↓reduceDIte]; omega
        unfold inflBase
        simp only [h1', h2', h1, h2, ↓reduceDIte]
      · have h1' : ¬ (g j).val < i₀.val := by simp only [g, h1, h2, ↓reduceDIte]; omega
        have h2' : ¬ (g j).val < i₀.val + (k - m) := by simp only [g, h1, h2, ↓reduceDIte]; omega
        unfold inflBase
        simp only [h1', h2', h1, h2, ↓reduceDIte]
        ext; simp only [g, h1, h2, ↓reduceDIte]; omega
  refine ⟨hmk, fun a b => ?_⟩
  rw [hord a b, ← hg_eq a, ← hg_eq b, inflVal_lt_iff, inflVal_lt_iff, hg_base a, hg_base b]
  refine or_congr_right (and_congr_right fun _ => ?_)
  cases inc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => hg_mono (hf.lt_iff_lt.mp h), fun h => hf (hg_mono.lt_iff_lt.mp h)⟩
  · simp only [↓reduceIte]
    exact ⟨fun h => hg_mono (hf.lt_iff_lt.mp h), fun h => hf (hg_mono.lt_iff_lt.mp h)⟩

/-- Deleting a single missed outside point `r₀ ≠ i₀` strictly decreases `m`, preserves `F`-avoidance
(via subpermutation containment), and preserves containment of `p`. -/
private lemma containsSeq_inflVal_delete_outside {m k : ℕ}
    (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1)) (inc : Bool)
    {p : Equiv.Perm (Fin k)}
    (f : Fin k → Fin (m + k)) (hf : StrictMono f)
    (hord : ∀ i j, p i < p j ↔ inflVal α i₀ inc k (f i) < inflVal α i₀ inc k (f j))
    (r₀ : Fin (m + 1)) (hr₀ : r₀ ≠ i₀)
    (hmiss : ∀ j : Fin k, f j ≠ outPos i₀ k r₀ hr₀) :
    ∃ (m' : ℕ) (_ : m' < m) (α' : Equiv.Perm (Fin (m' + 1))) (i₀' : Fin (m' + 1)),
      (∀ q : Equiv.Perm (Fin k),
        ContainsSeq (inflVal α' i₀' inc k) q → ContainsSeq (inflVal α i₀ inc k) q) ∧
      ContainsSeq (inflVal α' i₀' inc k) p := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    exact hr₀ (Fin.ext (by have := r₀.isLt; have := i₀.isLt; omega))
  let m' : ℕ := m - 1
  have hm_eq : m' + 1 = m := by omega
  let emb : Fin (m' + 1) → Fin (m + 1) := fun x => r₀.succAbove (Fin.cast hm_eq x)
  have hemb_mono : StrictMono emb := fun a b hab =>
    Fin.succAbove_lt_succAbove_iff.mpr (Fin.lt_def.mpr hab)
  have hemb_inj : Function.Injective (fun x => α (emb x)) :=
    α.injective.comp hemb_mono.injective
  let α' : Equiv.Perm (Fin (m' + 1)) := std (fun x => α (emb x)) hemb_inj
  rcases Fin.exists_succAbove_eq hr₀.symm with ⟨i₀_raw, hi₀_raw⟩
  let i₀' : Fin (m' + 1) := Fin.cast hm_eq.symm i₀_raw
  have hi₀'_eq : emb i₀' = i₀ := by
    dsimp only [emb, i₀']
    rw [Fin.cast_cast, Fin.cast_eq_self]
    exact hi₀_raw
  have hmk_eq : m' + k + 1 = m + k := by omega
  let skip : Fin (m' + k) → Fin (m + k) :=
    fun x => Fin.cast hmk_eq ((Fin.cast hmk_eq.symm (outPos i₀ k r₀ hr₀)).succAbove x)
  have hskip_mono : StrictMono skip := fun a b hab => by
    change ((Fin.cast hmk_eq.symm (outPos i₀ k r₀ hr₀)).succAbove a).val <
      ((Fin.cast hmk_eq.symm (outPos i₀ k r₀ hr₀)).succAbove b).val
    exact Fin.succAbove_lt_succAbove_iff.mpr hab
  have hsucc_val : ∀ {N : ℕ} (q : Fin (N + 1)) (z : Fin N),
      (q.succAbove z).val = if z.val < q.val then z.val else z.val + 1 := by
    intro N q z
    by_cases h : z.val < q.val
    · simp only [h, ↓reduceIte, Fin.succAbove_of_castSucc_lt q z (Fin.lt_def.mpr h)]; rfl
    · simp only [h, ↓reduceIte, Fin.succAbove_of_le_castSucc q z (Fin.le_def.mpr (show q.val ≤ z.val by omega))]; rfl
  have hbase_skip : ∀ x : Fin (m' + k),
      inflBase i₀ k (skip x) = emb (inflBase i₀' k x) := by
    intro x
    have hi₀_val : i₀.val = (emb i₀').val := congrArg Fin.val hi₀'_eq.symm
    have hr₀_ne : r₀.val ≠ i₀.val := fun h => hr₀ (Fin.ext h)
    have hr₀lt : r₀.val < m + 1 := r₀.isLt
    have hi₀lt : i₀.val < m + 1 := i₀.isLt
    have hxlt : x.val < m' + k := x.isLt
    have hpos_val : (outPos i₀ k r₀ hr₀).val =
        if r₀.val < i₀.val then r₀.val else r₀.val + k - 1 := by
      unfold outPos; split_ifs <;> rfl
    have hskip_val : (skip x).val =
        if x.val < (outPos i₀ k r₀ hr₀).val then x.val else x.val + 1 := by
      simpa [skip] using hsucc_val (Fin.cast hmk_eq.symm (outPos i₀ k r₀ hr₀)) x
    have hemb_val : ∀ y : Fin (m' + 1), (emb y).val =
        if y.val < r₀.val then y.val else y.val + 1 := by
      intro y
      simpa [emb] using hsucc_val r₀ (Fin.cast hm_eq y)
    have hi₀'_val : i₀'.val = if i₀.val < r₀.val then i₀.val else i₀.val - 1 := by
      have h1 := hemb_val i₀'
      rw [← hi₀_val] at h1
      split_ifs at h1 ⊢ <;> omega
    ext
    rw [hemb_val]
    unfold inflBase
    split_ifs at hpos_val hskip_val hi₀'_val ⊢
    all_goals dsimp at *; omega
  have hskip_ord : ∀ x y : Fin (m' + k),
      inflVal α' i₀' inc k x < inflVal α' i₀' inc k y ↔
        inflVal α i₀ inc k (skip x) < inflVal α i₀ inc k (skip y) := by
    intro x y
    rw [inflVal_lt_iff, inflVal_lt_iff, hbase_skip x, hbase_skip y]
    have hα' : α' (inflBase i₀' k x) < α' (inflBase i₀' k y) ↔
        α (emb (inflBase i₀' k x)) < α (emb (inflBase i₀' k y)) :=
      std_lt_iff (fun z => α (emb z)) hemb_inj _ _
    have heq' : emb (inflBase i₀' k x) = emb (inflBase i₀' k y) ↔
        inflBase i₀' k x = inflBase i₀' k y :=
      hemb_mono.injective.eq_iff
    rw [hα', heq']
    refine or_congr_right (and_congr_right fun _ => ?_)
    cases inc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => hskip_mono h, fun h => hskip_mono.lt_iff_lt.mp h⟩
    · simp only [↓reduceIte]
      exact ⟨fun h => hskip_mono h, fun h => hskip_mono.lt_iff_lt.mp h⟩
  refine ⟨m', by omega, α', i₀', ?_, ?_⟩
  · intro q hq
    exact containsSeq_comp_strictMono hskip_mono ((containsSeq_congr hskip_ord).mp hq)
  · have hex : ∀ j : Fin k, ∃ x : Fin (m' + k), skip x = f j := by
      intro j
      have hne : Fin.cast hmk_eq.symm (f j) ≠ Fin.cast hmk_eq.symm (outPos i₀ k r₀ hr₀) := by
        intro h
        exact hmiss j (Fin.ext (by simpa using congrArg Fin.val h))
      rcases Fin.exists_succAbove_eq hne with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      dsimp only [skip]
      rw [hx]
      ext; rfl
    choose f' hf' using hex
    have hf'_mono : StrictMono f' := fun a b hab =>
      hskip_mono.lt_iff_lt.mp (by rw [hf' a, hf' b]; exact hf hab)
    refine ⟨f', hf'_mono, fun a b => ?_⟩
    rw [hord a b, ← hf' a, ← hf' b, hskip_ord]

/-! ### Section 3: Erdős–Szekeres and initial one-point inflation extraction -/

/-- Self-contained pigeonhole principle on finite fibers. -/
private lemma pigeonhole_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (g : α → β) (hmaps : ∀ x ∈ s, g x ∈ t)
    (B : ℕ) (hcard : t.card * B < s.card) :
    ∃ y ∈ t, B < (s.filter fun x => g x = y).card := by
  by_contra hall
  push Not at hall
  have hsum : s.card = ∑ y ∈ t, (s.filter fun x => g x = y).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle : ∑ y ∈ t, (s.filter fun x => g x = y).card ≤ ∑ _y ∈ t, B :=
    Finset.sum_le_sum fun y hy => hall y hy
  simp only [Finset.sum_const, smul_eq_mul] at hle
  omega

/-- Classical Erdős–Szekeres theorem on a finite subset of `Fin n`. -/
private lemma erdos_szekeres {n k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (hA : (k - 1) ^ 2 < A.card) :
    ∃ M : Finset (Fin n), M ⊆ A ∧ M.card = k ∧
      ∃ inc : Bool, ∀ x ∈ M, ∀ y ∈ M, x < y → if inc then σ x < σ y else σ y < σ x := by
  classical
  by_contra hno
  let incSets (x : Fin n) : Finset (Finset (Fin n)) :=
    A.powerset.filter fun S =>
      x ∈ S ∧ (∀ z ∈ S, z ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → σ a < σ b
  let decSets (x : Fin n) : Finset (Finset (Fin n)) :=
    A.powerset.filter fun S =>
      x ∈ S ∧ (∀ z ∈ S, z ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → σ b < σ a
  let lis (x : Fin n) : ℕ := (incSets x).sup Finset.card
  let lds (x : Fin n) : ℕ := (decSets x).sup Finset.card
  have hsing_inc : ∀ x ∈ A, {x} ∈ incSets x := by
    intro x hx
    simp only [incSets, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
      Finset.mem_singleton, true_and]
    refine ⟨hx, fun z hz => by rw [hz], fun a ha b hb hab => ?_⟩
    rw [ha, hb] at hab; exact (lt_irrefl _ hab).elim
  have hsing_dec : ∀ x ∈ A, {x} ∈ decSets x := by
    intro x hx
    simp only [decSets, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
      Finset.mem_singleton, true_and]
    refine ⟨hx, fun z hz => by rw [hz], fun a ha b hb hab => ?_⟩
    rw [ha, hb] at hab; exact (lt_irrefl _ hab).elim
  have hlis_pos : ∀ x ∈ A, 1 ≤ lis x := fun x hx =>
    le_trans (by simp) (Finset.le_sup (f := Finset.card) (hsing_inc x hx))
  have hlds_pos : ∀ x ∈ A, 1 ≤ lds x := fun x hx =>
    le_trans (by simp) (Finset.le_sup (f := Finset.card) (hsing_dec x hx))
  have hlis_lt : ∀ x ∈ A, lis x < k := by
    intro x hx
    rcases Finset.exists_mem_eq_sup (incSets x) ⟨{x}, hsing_inc x hx⟩ Finset.card with ⟨S, hS, hSc⟩
    dsimp only [lis]
    rw [hSc]
    by_contra hge
    have hkS : k ≤ S.card := by omega
    rcases Finset.exists_subset_card_eq hkS with ⟨M, hMS, hMc⟩
    simp only [incSets, Finset.mem_filter, Finset.mem_powerset] at hS
    exact hno ⟨M, hMS.trans hS.1, hMc, true, fun a ha b hb hab =>
      hS.2.2.2 a (hMS ha) b (hMS hb) hab⟩
  have hlds_lt : ∀ x ∈ A, lds x < k := by
    intro x hx
    rcases Finset.exists_mem_eq_sup (decSets x) ⟨{x}, hsing_dec x hx⟩ Finset.card with ⟨S, hS, hSc⟩
    dsimp only [lds]
    rw [hSc]
    by_contra hge
    have hkS : k ≤ S.card := by omega
    rcases Finset.exists_subset_card_eq hkS with ⟨M, hMS, hMc⟩
    simp only [decSets, Finset.mem_filter, Finset.mem_powerset] at hS
    exact hno ⟨M, hMS.trans hS.1, hMc, false, fun a ha b hb hab =>
      hS.2.2.2 a (hMS ha) b (hMS hb) hab⟩
  let box : Finset (ℕ × ℕ) := Finset.range (k - 1) ×ˢ Finset.range (k - 1)
  have hbox_card : box.card * 1 < A.card := by
    simp only [box, Finset.card_product, Finset.card_range, mul_one]
    have : (k - 1) * (k - 1) = (k - 1) ^ 2 := by ring
    omega
  have hmaps : ∀ x ∈ A, (lis x - 1, lds x - 1) ∈ box := by
    intro x hx
    have h1 := hlis_pos x hx; have h2 := hlis_lt x hx
    have h3 := hlds_pos x hx; have h4 := hlds_lt x hx
    simp only [box, Finset.mem_product, Finset.mem_range]
    omega
  rcases pigeonhole_fiber A box (fun x => (lis x - 1, lds x - 1)) hmaps 1 hbox_card with
    ⟨⟨a, b⟩, _, hfib⟩
  rcases Finset.one_lt_card.mp hfib with ⟨x, hx, y, hy, hxy⟩
  simp only [Finset.mem_filter] at hx hy
  have hliseq : lis x = lis y := by
    have h1 := hlis_pos x hx.1; have h2 := hlis_pos y hy.1
    have h3 : lis x - 1 = lis y - 1 := congrArg Prod.fst (hx.2.trans hy.2.symm)
    omega
  have hldseq : lds x = lds y := by
    have h1 := hlds_pos x hx.1; have h2 := hlds_pos y hy.1
    have h3 : lds x - 1 = lds y - 1 := congrArg Prod.snd (hx.2.trans hy.2.symm)
    omega
  have hstep : ∀ u v : Fin n, u ∈ A → v ∈ A → u < v → lis u = lis v → lds u = lds v → False := by
    intro u v hu hv huv hli hld
    have hσne : σ u ≠ σ v := fun h => ne_of_lt huv (σ.injective h)
    rcases lt_or_gt_of_ne hσne with hlt | hgt
    · rcases Finset.exists_mem_eq_sup (incSets u) ⟨{u}, hsing_inc u hu⟩ Finset.card with
        ⟨S, hS, hSc⟩
      have hS' := hS
      simp only [incSets, Finset.mem_filter, Finset.mem_powerset] at hS'
      have hv_not : v ∉ S := fun h => not_le_of_gt huv (hS'.2.2.1 v h)
      have hmem : insert v S ∈ incSets v := by
        simp only [incSets, Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff,
          Finset.mem_insert, true_or, true_and]
        refine ⟨⟨hv, hS'.1⟩, ?_, ?_⟩
        · intro z hz
          rcases hz with rfl | hz
          · exact le_rfl
          · exact le_trans (hS'.2.2.1 z hz) (le_of_lt huv)
        · intro a ha b hb hab
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (lt_irrefl _ hab).elim
          · exfalso; exact not_lt_of_ge (le_trans (hS'.2.2.1 b hb) (le_of_lt huv)) hab
          · have hau : a ≤ u := hS'.2.2.1 a ha
            rcases eq_or_lt_of_le hau with rfl | hau'
            · exact hlt
            · exact lt_trans (hS'.2.2.2 a ha u hS'.2.1 hau') hlt
          · exact hS'.2.2.2 a ha b hb hab
      have hle : (insert v S).card ≤ lis v := Finset.le_sup (f := Finset.card) hmem
      rw [Finset.card_insert_of_notMem hv_not] at hle
      have hlu : lis u = S.card := hSc
      omega
    · rcases Finset.exists_mem_eq_sup (decSets u) ⟨{u}, hsing_dec u hu⟩ Finset.card with
        ⟨S, hS, hSc⟩
      have hS' := hS
      simp only [decSets, Finset.mem_filter, Finset.mem_powerset] at hS'
      have hv_not : v ∉ S := fun h => not_le_of_gt huv (hS'.2.2.1 v h)
      have hmem : insert v S ∈ decSets v := by
        simp only [decSets, Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff,
          Finset.mem_insert, true_or, true_and]
        refine ⟨⟨hv, hS'.1⟩, ?_, ?_⟩
        · intro z hz
          rcases hz with rfl | hz
          · exact le_rfl
          · exact le_trans (hS'.2.2.1 z hz) (le_of_lt huv)
        · intro a ha b hb hab
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (lt_irrefl _ hab).elim
          · exfalso; exact not_lt_of_ge (le_trans (hS'.2.2.1 b hb) (le_of_lt huv)) hab
          · have hau : a ≤ u := hS'.2.2.1 a ha
            rcases eq_or_lt_of_le hau with rfl | hau'
            · exact hgt
            · exact lt_trans hgt (hS'.2.2.2 a ha u hS'.2.1 hau')
          · exact hS'.2.2.2 a ha b hb hab
      have hle : (insert v S).card ≤ lds v := Finset.le_sup (f := Finset.card) hmem
      rw [Finset.card_insert_of_notMem hv_not] at hle
      have hlu : lds u = S.card := hSc
      omega
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hstep x y hx.1 hy.1 hlt hliseq hldseq
  · exact hstep y x hy.1 hx.1 hgt hliseq.symm hldseq.symm

/-- From any `σ : Perm (Fin n)` containing `p : Perm (Fin k)` with
`n ≥ k + (k + 1) ^ 2 * (k - 1) ^ 2 + 1`, extract a one-point monotone inflation of length `2k`
(`m = k`) that is a subpermutation of `σ` and contains `p`. -/
private lemma exists_initial_inflation {n k : ℕ} (hk : 1 ≤ k)
    (hn : k + (k + 1) ^ 2 * (k - 1) ^ 2 + 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) (hp : Contains σ p) :
    ∃ (α : Equiv.Perm (Fin (k + 1))) (i₀ : Fin (k + 1)) (inc : Bool),
      (∀ q : Equiv.Perm (Fin k), ContainsSeq (inflVal α i₀ inc k) q → Contains σ q) ∧
      ContainsSeq (inflVal α i₀ inc k) p := by
  classical
  rcases hp with ⟨f, hf, hord⟩
  let I : Finset (Fin n) := Finset.univ.image f
  have hI_card : I.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  let R : Finset (Fin n) := Finset.univ \ I
  have hR_card : R.card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hI_card]
  let hx_coord (x : Fin n) : ℕ := (Finset.univ.filter fun a : Fin k => f a < x).card
  let vy_coord (x : Fin n) : ℕ := (Finset.univ.filter fun a : Fin k => σ (f a) < σ x).card
  let grid : Finset (ℕ × ℕ) := Finset.range (k + 1) ×ˢ Finset.range (k + 1)
  have hgrid_card : grid.card * (k - 1) ^ 2 < R.card := by
    have hgc : grid.card = (k + 1) ^ 2 := by
      simp only [grid, Finset.card_product, Finset.card_range]; ring
    rw [hgc, hR_card]
    omega
  have hmaps : ∀ x ∈ R, (hx_coord x, vy_coord x) ∈ grid := by
    intro x _
    simp only [grid, Finset.mem_product, Finset.mem_range, hx_coord, vy_coord]
    have h1 : (Finset.univ.filter fun a : Fin k => f a < x).card ≤ k :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    have h2 : (Finset.univ.filter fun a : Fin k => σ (f a) < σ x).card ≤ k :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  rcases pigeonhole_fiber R grid (fun x => (hx_coord x, vy_coord x)) hmaps ((k - 1) ^ 2)
      hgrid_card with ⟨⟨rc, cc⟩, _, hcell⟩
  let C : Finset (Fin n) := R.filter fun x => (hx_coord x, vy_coord x) = (rc, cc)
  rcases erdos_szekeres hk σ C hcell with ⟨M, hMC, hM_card, inc, hM_mono⟩
  have hM_sub_R : M ⊆ R := hMC.trans (Finset.filter_subset _ _)
  have hdisj : Disjoint I M := by
    rw [Finset.disjoint_left]
    intro x hxI hxM
    have hxR := hM_sub_R hxM
    simp only [R, Finset.mem_sdiff] at hxR
    exact hxR.2 hxI
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  rcases hM_ne with ⟨x₀, hx₀⟩
  have hcell_x : ∀ x ∈ M, ∀ a : Fin k,
      (f a < x ↔ f a < x₀) ∧ (σ (f a) < σ x ↔ σ (f a) < σ x₀) := by
    intro x hx a
    have hMx : (hx_coord x, vy_coord x) = (rc, cc) := (Finset.mem_filter.mp (hMC hx)).2
    have hMx₀ : (hx_coord x₀, vy_coord x₀) = (rc, cc) := (Finset.mem_filter.mp (hMC hx₀)).2
    have hxeq : hx_coord x = hx_coord x₀ := congrArg Prod.fst (hMx.trans hMx₀.symm)
    have hyeq : vy_coord x = vy_coord x₀ := congrArg Prod.snd (hMx.trans hMx₀.symm)
    constructor
    · have hdown : ∀ y : Fin n, ∀ b : Fin k, f b < y ↔ b.val < hx_coord y := by
        intro y b
        have hset : Finset.univ.filter (fun c : Fin k => f c < y) =
            Finset.univ.filter (fun c : Fin k => c.val < hx_coord y) := by
          have h1 : ∀ c₁ c₂ : Fin k, c₁ < c₂ → f c₂ < y → f c₁ < y :=
            fun c₁ c₂ h12 h2 => lt_trans (hf h12) h2
          by_cases hex : ∃ c : Fin k, ¬ (f c < y)
          · let bad : Finset (Fin k) := Finset.univ.filter fun c : Fin k => ¬ f c < y
            have hbad_ne : bad.Nonempty := by
              rcases hex with ⟨c, hc⟩
              exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
            let c₀ : Fin k := bad.min' hbad_ne
            have hc₀_ge : ¬ f c₀ < y := (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
            have heq_set : Finset.univ.filter (fun c : Fin k => f c < y) =
                Finset.univ.filter (fun c : Fin k => c.val < c₀.val) := by
              ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hcy
                by_contra hge
                rcases eq_or_lt_of_le (Fin.le_def.mpr (show c₀.val ≤ c.val by omega)) with rfl | hlt
                · exact hc₀_ge hcy
                · exact hc₀_ge (h1 c₀ c hlt hcy)
              · intro hlt
                by_contra hge
                have hmem : c ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hge⟩
                have hle : c₀.val ≤ c.val := Finset.min'_le bad c hmem
                omega
            have hcard_c₀ : hx_coord y = c₀.val := by
              dsimp only [hx_coord]
              rw [heq_set]
              have : Finset.univ.filter (fun c : Fin k => c.val < c₀.val) = Finset.Iio c₀ := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
              rw [this, Fin.card_Iio]
            rw [hcard_c₀]
            exact heq_set
          · push Not at hex
            have heq_all : Finset.univ.filter (fun c : Fin k => f c < y) = Finset.univ := by
              ext c; simp [hex c]
            have hcard_k : hx_coord y = k := by
              dsimp only [hx_coord]; rw [heq_all, Finset.card_fin]
            have heq_all2 : Finset.univ.filter (fun c : Fin k => c.val < k) = Finset.univ := by
              ext c; simp
            rw [hcard_k, heq_all, heq_all2]
        have := Finset.ext_iff.mp hset b
        simpa using this
      rw [hdown x a, hdown x₀ a, hxeq]
    · have hdown : ∀ y : Fin n, ∀ b : Fin k, σ (f b) < σ y ↔ (p b).val < vy_coord y := by
        intro y b
        have hset : Finset.univ.filter (fun c : Fin k => σ (f c) < σ y) =
            Finset.univ.filter (fun c : Fin k => (p c).val < vy_coord y) := by
          have h1 : ∀ c₁ c₂ : Fin k, p c₁ < p c₂ → σ (f c₂) < σ y → σ (f c₁) < σ y :=
            fun c₁ c₂ h12 h2 => lt_trans ((hord c₁ c₂).mp h12) h2
          by_cases hex : ∃ c : Fin k, ¬ (σ (f c) < σ y)
          · let bad : Finset (Fin k) := Finset.univ.filter fun c : Fin k => ¬ σ (f c) < σ y
            let img : Finset (Fin k) := bad.image p
            have himg_ne : img.Nonempty := by
              rcases hex with ⟨c, hc⟩
              exact ⟨p c, Finset.mem_image.mpr
                ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, rfl⟩⟩
            let v₀ : Fin k := img.min' himg_ne
            have hv₀_mem : v₀ ∈ img := Finset.min'_mem img himg_ne
            rcases Finset.mem_image.mp hv₀_mem with ⟨c₀, hc₀, hpc₀⟩
            have hc₀_ge : ¬ σ (f c₀) < σ y := (Finset.mem_filter.mp hc₀).2
            have heq_set : Finset.univ.filter (fun c : Fin k => σ (f c) < σ y) =
                Finset.univ.filter (fun c : Fin k => (p c).val < v₀.val) := by
              ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hcy
                by_contra hge
                have hle : p c₀ ≤ p c := by rw [hpc₀]; exact Fin.le_def.mpr (by omega)
                rcases eq_or_lt_of_le hle with hpeq | hplt
                · rw [p.injective hpeq] at hc₀_ge; exact hc₀_ge hcy
                · exact hc₀_ge (h1 c₀ c hplt hcy)
              · intro hlt
                by_contra hge
                have hmem : p c ∈ img := Finset.mem_image.mpr
                  ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hge⟩, rfl⟩
                have hle : v₀.val ≤ (p c).val := Finset.min'_le img (p c) hmem
                omega
            have hcard_v₀ : vy_coord y = v₀.val := by
              dsimp only [vy_coord]
              rw [heq_set]
              have hbij : (Finset.univ.filter fun c : Fin k => (p c).val < v₀.val).card =
                  (Finset.Iio v₀).card := by
                refine Finset.card_bij (fun c _ => p c) ?_ ?_ ?_
                · intro c hc
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
                    Fin.lt_def] at hc ⊢
                  exact hc
                · intro c₁ _ c₂ _ h; exact p.injective h
                · intro z hz
                  simp only [Finset.mem_Iio, Fin.lt_def] at hz
                  refine ⟨p.symm z, ?_, p.apply_symm_apply z⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
                  exact hz
              rw [hbij, Fin.card_Iio]
            rw [hcard_v₀]
            exact heq_set
          · push Not at hex
            have heq_all : Finset.univ.filter (fun c : Fin k => σ (f c) < σ y) = Finset.univ := by
              ext c; simp [hex c]
            have hcard_k : vy_coord y = k := by
              dsimp only [vy_coord]; rw [heq_all, Finset.card_fin]
            have heq_all2 : Finset.univ.filter (fun c : Fin k => (p c).val < k) = Finset.univ := by
              ext c; simp
            rw [hcard_k, heq_all, heq_all2]
        have := Finset.ext_iff.mp hset b
        simpa using this
      rw [hdown x a, hdown x₀ a, hyeq]
  let S₀ : Finset (Fin n) := insert x₀ I
  have hx₀_notI : x₀ ∉ I := Finset.disjoint_right.mp hdisj hx₀
  have hS₀_card : S₀.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hx₀_notI, hI_card]
  let e₀ : Fin (k + 1) ≃o S₀ := S₀.orderIsoOfFin hS₀_card
  have hσe₀_inj : Function.Injective (fun j : Fin (k + 1) => σ (e₀ j).val) :=
    σ.injective.comp (Subtype.val_injective.comp e₀.injective)
  let α : Equiv.Perm (Fin (k + 1)) := std (fun j => σ (e₀ j).val) hσe₀_inj
  let i₀ : Fin (k + 1) := e₀.symm ⟨x₀, Finset.mem_insert_self x₀ I⟩
  have he₀_i₀ : (e₀ i₀).val = x₀ := by simp [i₀]
  have hi₀lt : i₀.val < k + 1 := i₀.isLt
  let eM : Fin k ≃o M := M.orderIsoOfFin hM_card
  let Φ : Fin (k + k) → Fin n := fun x =>
    if h1 : x.val < i₀.val then (e₀ ⟨x.val, by omega⟩).val
    else if h2 : x.val < i₀.val + k then (eM ⟨x.val - i₀.val, by omega⟩).val
    else (e₀ ⟨x.val - k + 1, by omega⟩).val
  have he₀_in_I : ∀ j : Fin (k + 1), j ≠ i₀ → ∃ a : Fin k, f a = (e₀ j).val := by
    intro j hj
    have hne : (e₀ j).val ≠ x₀ := by
      rw [← he₀_i₀]; exact fun h => hj (e₀.injective (Subtype.ext h))
    have hmem : (e₀ j).val ∈ I := (Finset.mem_insert.mp (e₀ j).2).resolve_left hne
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  have hΦ_mono : StrictMono Φ := by
    intro x y hxy
    have hxlt : x.val < k + k := x.isLt
    have hylt : y.val < k + k := y.isLt
    have hxyv : x.val < y.val := hxy
    by_cases hx1 : x.val < i₀.val
    · by_cases hy1 : y.val < i₀.val
      · simp only [Φ, hx1, hy1, ↓reduceDIte]
        exact e₀.lt_iff_lt.mpr (by show x.val < y.val; exact hxyv)
      · by_cases hy2 : y.val < i₀.val + k
        · simp only [Φ, hx1, hy1, hy2, ↓reduceDIte]
          have hne : (⟨x.val, by omega⟩ : Fin (k + 1)) ≠ i₀ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rcases he₀_in_I ⟨x.val, by omega⟩ hne with ⟨a, ha⟩
          have hlt0 : (e₀ ⟨x.val, by omega⟩).val < x₀ := by
            have := e₀.lt_iff_lt.mpr (show (⟨x.val, by omega⟩ : Fin (k + 1)) < i₀ from hx1)
            change (e₀ ⟨x.val, by omega⟩).val < (e₀ i₀).val at this
            rwa [he₀_i₀] at this
          rw [← ha, (hcell_x (eM ⟨y.val - i₀.val, by omega⟩).val (eM _).2 a).1, ha]
          exact hlt0
        · simp only [Φ, hx1, hy1, hy2, ↓reduceDIte]
          exact e₀.lt_iff_lt.mpr (by show x.val < y.val - k + 1; omega)
    · by_cases hx2 : x.val < i₀.val + k
      · have hy1 : ¬ y.val < i₀.val := by omega
        by_cases hy2 : y.val < i₀.val + k
        · simp only [Φ, hx1, hx2, hy1, hy2, ↓reduceDIte]
          exact eM.lt_iff_lt.mpr (by show x.val - i₀.val < y.val - i₀.val; omega)
        · simp only [Φ, hx1, hx2, hy1, hy2, ↓reduceDIte]
          have hne : (⟨y.val - k + 1, by omega⟩ : Fin (k + 1)) ≠ i₀ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rcases he₀_in_I ⟨y.val - k + 1, by omega⟩ hne with ⟨a, ha⟩
          have hgt0 : x₀ < (e₀ ⟨y.val - k + 1, by omega⟩).val := by
            have := e₀.lt_iff_lt.mpr
              (show i₀ < (⟨y.val - k + 1, by omega⟩ : Fin (k + 1)) by show i₀.val < y.val - k + 1; omega)
            change (e₀ i₀).val < (e₀ ⟨y.val - k + 1, by omega⟩).val at this
            rwa [he₀_i₀] at this
          have hnotlt : ¬ f a < (eM ⟨x.val - i₀.val, by omega⟩).val := by
            rw [(hcell_x (eM _).val (eM _).2 a).1, ha]
            exact not_lt_of_ge (le_of_lt hgt0)
          have hneq : f a ≠ (eM ⟨x.val - i₀.val, by omega⟩).val := by
            intro he
            have h1 : f a ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ a)
            have h2 : f a ∈ M := by rw [he]; exact (eM _).2
            exact Finset.disjoint_left.mp hdisj h1 h2
          rw [← ha]
          exact lt_of_le_of_ne (le_of_not_gt hnotlt) hneq.symm
      · have hy1 : ¬ y.val < i₀.val := by omega
        have hy2 : ¬ y.val < i₀.val + k := by omega
        simp only [Φ, hx1, hx2, hy1, hy2, ↓reduceDIte]
        exact e₀.lt_iff_lt.mpr (by show x.val - k + 1 < y.val - k + 1; omega)
  -- Helper for vertical comparison of any `z ∈ M` against `e₀ j` (`j ≠ i₀`)
  have hcell_lt_M : ∀ (j : Fin (k + 1)) (_ : j ≠ i₀) (z : Fin n) (_ : z ∈ M),
      (σ (e₀ j).val < σ x₀ ↔ σ (e₀ j).val < σ z) ∧ (σ x₀ < σ (e₀ j).val ↔ σ z < σ (e₀ j).val) := by
    intro j hj z hz
    rcases he₀_in_I j hj with ⟨a, ha⟩
    have h1 : σ (f a) < σ z ↔ σ (f a) < σ x₀ := (hcell_x z hz a).2
    have hne_z : σ (f a) ≠ σ z := by
      intro h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem f (Finset.mem_univ a))
        (σ.injective h ▸ hz)
    have hne_0 : σ (f a) ≠ σ x₀ := by
      intro h
      exact hx₀_notI (σ.injective h ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
    rw [ha] at h1 hne_z hne_0
    refine ⟨h1.symm, ?_⟩
    constructor
    · intro h
      rcases lt_or_gt_of_ne hne_z with h' | h'
      · exact (not_lt_of_gt h (h1.mp h')).elim
      · exact h'
    · intro h
      rcases lt_or_gt_of_ne hne_0 with h' | h'
      · exact (not_lt_of_gt h (h1.mpr h')).elim
      · exact h'
  have hΦ_ord : ∀ x y : Fin (k + k),
      inflVal α i₀ inc k x < inflVal α i₀ inc k y ↔ σ (Φ x) < σ (Φ y) := by
    intro x y
    have hxlt : x.val < k + k := x.isLt
    have hylt : y.val < k + k := y.isLt
    rw [inflVal_lt_iff]
    by_cases hx1 : x.val < i₀.val
    · by_cases hy1 : y.val < i₀.val
      · simp only [inflBase, Φ, hx1, hy1, ↓reduceDIte]
        have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
        change (α ⟨x.val, by omega⟩ < α ⟨y.val, by omega⟩ ∨ _) ↔ _
        constructor
        · rintro (h | ⟨he, hlt⟩)
          · exact hstd.mp h
          · have hv := congrArg Fin.val he; dsimp at hv; cases inc <;> simp at hlt <;> omega
        · intro h; exact Or.inl (hstd.mpr h)
      · by_cases hy2 : y.val < i₀.val + k
        · simp only [inflBase, Φ, hx1, hy1, hy2, ↓reduceDIte]
          have hne : (⟨x.val, by omega⟩ : Fin (k + 1)) ≠ i₀ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj ⟨x.val, by omega⟩ i₀
          have hc := (hcell_lt_M ⟨x.val, by omega⟩ hne (eM ⟨y.val - i₀.val, by omega⟩).val (eM _).2).1
          rw [he₀_i₀] at hstd
          simp only [hne, false_and, or_false]
          exact hstd.trans hc
        · simp only [inflBase, Φ, hx1, hy1, hy2, ↓reduceDIte]
          have hne : (⟨x.val, by omega⟩ : Fin (k + 1)) ≠ ⟨y.val - k + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj
            ⟨x.val, by omega⟩ ⟨y.val - k + 1, by omega⟩
          simp only [hne, false_and, or_false]
          exact hstd
    · by_cases hx2 : x.val < i₀.val + k
      · by_cases hy1 : y.val < i₀.val
        · simp only [inflBase, Φ, hx1, hx2, hy1, ↓reduceDIte]
          have hne : i₀ ≠ (⟨y.val, by omega⟩ : Fin (k + 1)) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj i₀ ⟨y.val, by omega⟩
          have hc := (hcell_lt_M ⟨y.val, by omega⟩ hne.symm (eM ⟨x.val - i₀.val, by omega⟩).val (eM _).2).2
          rw [he₀_i₀] at hstd
          simp only [hne, false_and, or_false]
          exact hstd.trans hc
        · by_cases hy2 : y.val < i₀.val + k
          · simp only [inflBase, Φ, hx1, hx2, hy1, hy2, lt_self_iff_false, true_and, false_or, ↓reduceDIte]
            have hM_lt := hM_mono (eM ⟨x.val - i₀.val, by omega⟩).val (eM _).2
              (eM ⟨y.val - i₀.val, by omega⟩).val (eM _).2
            have hM_gt := hM_mono (eM ⟨y.val - i₀.val, by omega⟩).val (eM _).2
              (eM ⟨x.val - i₀.val, by omega⟩).val (eM _).2
            cases inc
            · simp only [Bool.false_eq_true, ↓reduceIte] at hM_lt hM_gt ⊢
              constructor
              · intro h
                exact hM_gt (eM.lt_iff_lt.mpr (by show y.val - i₀.val < x.val - i₀.val; omega))
              · intro h
                by_contra hle
                rcases eq_or_lt_of_le (show x.val ≤ y.val by omega) with heq | hlt
                · have : (⟨x.val - i₀.val, by omega⟩ : Fin k) = ⟨y.val - i₀.val, by omega⟩ := by
                    ext; dsimp; omega
                  rw [this] at h; exact lt_irrefl _ h
                · exact not_lt_of_gt h
                    (hM_lt (eM.lt_iff_lt.mpr (by show x.val - i₀.val < y.val - i₀.val; omega)))
            · simp only [↓reduceIte] at hM_lt hM_gt ⊢
              constructor
              · intro h
                exact hM_lt (eM.lt_iff_lt.mpr (by show x.val - i₀.val < y.val - i₀.val; omega))
              · intro h
                by_contra hle
                rcases eq_or_lt_of_le (show y.val ≤ x.val by omega) with heq | hlt
                · have : (⟨x.val - i₀.val, by omega⟩ : Fin k) = ⟨y.val - i₀.val, by omega⟩ := by
                    ext; dsimp; omega
                  rw [this] at h; exact lt_irrefl _ h
                · exact not_lt_of_gt h
                    (hM_gt (eM.lt_iff_lt.mpr (by show y.val - i₀.val < x.val - i₀.val; omega)))
          · simp only [inflBase, Φ, hx1, hx2, hy1, hy2, ↓reduceDIte]
            have hne : i₀ ≠ (⟨y.val - k + 1, by omega⟩ : Fin (k + 1)) := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj i₀ ⟨y.val - k + 1, by omega⟩
            have hc := (hcell_lt_M ⟨y.val - k + 1, by omega⟩ hne.symm
              (eM ⟨x.val - i₀.val, by omega⟩).val (eM _).2).2
            rw [he₀_i₀] at hstd
            simp only [hne, false_and, or_false]
            exact hstd.trans hc
      · by_cases hy1 : y.val < i₀.val
        · simp only [inflBase, Φ, hx1, hx2, hy1, ↓reduceDIte]
          have hne : (⟨x.val - k + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨y.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj
            ⟨x.val - k + 1, by omega⟩ ⟨y.val, by omega⟩
          simp only [hne, false_and, or_false]
          exact hstd
        · by_cases hy2 : y.val < i₀.val + k
          · simp only [inflBase, Φ, hx1, hx2, hy1, hy2, ↓reduceDIte]
            have hne : (⟨x.val - k + 1, by omega⟩ : Fin (k + 1)) ≠ i₀ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj ⟨x.val - k + 1, by omega⟩ i₀
            have hc := (hcell_lt_M ⟨x.val - k + 1, by omega⟩ hne
              (eM ⟨y.val - i₀.val, by omega⟩).val (eM _).2).1
            rw [he₀_i₀] at hstd
            simp only [hne, false_and, or_false]
            exact hstd.trans hc
          · simp only [inflBase, Φ, hx1, hx2, hy1, hy2, ↓reduceDIte]
            have hstd := std_lt_iff (fun j => σ (e₀ j).val) hσe₀_inj
              ⟨x.val - k + 1, by omega⟩ ⟨y.val - k + 1, by omega⟩
            change (α ⟨x.val - k + 1, by omega⟩ < α ⟨y.val - k + 1, by omega⟩ ∨ _) ↔ _
            constructor
            · rintro (h | ⟨he, hlt⟩)
              · exact hstd.mp h
              · have hv := congrArg Fin.val he; dsimp at hv; cases inc <;> simp at hlt <;> omega
            · intro h; exact Or.inl (hstd.mpr h)
  refine ⟨α, i₀, inc, ?_, ?_⟩
  · intro q hq
    exact containsSeq_comp_strictMono hΦ_mono ((containsSeq_congr hΦ_ord).mp hq)
  · have hg_ne : ∀ a : Fin k,
        e₀.symm ⟨f a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a))⟩ ≠ i₀ := by
      intro a h
      have hval : f a = x₀ := by
        have := congrArg (fun j => (e₀ j).val) h
        simpa [he₀_i₀] using this
      exact hx₀_notI (hval ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
    let g : Fin k → Fin (k + k) := fun a =>
      outPos i₀ k (e₀.symm ⟨f a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a))⟩) (hg_ne a)
    have hg_Φ : ∀ a : Fin k, Φ (g a) = f a := by
      intro a
      let r := e₀.symm ⟨f a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a))⟩
      have hne : r.val ≠ i₀.val := fun h => hg_ne a (Fin.ext h)
      have hrlt : r.val < k + 1 := r.isLt
      have hr_val : (e₀ r).val = f a := by simp [r]
      by_cases h1 : r.val < i₀.val
      · have hgval : g a = ⟨r.val, by omega⟩ := by
          change outPos i₀ k r (hg_ne a) = ⟨r.val, by omega⟩
          unfold outPos; simp only [h1, ↓reduceDIte]
        rw [hgval]
        dsimp only [Φ]
        simp only [h1, ↓reduceDIte]
        rw [← hr_val]
      · have hgval : g a = ⟨r.val + k - 1, by omega⟩ := by
          change outPos i₀ k r (hg_ne a) = ⟨r.val + k - 1, by omega⟩
          unfold outPos; simp only [h1, ↓reduceDIte]
        rw [hgval]
        have h1n : ¬ (r.val + k - 1) < i₀.val := by omega
        have h2n : ¬ (r.val + k - 1) < i₀.val + k := by omega
        dsimp only [Φ]
        simp only [h1n, h2n, ↓reduceDIte]
        have hidx : (⟨r.val + k - 1 - k + 1, by omega⟩ : Fin (k + 1)) = r := by ext; dsimp; omega
        rw [hidx, hr_val]
    have hg_mono : StrictMono g := fun a b hab =>
      hΦ_mono.lt_iff_lt.mp (by rw [hg_Φ a, hg_Φ b]; exact hf hab)
    refine ⟨g, hg_mono, fun a b => ?_⟩
    rw [hΦ_ord, hg_Φ a, hg_Φ b, hord a b]

/-! ### Section 4: The Minimality Theorem (`reverse_reply_legal`) -/

/-- For any `k ≥ 2`, `n ≥ k + (k + 1)^2 * (k - 1)^2 + 1`, reverse-closed `F`, and legal move `p`,
there exists a permutation `τ ∈ Av n (F ∪ {p})` containing `reversePattern p`. -/
private lemma reverse_reply_legal {n k : ℕ} (hk : 2 ≤ k)
    (hn : k + (k + 1) ^ 2 * (k - 1) ^ 2 + 1 ≤ n)
    (F : Set (Equiv.Perm (Fin k)))
    (hF : ∀ q, q ∈ F ↔ reversePattern q ∈ F)
    (p : Equiv.Perm (Fin k))
    (hlegal : ∃ σ : Equiv.Perm (Fin n), (∀ q ∈ F, ¬ Contains σ q) ∧ Contains σ p) :
    ∃ τ : Equiv.Perm (Fin n), (∀ q ∈ F, ¬ Contains τ q) ∧ ¬ Contains τ p ∧
      Contains τ (reversePattern p) := by
  classical
  let Good (m : ℕ) : Prop :=
    ∃ (α : Equiv.Perm (Fin (m + 1))) (i₀ : Fin (m + 1)) (inc : Bool),
      (∀ q ∈ F, ¬ ContainsSeq (inflVal α i₀ inc k) q) ∧
      ContainsSeq (inflVal α i₀ inc k) p
  have hGood_k : Good k := by
    rcases hlegal with ⟨σ, hσF, hσp⟩
    rcases exists_initial_inflation (by omega) hn σ p hσp with ⟨α, i₀, inc, hsub, hp⟩
    exact ⟨α, i₀, inc, fun q hq hcq => hσF q hq (hsub q hcq), hp⟩
  let m : ℕ := Nat.find ⟨k, hGood_k⟩
  have hm_good : Good m := Nat.find_spec ⟨k, hGood_k⟩
  have hm_min : ∀ m' < m, ¬ Good m' := fun m' hlt => Nat.find_min ⟨k, hGood_k⟩ hlt
  have hm_le_k : m ≤ k := Nat.find_min' ⟨k, hGood_k⟩ hGood_k
  rcases hm_good with ⟨α, i₀, inc, hαF, hαp⟩
  have hrαF : ∀ q ∈ F, ¬ ContainsSeq (inflVal (reversePattern α) (Fin.rev i₀) (!inc) k) q := by
    intro q hq hcq
    have h1 : ContainsSeq (fun x => inflVal α i₀ inc k (Fin.rev x)) q :=
      (containsSeq_congr (fun x y => by simp only [inflVal_rev])).mpr hcq
    have h2 : ContainsSeq (inflVal α i₀ inc k) (reversePattern q) :=
      (containsSeq_rev_iff (inflVal α i₀ inc k) q).mp h1
    exact hαF (reversePattern q) ((hF q).mp hq) h2
  have hrα_revp : ContainsSeq (inflVal (reversePattern α) (Fin.rev i₀) (!inc) k) (reversePattern p) := by
    have h1 : ContainsSeq (fun x => inflVal α i₀ inc k (Fin.rev x)) (reversePattern p) := by
      rw [containsSeq_rev_iff, reversePattern_reversePattern]
      exact hαp
    exact (containsSeq_congr (fun x y => by simp only [inflVal_rev])).mp h1
  have hrα_notp : ¬ ContainsSeq (inflVal (reversePattern α) (Fin.rev i₀) (!inc) k) p := by
    intro hcp
    rcases hαp with ⟨f, hf, hford⟩
    rcases hcp with ⟨g, hg, hgord⟩
    have hf_all : ∀ (r : Fin (m + 1)) (hr : r ≠ i₀), ∃ j : Fin k, f j = outPos i₀ k r hr := by
      intro r hr
      by_contra hmiss
      push Not at hmiss
      rcases containsSeq_inflVal_delete_outside α i₀ inc f hf hford r hr hmiss with
        ⟨m', hm', α', i₀', hsub', hp'⟩
      exact hm_min m' hm' ⟨α', i₀', inc, fun q hq hcq => hαF q hq (hsub' q hcq), hp'⟩
    have hg_all : ∀ (r : Fin (m + 1)) (hr : r ≠ Fin.rev i₀),
        ∃ j : Fin k, g j = outPos (Fin.rev i₀) k r hr := by
      intro r hr
      by_contra hmiss
      push Not at hmiss
      rcases containsSeq_inflVal_delete_outside (reversePattern α) (Fin.rev i₀) (!inc) g hg hgord
          r hr hmiss with ⟨m', hm', α', i₀', hsub', hp'⟩
      exact hm_min m' hm' ⟨α', i₀', !inc, fun q hq hcq => hrαF q hq (hsub' q hcq), hp'⟩
    rcases containsSeq_inflVal_all_outside α i₀ inc f hf hford hf_all with ⟨hmk, hpf⟩
    rcases containsSeq_inflVal_all_outside (reversePattern α) (Fin.rev i₀) (!inc) g hg hgord hg_all
      with ⟨_, hpg⟩
    have hpeq : ∀ a b : Fin k, p a < p b ↔ reversePattern p a < reversePattern p b := by
      intro a b
      rw [hpg a b, ← inflVal_rev α i₀ inc (k - m) (Fin.cast hmk.symm a),
        ← inflVal_rev α i₀ inc (k - m) (Fin.cast hmk.symm b)]
      have hcast_rev : ∀ c : Fin k,
          Fin.rev (Fin.cast hmk.symm c) = Fin.cast hmk.symm (Fin.rev c) := by
        intro c; ext; simp only [Fin.val_rev, Fin.val_cast]; omega
      rw [hcast_rev a, hcast_rev b, ← hpf (Fin.rev a) (Fin.rev b)]
      rfl
    exact reversePattern_ne_self hk p (perm_eq_of_lt_iff hpeq).symm
  let t : ℕ := n - m
  have ht_ge_k : k ≤ t := by
    have hkm1 : 1 ≤ (k - 1) ^ 2 := by
      have : 1 ≤ k - 1 := by omega
      nlinarith
    have hkp1 : k ≤ (k + 1) ^ 2 := by nlinarith
    have hprod : k ≤ (k + 1) ^ 2 * (k - 1) ^ 2 :=
      le_trans hkp1 (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hmt : m + t = n := by omega
  let v : Fin n → ℕ := fun x =>
    inflVal (reversePattern α) (Fin.rev i₀) (!inc) t (Fin.cast hmt.symm x)
  have hv_inj : Function.Injective v :=
    (inflVal_injective (reversePattern α) (Fin.rev i₀) (!inc) t).comp
      (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
  let τ : Equiv.Perm (Fin n) := std v hv_inj
  have hcast_iff : ∀ q : Equiv.Perm (Fin k),
      Contains τ q ↔ ContainsSeq (inflVal (reversePattern α) (Fin.rev i₀) (!inc) t) q := by
    intro q
    rw [contains_std_iff v hv_inj q]
    constructor
    · rintro ⟨f, hf, hord⟩
      exact ⟨fun j => Fin.cast hmt.symm (f j), fun a b hab => hf hab, hord⟩
    · rintro ⟨f, hf, hord⟩
      exact ⟨fun j => Fin.cast hmt (f j), fun a b hab => hf hab,
        fun a b => by simpa [v] using hord a b⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro q hq hcq
    exact hrαF q hq (containsSeq_inflVal_transfer (reversePattern α) (Fin.rev i₀) (!inc) le_rfl
      ((hcast_iff q).mp hcq))
  · intro hcp
    exact hrα_notp (containsSeq_inflVal_transfer (reversePattern α) (Fin.rev i₀) (!inc) le_rfl
      ((hcast_iff p).mp hcp))
  · exact (hcast_iff (reversePattern p)).mpr
      (containsSeq_inflVal_transfer (reversePattern α) (Fin.rev i₀) (!inc) ht_ge_k hrα_revp)

/-! ### Section 5: Main theorems (`reverse_strategy_wins` and `second_player_wins`) -/

private lemma reverse_strategy_wins_av {n k : ℕ} (hk : 2 ≤ k)
    (hn : k + (k + 1) ^ 2 * (k - 1) ^ 2 + 1 ≤ n) :
    ∀ (r : ℕ) (F : Finset (Equiv.Perm (Fin k))),
      (∀ q, q ∈ F ↔ reversePattern q ∈ F) →
      Fintype.card (Equiv.Perm (Fin k)) - F.card ≤ r →
      ReverseStrategyWins n k {σ : Equiv.Perm (Fin n) | ∀ q ∈ F, ¬ Contains σ q} := by
  intro r
  induction r with
  | zero =>
    intro F _ hr
    refine ReverseStrategyWins.intro _ ?_ ?_
    · intro p ⟨σ, hσF, hσp⟩
      exfalso
      have hcard : F.card = Fintype.card (Equiv.Perm (Fin k)) := by
        have hle := Finset.card_le_univ F
        omega
      have hpF : p ∈ F := by
        rw [Finset.eq_univ_of_card F hcard]; exact Finset.mem_univ p
      exact hσF p hpF hσp
    · intro p ⟨σ, hσF, hσp⟩
      exfalso
      have hcard : F.card = Fintype.card (Equiv.Perm (Fin k)) := by
        have hle := Finset.card_le_univ F
        omega
      have hpF : p ∈ F := by
        rw [Finset.eq_univ_of_card F hcard]; exact Finset.mem_univ p
      exact hσF p hpF hσp
  | succ r ih =>
    intro F hF hr
    refine ReverseStrategyWins.intro _ ?_ ?_
    · intro p ⟨σ, hσF, hσp⟩
      rcases reverse_reply_legal hk hn (F : Set (Equiv.Perm (Fin k))) hF p ⟨σ, hσF, hσp⟩ with
        ⟨τ, hτF, hτp, hτrp⟩
      exact ⟨τ, ⟨hτF, hτp⟩, hτrp⟩
    · intro p ⟨σ, hσF, hσp⟩
      have hp_notF : p ∉ F := fun hpF => hσF p hpF hσp
      let F' : Finset (Equiv.Perm (Fin k)) := insert (reversePattern p) (insert p F)
      have hF'_closed : ∀ q, q ∈ F' ↔ reversePattern q ∈ F' := by
        intro q
        simp only [F', Finset.mem_insert]
        constructor
        · rintro (rfl | rfl | hq)
          · exact Or.inr (Or.inl (reversePattern_reversePattern p))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ((hF q).mp hq))
        · rintro (h1 | h2 | hq)
          · have : q = p := by
              rw [← reversePattern_reversePattern q, h1, reversePattern_reversePattern]
            exact Or.inr (Or.inl this)
          · have : q = reversePattern p := by
              rw [← reversePattern_reversePattern q, h2]
            exact Or.inl this
          · exact Or.inr (Or.inr ((hF q).mpr hq))
      have hF'_card : F.card < F'.card := by
        have h1 : F.card < (insert p F).card := by
          rw [Finset.card_insert_of_notMem hp_notF]; omega
        have h2 : (insert p F).card ≤ F'.card := Finset.card_le_card (Finset.subset_insert _ _)
        omega
      have hset_eq : avoiding (avoiding {σ : Equiv.Perm (Fin n) | ∀ q ∈ F, ¬ Contains σ q} p)
            (reversePattern p) =
          {σ : Equiv.Perm (Fin n) | ∀ q ∈ F', ¬ Contains σ q} := by
        ext τ
        simp only [avoiding, Set.mem_ofPred_eq, F', Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩ q (rfl | rfl | hq)
          · exact h3
          · exact h2
          · exact h1 q hq
        · intro h
          exact ⟨⟨fun q hq => h q (Or.inr (Or.inr hq)), h p (Or.inr (Or.inl rfl))⟩,
            h (reversePattern p) (Or.inl rfl)⟩
      rw [hset_eq]
      exact ih F' hF'_closed (by omega)

private lemma reverseStrategyWins_imp_isPPosition {n k : ℕ} {X : Set (Equiv.Perm (Fin n))}
    (h : ReverseStrategyWins n k X) : IsPPosition n k X := by
  induction h with
  | intro X hlegal hrec ih =>
    refine IsPPosition.intro X ?_
    rintro Y ⟨p, hp, rfl⟩
    refine IsNPosition.intro _ (avoiding (avoiding X p) (reversePattern p)) ?_ (ih p hp)
    exact ⟨reversePattern p, hlegal p hp, rfl⟩

/-- **Conjecture 2.9.** For every pattern length $k \ge 3$ and all sufficiently large $n$, the
reverse strategy wins for Player II in the game started from all permutations of length $n$:
whatever pattern Player I chooses, Player II may answer with its reverse. -/
theorem reverse_strategy_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, ReverseStrategyWins n k Set.univ := by
  refine ⟨k + (k + 1) ^ 2 * (k - 1) ^ 2 + 1, fun n hn => ?_⟩
  have h := reverse_strategy_wins_av (by omega : 2 ≤ k) hn
    (Fintype.card (Equiv.Perm (Fin k))) ∅ (by simp) (by simp)
  simpa using h

/-- For every pattern length $k \ge 3$, the second player wins the game started from all
permutations of length $n$, for all sufficiently large $n$. -/
theorem second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ := by
  rcases reverse_strategy_wins k hk with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn => reverseStrategyWins_imp_isPPosition (hn₀ n hn)⟩

end Arxiv260316004
