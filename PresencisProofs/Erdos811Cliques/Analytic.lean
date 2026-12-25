module

public import PresencisProofs.Erdos811Cliques.Defs

@[expose] public section

/-!
# Erdős Problem 811: Analytic Proofs for All `q ≥ 10`

Contains:
1. **Single-set Weak 2-Sidon Bound (`weak_sidon_bound`)** in `ZMod l`:
   proves `A.card^2 ≤ l + 3 * A.card` (and `A.card^2 + 1 ≤ l + 3 * A.card` for odd `l`).
2. **Case 1 (`not_hasRainbowProperty_odd_ge_10`)**: Axenovich–Clemen 1-factorization on
   `Option (ZMod l)` (`K_{l+1}`) for all `q ≥ 10` with `Odd (q.choose 2)`.
   (`acOddColoring` and `acOddColoring_isRegular` are exported for `q = 6, 7`.)
3. **Case 2 (`not_hasRainbowProperty_even_ge_16`)**: Random-Permutation Balanced Blow-Up on
   `Fin t × ZMod s` (`t = q + 1, l_in = (q - 2) / 2` for even `q`; `t = q - 2, l_in = (q + 1) / 2`
   for odd `q`; `s = q.choose 2 - l_in`, `t * s = (t - 1) * q.choose 2 + 1`), proved by pure
   finite first-moment counting over `π : {p : Fin t × Fin t // p.1 < p.2} → Equiv.Perm (Fin s)`
   for all `q ≥ 16` with `Even (q.choose 2)`.
4. **Case 3 (`not_hasRainbowProperty_diametral_ge_12`)**: Diametral-Swap 2-factorization on
   `Option (ZMod l × Bool)` (`K_{2l+1}`) for all `q ≥ 12` with `q.choose 2 % 4 = 2`
   (in particular `q = 12, 13`).
-/

namespace Erdos811

/-! ## `ZMod l` helpers -/

/-- Canonical embedding `ZMod l → Fin l` for `NeZero l`. -/
def zmodToFin {l : ℕ} [NeZero l] (x : ZMod l) : Fin l :=
  ⟨x.val, ZMod.val_lt x⟩

lemma zmodToFin_injective {l : ℕ} [NeZero l] : Function.Injective (zmodToFin (l := l)) := by
  intro a b h
  exact ZMod.val_injective l (congrArg Fin.val h)

lemma zmodToFin_eq_iff {l : ℕ} [NeZero l] (a b : ZMod l) :
    zmodToFin a = zmodToFin b ↔ a = b :=
  zmodToFin_injective.eq_iff

lemma zmodToFin_surjective {l : ℕ} [NeZero l] : Function.Surjective (zmodToFin (l := l)) := by
  intro i
  refine ⟨(i.val : ZMod l), ?_⟩
  ext
  simp [zmodToFin, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

lemma zmod_double_eq_zero_iff {l : ℕ} [NeZero l] (d : ZMod l) (hd : d ≠ 0) :
    d + d = 0 ↔ 2 * d.val = l := by
  have hlt : d.val < l := ZMod.val_lt d
  have hpos : 0 < d.val := by
    by_contra h0
    have hv : d.val = 0 := by omega
    exact hd (ZMod.val_injective l (by simp [hv]))
  constructor
  · intro h
    have hval : (d + d).val = 0 := by rw [h]; simp
    rw [ZMod.val_add] at hval
    have h2lt : d.val + d.val < 2 * l := by omega
    have hdvd : l ∣ (d.val + d.val) := Nat.dvd_of_mod_eq_zero hval
    rcases hdvd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    subst hk1; omega
  · intro h
    apply ZMod.val_injective l
    rw [ZMod.val_add, ZMod.val_zero]
    have : d.val + d.val = l := by omega
    rw [this, Nat.mod_self]

lemma zmod_double_eq_zero_unique {l : ℕ} [NeZero l] {d₁ d₂ : ZMod l}
    (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) (hd1 : d₁ + d₁ = 0) (hd2 : d₂ + d₂ = 0) :
    d₁ = d₂ := by
  have hv1 := (zmod_double_eq_zero_iff d₁ h1).mp hd1
  have hv2 := (zmod_double_eq_zero_iff d₂ h2).mp hd2
  exact ZMod.val_injective l (by omega)

lemma zmod_double_ne_zero_of_odd {l : ℕ} [NeZero l] (hodd : Odd l) (d : ZMod l) (hd : d ≠ 0) :
    d + d ≠ 0 := by
  intro h
  have hv := (zmod_double_eq_zero_iff d hd).mp h
  rcases hodd with ⟨k, hk⟩
  omega

/-! ## Single-Set Weak 2-Sidon Bound in `ZMod l` -/

/-- **Weak 2-Sidon Bound in `ZMod l`.**
If all unordered pairwise sums `{a + b : a ≠ b ∈ A}` are distinct in `ZMod l` (`l ≥ 2`), then:
- `A.card^2 ≤ l + 3 * A.card` for any `l ≥ 2`, and
- `A.card^2 + 1 ≤ l + 3 * A.card` when `Odd l`. -/
theorem weak_sidon_bound {l : ℕ} (hl : 2 ≤ l) (A : Finset (ZMod l))
    (h0 : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ a3 ∈ A, ∀ a4 ∈ A,
      a1 ≠ a2 → a3 ≠ a4 → a1 + a2 = a3 + a4 → (a1 = a3 ∧ a2 = a4) ∨ (a1 = a4 ∧ a2 = a3)) :
    (A.card ^ 2 ≤ l + 3 * A.card) ∧ (Odd l → A.card ^ 2 + 1 ≤ l + 3 * A.card) := by
  classical
  have : NeZero l := ⟨by omega⟩
  let P00 := A.offDiag
  let E0a := P00.filter (fun p => ∃ a3 ∈ A, a3 ≠ p.2 ∧ p.2 + a3 = p.1 + p.1)
  let E0b := P00.filter (fun p => (p.1 - p.2) + (p.1 - p.2) = 0 ∧ p.1.val < p.2.val)
  let G00 := P00 \ (E0a ∪ E0b)
  let I00 := G00.image (fun p => p.1 - p.2)
  have hE0a : E0a.card ≤ 2 * A.card := by
    have hsum0 : E0a.card = ∑ v ∈ A, (E0a.filter (fun p => p.1 = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, E0a, P00, Finset.mem_offDiag]
        constructor
        · intro hp; exact ⟨p.1, hp.1.1, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro p _ h1' h2'; exact hne (h1'.symm.trans h2')
    rw [hsum0]
    calc ∑ v ∈ A, (E0a.filter (fun p => p.1 = v)).card
        ≤ ∑ _v ∈ A, 2 := by
          apply Finset.sum_le_sum
          intro v _
          let F0 := E0a.filter (fun p => p.1 = v)
          change F0.card ≤ 2
          by_cases hF0 : F0.Nonempty
          · obtain ⟨p, hp⟩ := hF0
            simp only [F0, E0a, P00, Finset.mem_filter, Finset.mem_offDiag] at hp
            obtain ⟨⟨⟨_, hp2, _⟩, a3, ha3, hne3, heq3⟩, hp1⟩ := hp
            rw [hp1] at heq3
            have hsub : F0 ⊆ {(v, p.2), (v, a3)} := by
              intro q hq
              simp only [F0, E0a, P00, Finset.mem_filter, Finset.mem_offDiag] at hq
              obtain ⟨⟨⟨_, hq2, _⟩, b3, hb3, hneb, heqb⟩, hq1⟩ := hq
              rw [hq1] at heqb
              have heq' := h0 q.2 hq2 b3 hb3 p.2 hp2 a3 ha3 hneb.symm hne3.symm (heqb.trans heq3.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases heq' with ⟨hq2', _⟩ | ⟨hq2', _⟩
              · left; exact Prod.ext hq1 hq2'
              · right; exact Prod.ext hq1 hq2'
            exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty] at hF0; simp [hF0]
      _ = 2 * A.card := by simp [mul_comm]
  have hE0b_le1 : E0b.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [E0b, P00, Finset.mem_filter, Finset.mem_offDiag] at hp hq
    have hdeq : p.1 - p.2 = q.1 - q.2 :=
      zmod_double_eq_zero_unique (sub_ne_zero.mpr hp.1.2.2) (sub_ne_zero.mpr hq.1.2.2) hp.2.1 hq.2.1
    have hsum : p.1 + q.2 = p.2 + q.1 := by linear_combination hdeq
    by_cases h12 : p.1 = q.2
    · have h21 : p.2 = q.1 := by linear_combination -hp.2.1 + hdeq + h12
      have hlt1 := hp.2.2; have hlt2 := hq.2.2; rw [h12, h21] at hlt1; omega
    · have h21 : p.2 ≠ q.1 := fun h => h12 (by linear_combination hp.2.1 - hdeq + h)
      rcases h0 p.1 hp.1.1 q.2 hq.1.2.1 p.2 hp.1.2.1 q.1 hq.1.1 h12 h21 hsum with
        ⟨h1', _⟩ | ⟨h1', h2'⟩
      · exact absurd h1' hp.1.2.2
      · exact Prod.ext h1' h2'.symm
  have hInj : Set.InjOn (fun p : ZMod l × ZMod l => p.1 - p.2) (G00 : Set _) := by
    intro p hp q hq hdiff
    simp only [Finset.mem_coe, G00, Finset.mem_sdiff, Finset.mem_union, E0a, E0b, P00,
      Finset.mem_filter, Finset.mem_offDiag] at hp hq
    obtain ⟨⟨hp1, hp2, hpne⟩, hpnot⟩ := hp
    obtain ⟨⟨hq1, hq2, hqne⟩, hqnot⟩ := hq
    have hsum : p.1 + q.2 = p.2 + q.1 := by linear_combination hdiff
    by_cases h14 : p.1 = q.2
    · by_cases h23 : p.2 = q.1
      · have h2d : (p.1 - p.2) + (p.1 - p.2) = 0 := by linear_combination hdiff + h14 - h23
        have hvalne : p.1.val ≠ p.2.val := fun h => hpne (ZMod.val_injective l h)
        rcases lt_or_gt_of_ne hvalne with hlt | hgt
        · exact absurd (Or.inr ⟨⟨hp1, hp2, hpne⟩, h2d, hlt⟩) hpnot
        · have h2dq : (q.1 - q.2) + (q.1 - q.2) = 0 := by linear_combination h2d - 2 * hdiff
          have hltq : q.1.val < q.2.val := by rw [← h23, ← h14]; exact hgt
          exact absurd (Or.inr ⟨⟨hq1, hq2, hqne⟩, h2dq, hltq⟩) hqnot
      · have heq : p.2 + q.1 = p.1 + p.1 := by linear_combination -hsum - h14
        exact absurd (Or.inl ⟨⟨hp1, hp2, hpne⟩, q.1, hq1, Ne.symm h23, heq⟩) hpnot
    · by_cases h23 : p.2 = q.1
      · have heq : q.2 + p.1 = q.1 + q.1 := by linear_combination hsum + h23
        exact absurd (Or.inl ⟨⟨hq1, hq2, hqne⟩, p.1, hp1, h14, heq⟩) hqnot
      · rcases h0 p.1 hp1 q.2 hq2 p.2 hp2 q.1 hq1 h14 h23 hsum with ⟨h', _⟩ | ⟨h1', h2'⟩
        · exact absurd h' hpne
        · exact Prod.ext h1' h2'.symm
  have hI_le : I00.card ≤ l - 1 := by
    have h0not : (0 : ZMod l) ∉ I00 := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hdiff⟩
      simp only [G00, Finset.mem_sdiff, P00, Finset.mem_offDiag] at hp
      exact hp.1.2.2 (sub_eq_zero.mp hdiff)
    have hsub : I00 ⊆ (Finset.univ : Finset (ZMod l)).erase 0 := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨fun h => h0not (h ▸ hx), Finset.mem_univ x⟩
    calc I00.card ≤ ((Finset.univ : Finset (ZMod l)).erase 0).card := Finset.card_le_card hsub
      _ = l - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hG00 : P00.card ≤ I00.card + E0a.card + E0b.card := by
    rw [Finset.card_image_of_injOn hInj]
    have hsub : P00 ⊆ G00 ∪ (E0a ∪ E0b) := by intro x hx; by_cases h : x ∈ E0a ∪ E0b <;> simp [G00, hx, h]
    calc P00.card ≤ (G00 ∪ (E0a ∪ E0b)).card := Finset.card_le_card hsub
      _ ≤ G00.card + (E0a ∪ E0b).card := Finset.card_union_le _ _
      _ ≤ G00.card + (E0a.card + E0b.card) := by gcongr; exact Finset.card_union_le _ _
      _ = G00.card + E0a.card + E0b.card := by omega
  have hP00 : P00.card + A.card = A.card ^ 2 := by
    rw [Finset.offDiag_card, sq]
    have : A.card ≤ A.card * A.card := Nat.le_mul_self _
    omega
  constructor
  · omega
  · intro hodd
    have hE0b0 : E0b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [E0b, P00, Finset.mem_filter, Finset.mem_offDiag] at hp
      exact zmod_double_ne_zero_of_odd hodd (p.1 - p.2) (sub_ne_zero.mpr hp.1.2.2) hp.2.1
    rw [hE0b0, Finset.card_empty] at hG00
    omega

/-! ## Case 1: Axenovich–Clemen 1-factorization on `Option (ZMod l)` (Odd `l`) -/

/-- Axenovich–Clemen balanced `l`-coloring of `K_{l+1}` on `Option (ZMod l)` for odd `l ≥ 3`:
`c(some a, some b) = a + b`, `c(some a, none) = 2a`. -/
def acOddColoring (l : ℕ) [NeZero l] : SymColoring (Option (ZMod l)) l where
  col u v := match u, v with
    | some a, some b => zmodToFin (a + b)
    | some a, none => zmodToFin (a + a)
    | none, some a => zmodToFin (a + a)
    | none, none => ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩
  symm u v _ := by
    cases u <;> cases v <;> simp [add_comm]

lemma acOddColoring_isRegular (l : ℕ) (hl : 2 ≤ l) (hodd : Odd l) :
    letI : NeZero l := ⟨by omega⟩
    (acOddColoring l).IsRegular 1 := by
  have : NeZero l := ⟨by omega⟩
  intro i v
  have h2_unit : ∀ x : ZMod l, ∃! a : ZMod l, a + a = x := by
    intro x
    rcases hodd with ⟨k, hk⟩
    refine ⟨((k + 1 : ℕ) : ZMod l) * x, ?_, ?_⟩
    · have h2k : ((2 * (k + 1) : ℕ) : ZMod l) = 1 := by
        have : 2 * (k + 1) = l + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
      calc ((k + 1 : ℕ) : ZMod l) * x + ((k + 1 : ℕ) : ZMod l) * x
          = ((2 * (k + 1) : ℕ) : ZMod l) * x := by push_cast; ring
        _ = x := by rw [h2k, one_mul]
    · intro a ha
      have h2k : ((2 * (k + 1) : ℕ) : ZMod l) = 1 := by
        have : 2 * (k + 1) = l + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
      have h1 : ((k + 1 : ℕ) : ZMod l) * (a + a) = a := by
        calc ((k + 1 : ℕ) : ZMod l) * (a + a)
            = ((2 * (k + 1) : ℕ) : ZMod l) * a := by push_cast; ring
          _ = a := by rw [h2k, one_mul]
      rw [← h1, ha]
  let xi : ZMod l := (i.val : ZMod l)
  have hxi : zmodToFin xi = i := by
    ext; simp [zmodToFin, xi, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  cases v with
  | none =>
    obtain ⟨a, ha, huniq⟩ := h2_unit xi
    have hset : (Finset.univ.filter fun u : Option (ZMod l) => u ≠ none ∧ (acOddColoring l).col none u = i) =
        {some a} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases u with
      | none => simp
      | some b =>
        simp only [acOddColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq]
        rw [← hxi, zmodToFin_eq_iff]
        exact ⟨fun h => huniq b h, fun h => h ▸ ha⟩
    rw [hset, Finset.card_singleton]
  | some a =>
    by_cases hia : xi = a + a
    · have hset : (Finset.univ.filter fun u : Option (ZMod l) => u ≠ some a ∧ (acOddColoring l).col (some a) u = i) =
          {none} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases u with
        | none =>
          simp only [acOddColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and, iff_true]
          rw [← hxi, zmodToFin_eq_iff]; exact hia.symm
        | some b =>
          simp only [acOddColoring, ne_eq, Option.some.injEq, reduceCtorEq, iff_false, not_and]
          intro hba hcol
          rw [← hxi, zmodToFin_eq_iff, hia] at hcol
          exact hba (by linear_combination hcol)
      rw [hset, Finset.card_singleton]
    · have hne : xi - a ≠ a := fun h => hia (by linear_combination h)
      have hset : (Finset.univ.filter fun u : Option (ZMod l) => u ≠ some a ∧ (acOddColoring l).col (some a) u = i) =
          {some (xi - a)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases u with
        | none =>
          simp only [acOddColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and, iff_false]
          rw [← hxi, zmodToFin_eq_iff]; exact Ne.symm hia
        | some b =>
          simp only [acOddColoring, ne_eq, Option.some.injEq]
          rw [← hxi, zmodToFin_eq_iff]
          constructor
          · rintro ⟨_, hcol⟩; linear_combination hcol
          · rintro rfl; exact ⟨hne, by ring⟩
      rw [hset, Finset.card_singleton]

/-- **Case 1:** Every `q ≥ 10` with `Odd (q.choose 2)` fails `HasRainbowProperty`. -/
theorem not_hasRainbowProperty_odd_ge_10 (q : ℕ) (hq : 10 ≤ q) (hodd : Odd (q.choose 2)) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  let l := q.choose 2
  have h2l : 2 * l = q * (q - 1) := by
    show 2 * q.choose 2 = q * (q - 1)
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self q))
  have hl2 : 2 ≤ l := by
    have : 2 * l = q * (q - 1) := h2l
    zify [show 1 ≤ q by omega] at this ⊢; nlinarith
  have : NeZero l := ⟨by omega⟩
  apply no_rainbow_property_of_base (V := Option (ZMod l)) (C := acOddColoring l) (by omega)
  · simp [Fintype.card_option, ZMod.card]; omega
  · have hcard : Fintype.card (Option (ZMod l)) = l + 1 := by simp [Fintype.card_option, ZMod.card]
    rw [hcard]
    exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  · have hdiv : (Fintype.card (Option (ZMod l)) - 1) / l = 1 := by
      simp [Fintype.card_option, ZMod.card, Nat.div_self (by omega : 0 < l)]
    rw [hdiv]
    exact acOddColoring_isRegular l hl2 hodd
  · intro S hS
    by_contra hrb
    push Not at hrb
    let A : Finset (ZMod l) := Finset.univ.filter (fun a => some a ∈ S)
    have hA_card : q - 1 ≤ A.card := by
      have hsub : S ⊆ A.image some ∪ {none} := by
        intro x hx
        cases x with
        | none => simp
        | some a => simp [A, hx]
      have h1 : S.card ≤ (A.image some).card + 1 := by
        calc S.card ≤ (A.image some ∪ {none}).card := Finset.card_le_card hsub
          _ ≤ (A.image some).card + ({none} : Finset _).card := Finset.card_union_le _ _
          _ = (A.image some).card + 1 := by simp
      have h2 : (A.image some).card = A.card :=
        Finset.card_image_of_injective _ (Option.some_injective (ZMod l))
      omega
    have hsid : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ a3 ∈ A, ∀ a4 ∈ A,
        a1 ≠ a2 → a3 ≠ a4 → a1 + a2 = a3 + a4 → (a1 = a3 ∧ a2 = a4) ∨ (a1 = a4 ∧ a2 = a3) := by
      intro a1 ha1 a2 ha2 a3 ha3 a4 ha4 h12 h34 hsum
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2 ha3 ha4
      by_contra hne_pairs
      have hne_s : s(some a1, some a2) ≠ s(some a3, some a4) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact hne_pairs (Or.inl ⟨Option.some.inj h1', Option.some.inj h2'⟩)
        · exact hne_pairs (Or.inr ⟨Option.some.inj h1', Option.some.inj h2'⟩)
      exact hrb (some a1) ha1 (some a2) ha2 (some a3) ha3 (some a4) ha4
        ((Option.some_injective _).ne h12) ((Option.some_injective _).ne h34) hne_s
        (by simp [acOddColoring, hsum])
    have hbound := (weak_sidon_bound hl2 A hsid).2 hodd
    zify [show 1 ≤ q by omega] at h2l hA_card hbound ⊢
    nlinarith

/-! ## Case 2: Random-Permutation Balanced Blow-Up for All Even-`l` `q ≥ 16` -/

section RandomPermBlowup

/-- Upper bound on permutations fixing a given map on a subset `E ⊆ Fin s`. -/
lemma card_perm_fixing {s : ℕ} (E : Finset (Fin s)) (f : Fin s → Fin s) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin s) => ∀ x ∈ E, σ x = f x).card ≤
      (s - E.card).factorial := by
  classical
  let F := Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => ∀ x ∈ E, σ x = f x)
  change F.card ≤ (s - E.card).factorial
  by_cases hne : F.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne
    have hσ₀' : ∀ x ∈ E, σ₀ x = f x := (Finset.mem_filter.mp hσ₀).2
    -- Map σ ∈ F to a permutation of {x : Fin s // x ∉ E} via ρ = σ₀⁻¹ * σ!
    let U := {x : Fin s // x ∉ E}
    have hU_card : Fintype.card U = s - E.card := by
      have h1 : Fintype.card U = (Finset.univ.filter fun x : Fin s => x ∉ E).card := by
        rw [Fintype.card_subtype]
      have h2 : (Finset.univ.filter fun x : Fin s => x ∉ E) = Finset.univ \ E := by
        ext x; simp
      rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hfix : ∀ σ ∈ F, ∀ x : Fin s, x ∈ E → (σ₀⁻¹ * σ) x = x := by
      intro σ hσ x hx
      have hσ' := (Finset.mem_filter.mp hσ).2 x hx
      simp [Equiv.Perm.mul_apply, hσ', ← hσ₀' x hx]
    have hmemU : ∀ σ ∈ F, ∀ x : Fin s, x ∉ E → (σ₀⁻¹ * σ) x ∉ E := by
      intro σ hσ x hx hmem
      have h1 : (σ₀⁻¹ * σ) ((σ₀⁻¹ * σ) x) = (σ₀⁻¹ * σ) x := hfix σ hσ _ hmem
      have h2 : (σ₀⁻¹ * σ) x = x := (σ₀⁻¹ * σ).injective h1
      rw [h2] at hmem
      exact hx hmem
    let toPermU : F → Equiv.Perm U := fun ⟨σ, hσ⟩ =>
      Equiv.ofBijective
        (fun u => ⟨(σ₀⁻¹ * σ) u.1, hmemU σ hσ u.1 u.2⟩)
        (Finite.injective_iff_bijective.mp fun u₁ u₂ h =>
          Subtype.ext ((σ₀⁻¹ * σ).injective (congrArg Subtype.val h)))
    have hinj : Function.Injective toPermU := by
      rintro ⟨σ₁, h1⟩ ⟨σ₂, h2⟩ heq
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ E
      · exact ((Finset.mem_filter.mp h1).2 x hx).trans ((Finset.mem_filter.mp h2).2 x hx).symm
      · have h' := congrArg (fun p : Equiv.Perm U => (p ⟨x, hx⟩).val) heq
        simpa [toPermU] using h'
    calc F.card = Fintype.card F := (Fintype.card_coe F).symm
      _ ≤ Fintype.card (Equiv.Perm U) := Fintype.card_le_of_injective toPermU hinj
      _ = (Fintype.card U).factorial := Fintype.card_perm
      _ = (s - E.card).factorial := by rw [hU_card]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **Exact Counting Bound for Pairwise-Disjoint Permuted Images.**
If `E : I → Finset (Fin s)` satisfies `∑ e : I, (E e).card = s`, then the number of
permutation tuples `π : I → Equiv.Perm (Fin s)` making `{(E e).image (π e)}_{e : I}`
pairwise disjoint is at most `s! * ∏ e : I, (s - (E e).card)!`. -/
lemma card_disjoint_images_le {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ}
    (E : I → Finset (Fin s)) (hsum : ∑ e : I, (E e).card = s) :
    (Finset.univ.filter fun π : I → Equiv.Perm (Fin s) =>
      ∀ e₁ e₂ : I, e₁ ≠ e₂ → Disjoint ((E e₁).image (π e₁)) ((E e₂).image (π e₂))).card ≤
      s.factorial * ∏ e : I, (s - (E e).card).factorial := by
  classical
  let M := Finset.univ.filter fun π : I → Equiv.Perm (Fin s) =>
    ∀ e₁ e₂ : I, e₁ ≠ e₂ → Disjoint ((E e₁).image (π e₁)) ((E e₂).image (π e₂))
  change M.card ≤ s.factorial * ∏ e : I, (s - (E e).card).factorial
  -- Bijection Ψ : (Σ e : I, {x : Fin s // x ∈ E e}) ≃ Fin s
  let Dom := Σ e : I, {x : Fin s // x ∈ E e}
  have hDom_card : Fintype.card Dom = Fintype.card (Fin s) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa only [Fintype.card_coe] using hsum
  let Ψ : Dom ≃ Fin s := Fintype.equivOfCardEq hDom_card
  -- For each e : I, extend x ↦ Ψ ⟨e, x, hx⟩ to a total function Fin s → Fin s
  let f : I → Fin s → Fin s := fun e x =>
    if hx : x ∈ E e then Ψ ⟨e, ⟨x, hx⟩⟩ else x
  -- For each π ∈ M, build the global permutation τ_π : Equiv.Perm (Fin s)
  let mkTau : M → Equiv.Perm (Fin s) := fun ⟨π, hπ⟩ =>
    let g : Dom → Fin s := fun ⟨e, x⟩ => π e x.1
    have hg_inj : Function.Injective g := by
      rintro ⟨e₁, ⟨x₁, hx₁⟩⟩ ⟨e₂, ⟨x₂, hx₂⟩⟩ heq
      dsimp only [g] at heq
      by_cases he : e₁ = e₂
      · subst he
        have hx : x₁ = x₂ := (π e₁).injective heq
        subst hx; rfl
      · exfalso
        have hdisj := (Finset.mem_filter.mp hπ).2 e₁ e₂ he
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_image_of_mem (π e₁) hx₁)
          (heq ▸ Finset.mem_image_of_mem (π e₂) hx₂)
    Equiv.ofBijective (g ∘ Ψ.symm)
      (Finite.injective_iff_bijective.mp (hg_inj.comp Ψ.symm.injective))
  -- Target type: Equiv.Perm (Fin s) × (∀ e : I, {σ : Equiv.Perm (Fin s) // ∀ x ∈ E e, σ x = f e x})
  let Fiber (e : I) := {σ : Equiv.Perm (Fin s) // ∀ x ∈ E e, σ x = f e x}
  let Φ : M → Equiv.Perm (Fin s) × (∀ e : I, Fiber e) := fun p =>
    (mkTau p, fun e => ⟨(mkTau p)⁻¹ * p.1 e, by
      intro x hx
      have htau : mkTau p (Ψ ⟨e, ⟨x, hx⟩⟩) = p.1 e x := by
        dsimp [mkTau]
        simp
      simp only [Equiv.Perm.mul_apply, f, dif_pos hx]
      rw [← htau]
      exact Equiv.symm_apply_apply (mkTau p) _⟩)
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ heq
    have htau : mkTau p₁ = mkTau p₂ := congrArg Prod.fst heq
    have hfib := congrArg Prod.snd heq
    apply Subtype.ext
    funext e
    have h1 : (mkTau p₁)⁻¹ * p₁.1 e = (mkTau p₂)⁻¹ * p₂.1 e := by
      have := congrFun hfib e
      exact congrArg Subtype.val this
    rw [htau] at h1
    exact mul_left_cancel h1
  calc M.card = Fintype.card M := (Fintype.card_coe M).symm
    _ ≤ Fintype.card (Equiv.Perm (Fin s) × (∀ e : I, Fiber e)) :=
        Fintype.card_le_of_injective Φ hΦ_inj
    _ = Fintype.card (Equiv.Perm (Fin s)) * ∏ e : I, Fintype.card (Fiber e) := by
        rw [Fintype.card_prod, Fintype.card_pi]
    _ = s.factorial * ∏ e : I, (Finset.univ.filter fun σ : Equiv.Perm (Fin s) => ∀ x ∈ E e, σ x = f e x).card := by
        rw [Fintype.card_perm, Fintype.card_fin]
        congr 1; apply Finset.prod_congr rfl; intro e _
        exact Fintype.card_subtype _
    _ ≤ s.factorial * ∏ e : I, (s - (E e).card).factorial := by
        apply Nat.mul_le_mul_left
        exact Finset.prod_le_prod' fun e _ => card_perm_fixing (E e) (f e)

/-- Elementary falling-factorial lower bound: `(s - n)! * (s - B + 1)^n ≤ s!` for `n ≤ B ≤ s`. -/
lemma factorial_mul_pow_le {s B : ℕ} (hBs : B ≤ s) :
    ∀ n : ℕ, n ≤ B → (s - n).factorial * (s - B + 1) ^ n ≤ s.factorial
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := factorial_mul_pow_le hBs n (by omega)
    have hstep : (s - (n + 1)).factorial * (s - n) = (s - n).factorial := by
      have hpos : s - n = (s - (n + 1)) + 1 := by omega
      rw [hpos, Nat.factorial_succ, mul_comm]
    calc (s - (n + 1)).factorial * (s - B + 1) ^ (n + 1)
        = (s - (n + 1)).factorial * (s - B + 1) * (s - B + 1) ^ n := by rw [pow_succ]; ring
      _ ≤ (s - (n + 1)).factorial * (s - n) * (s - B + 1) ^ n := by
          gcongr; omega
      _ = (s - n).factorial * (s - B + 1) ^ n := by rw [hstep]
      _ ≤ s.factorial := ih

/-- Internal circulant block distance in `ZMod s` (`s = 2 * r * l_in + 1`). -/
def circBlock (s r : ℕ) (z : ZMod s) : ℕ :=
  let v := min z.val (s - z.val)
  (v - 1) / r

lemma circBlock_lt {s r l_in : ℕ} [NeZero s] (hr : 1 ≤ r) (hl_in : 1 ≤ l_in)
    (hs : s = 2 * r * l_in + 1) (z : ZMod s) :
    circBlock s r z < l_in := by
  simp only [circBlock]
  have hs' : s = 2 * (r * l_in) + 1 := by rw [hs]; ring
  have hmin : min z.val (s - z.val) ≤ r * l_in := by omega
  have hlt : min z.val (s - z.val) - 1 < r * l_in := by
    have : 1 ≤ r * l_in := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r)]
  linarith

lemma circBlock_neg {s r : ℕ} [NeZero s] (z : ZMod s) :
    circBlock s r (-z) = circBlock s r z := by
  by_cases hz : z = 0
  · subst hz; simp [circBlock]
  · have hpos : 0 < z.val := by
      by_contra h0; exact hz (ZMod.val_injective s (by rw [ZMod.val_zero]; omega))
    have hlt : z.val < s := ZMod.val_lt z
    have hneg : (-z).val = s - z.val := by
      rw [ZMod.neg_val, if_neg hz]
    simp only [circBlock, hneg]
    have hsub : s - (s - z.val) = z.val := by omega
    rw [hsub, min_comm]

lemma circBlock_fiber_card {s r l_in : ℕ} [NeZero s] (hr : 1 ≤ r) (hs : s = 2 * r * l_in + 1)
    (i : Fin l_in) :
    (Finset.univ.filter fun z : ZMod s => z ≠ 0 ∧ circBlock s r z = i.val).card = 2 * r := by
  let L := Finset.univ.filter (fun z : ZMod s => i.val * r + 1 ≤ z.val ∧ z.val ≤ (i.val + 1) * r)
  let R := Finset.univ.filter (fun z : ZMod s => s - (i.val + 1) * r ≤ z.val ∧ z.val ≤ s - (i.val * r + 1))
  have hs' : s = 2 * (r * l_in) + 1 := by rw [hs]; ring
  have hi_lt : i.val < l_in := i.isLt
  have hir_le : (i.val + 1) * r ≤ r * l_in := by
    have : i.val + 1 ≤ l_in := hi_lt
    nlinarith
  have hir_eq : i.val * r + r = (i.val + 1) * r := by ring
  have hsplit : (Finset.univ.filter fun z : ZMod s => z ≠ 0 ∧ circBlock s r z = i.val) = L ∪ R := by
    ext z
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, circBlock]
    have hzlt : z.val < s := ZMod.val_lt z
    have hz0 : z ≠ 0 ↔ 0 < z.val := by
      constructor
      · intro h; by_contra h0; exact h (ZMod.val_injective s (by rw [ZMod.val_zero]; omega))
      · intro h h0; rw [h0, ZMod.val_zero] at h; omega
    rw [hz0]
    by_cases hhalf : z.val ≤ r * l_in
    · have hmin : min z.val (s - z.val) = z.val := min_eq_left (by omega)
      rw [hmin]
      constructor
      · rintro ⟨hpos, hdiv⟩
        left
        have h1 : i.val * r ≤ z.val - 1 := by
          have := Nat.div_mul_le_self (z.val - 1) r; rw [hdiv] at this; exact this
        have h2 : z.val - 1 < (i.val + 1) * r := by
          have := Nat.lt_mul_div_succ (z.val - 1) (by omega : 0 < r)
          rw [hdiv] at this; linarith
        omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨by omega, ?_⟩
          have hlo : i.val * r ≤ z.val - 1 := by omega
          have hhi : z.val - 1 < (i.val + 1) * r := by omega
          have h1 : i.val ≤ (z.val - 1) / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hlo
          have h2 : (z.val - 1) / r < i.val + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hhi
          omega
        · omega
    · have hmin : min z.val (s - z.val) = s - z.val := min_eq_right (by omega)
      rw [hmin]
      constructor
      · rintro ⟨hpos, hdiv⟩
        right
        have h1 : i.val * r ≤ s - z.val - 1 := by
          have := Nat.div_mul_le_self (s - z.val - 1) r; rw [hdiv] at this; exact this
        have h2 : s - z.val - 1 < (i.val + 1) * r := by
          have := Nat.lt_mul_div_succ (s - z.val - 1) (by omega : 0 < r)
          rw [hdiv] at this; linarith
        omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · omega
        · refine ⟨by omega, ?_⟩
          have hlo : i.val * r ≤ s - z.val - 1 := by omega
          have hhi : s - z.val - 1 < (i.val + 1) * r := by omega
          have h1 : i.val ≤ (s - z.val - 1) / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hlo
          have h2 : (s - z.val - 1) / r < i.val + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hhi
          omega
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2; omega
  have hL_card : L.card = r := by
    have hbij : L.card = (Finset.range r).card := by
      refine Finset.card_bij (fun z _ => z.val - (i.val * r + 1)) ?_ ?_ ?_
      · intro z hz; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [Finset.mem_range]; omega
      · intro z₁ h1 z₂ h2 heq
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact ZMod.val_injective s (by omega)
      · intro m hm
        rw [Finset.mem_range] at hm
        let z : ZMod s := ((i.val * r + 1 + m : ℕ) : ZMod s)
        have hzv : z.val = i.val * r + 1 + m := by
          simp only [z, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨z, ?_, by omega⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, hzv]; omega
    rw [hbij, Finset.card_range]
  have hR_card : R.card = r := by
    have hbij : R.card = (Finset.range r).card := by
      refine Finset.card_bij (fun z _ => z.val - (s - (i.val + 1) * r)) ?_ ?_ ?_
      · intro z hz; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [Finset.mem_range]; omega
      · intro z₁ h1 z₂ h2 heq
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact ZMod.val_injective s (by omega)
      · intro m hm
        rw [Finset.mem_range] at hm
        let z : ZMod s := ((s - (i.val + 1) * r + m : ℕ) : ZMod s)
        have hzv : z.val = s - (i.val + 1) * r + m := by
          simp only [z, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨z, ?_, by omega⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, hzv]; omega
    rw [hbij, Finset.card_range]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hL_card, hR_card]; omega

/-- Parameterized balanced blow-up coloring on `Fin t × ZMod s` with `l_in + s` colors. -/
def blowupPermColoring {t r l_in s : ℕ} [NeZero s] (hr : 1 ≤ r) (hl_in : 1 ≤ l_in)
    (hs : s = 2 * r * l_in + 1)
    (π : {p : Fin t × Fin t // p.1 < p.2} → Equiv.Perm (Fin s)) :
    SymColoring (Fin t × ZMod s) (l_in + s) where
  col u v :=
    if h1 : u.1 = v.1 then
      ⟨circBlock s r (u.2 - v.2), by have := circBlock_lt hr hl_in hs (u.2 - v.2); omega⟩
    else if hlt : u.1 < v.1 then
      ⟨l_in + (π ⟨(u.1, v.1), hlt⟩ (zmodToFin (u.2 + v.2))).val, by
        have := (π ⟨(u.1, v.1), hlt⟩ (zmodToFin (u.2 + v.2))).isLt; omega⟩
    else
      have hgt : v.1 < u.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
      ⟨l_in + (π ⟨(v.1, u.1), hgt⟩ (zmodToFin (v.2 + u.2))).val, by
        have := (π ⟨(v.1, u.1), hgt⟩ (zmodToFin (v.2 + u.2))).isLt; omega⟩
  symm u v _ := by
    by_cases h1 : u.1 = v.1
    · simp only [dif_pos h1, dif_pos h1.symm]
      ext; dsimp only
      have hneg : v.2 - u.2 = -(u.2 - v.2) := by ring
      rw [hneg, circBlock_neg]
    · by_cases hlt : u.1 < v.1
      · have hnotgt : ¬ v.1 < u.1 := not_lt.mpr (le_of_lt hlt)
        simp only [dif_neg h1, dif_neg (Ne.symm h1), dif_pos hlt, dif_neg hnotgt]
      · have hgt : v.1 < u.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
        simp only [dif_neg h1, dif_neg (Ne.symm h1), dif_neg hlt, dif_pos hgt]

lemma blowupPermColoring_isRegular {t r l_in s : ℕ} [NeZero s] (hr : 1 ≤ r) (hl_in : 1 ≤ l_in)
    (hs : s = 2 * r * l_in + 1) (ht : t = 2 * r + 1)
    (π : {p : Fin t × Fin t // p.1 < p.2} → Equiv.Perm (Fin s)) :
    (blowupPermColoring hr hl_in hs π).IsRegular (2 * r) := by
  intro i ⟨p, x⟩
  by_cases hi : i.val < l_in
  · have hbij : (Finset.univ.filter fun u : Fin t × ZMod s =>
        u ≠ (p, x) ∧ (blowupPermColoring hr hl_in hs π).col (p, x) u = i).card =
        (Finset.univ.filter fun z : ZMod s => z ≠ 0 ∧ circBlock s r z = i.val).card := by
      refine Finset.card_bij (fun u _ => x - u.2) ?_ ?_ ?_
      · rintro ⟨q, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowupPermColoring] at hu ⊢
        rcases hu with ⟨hne, hcol⟩
        by_cases hpq : p = q
        · subst hpq
          simp only [dif_pos rfl] at hcol
          exact ⟨sub_ne_zero.mpr (fun h => hne (Prod.ext rfl h.symm)), congrArg Fin.val hcol⟩
        · simp only [dif_neg hpq] at hcol
          split_ifs at hcol <;> (have := congrArg Fin.val hcol; dsimp at this; omega)
      · rintro ⟨q₁, y₁⟩ h1 ⟨q₂, y₂⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowupPermColoring] at h1 h2
        have hq1 : p = q₁ := by
          by_contra hne; simp only [dif_neg hne] at h1
          have hcol := h1.2; split_ifs at hcol <;> (have := congrArg Fin.val hcol; dsimp at this; omega)
        have hq2 : p = q₂ := by
          by_contra hne; simp only [dif_neg hne] at h2
          have hcol := h2.2; split_ifs at hcol <;> (have := congrArg Fin.val hcol; dsimp at this; omega)
        exact Prod.ext (hq1.symm.trans hq2) (by linear_combination -heq)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨(p, x - z), ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowupPermColoring, dif_pos rfl]
        refine ⟨fun h => hz.1 (by have := (Prod.mk.inj h).2; linear_combination -this), ?_⟩
        ext; simpa [sub_sub_cancel] using hz.2
    rw [hbij]
    exact circBlock_fiber_card hr hs ⟨i.val, hi⟩
  · -- Cross color: exact 1 neighbor in each of the t - 1 = 2 * r other parts!
    let j : Fin s := ⟨i.val - l_in, by have := i.isLt; omega⟩
    have hbij : (Finset.univ.filter fun u : Fin t × ZMod s =>
        u ≠ (p, x) ∧ (blowupPermColoring hr hl_in hs π).col (p, x) u = i).card =
        ((Finset.univ : Finset (Fin t)).erase p).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · rintro ⟨q, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowupPermColoring] at hu
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ q⟩
        intro hqp; subst hqp
        simp only [dif_pos rfl] at hu
        have hv := congrArg Fin.val hu.2; have := circBlock_lt hr hl_in hs (x - y); dsimp at hv; omega
      · rintro ⟨q₁, y₁⟩ h1 ⟨q₂, y₂⟩ h2 hq
        dsimp at hq; subst hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowupPermColoring] at h1 h2
        have hpq : p ≠ q₁ := by
          intro h'; subst h'; simp only [dif_pos rfl] at h1
          have hv := congrArg Fin.val h1.2; have := circBlock_lt hr hl_in hs (x - y₁); dsimp at hv; omega
        simp only [dif_neg hpq] at h1 h2
        by_cases hlt : p < q₁
        · simp only [dif_pos hlt] at h1 h2
          have hveq : (π ⟨(p, q₁), hlt⟩ (zmodToFin (x + y₁))).val =
              (π ⟨(p, q₁), hlt⟩ (zmodToFin (x + y₂))).val := by
            have := congrArg Fin.val (h1.2.trans h2.2.symm); dsimp at this; omega
          have hxy : x + y₁ = x + y₂ := zmodToFin_injective ((π ⟨(p, q₁), hlt⟩).injective (Fin.ext hveq))
          exact Prod.ext rfl (by linear_combination hxy)
        · simp only [dif_neg hlt] at h1 h2
          have hgt : q₁ < p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hpq)
          have hveq : (π ⟨(q₁, p), hgt⟩ (zmodToFin (y₁ + x))).val =
              (π ⟨(q₁, p), hgt⟩ (zmodToFin (y₂ + x))).val := by
            have := congrArg Fin.val (h1.2.trans h2.2.symm); dsimp at this; omega
          have hxy : y₁ + x = y₂ + x := zmodToFin_injective ((π ⟨(q₁, p), hgt⟩).injective (Fin.ext hveq))
          exact Prod.ext rfl (by linear_combination hxy)
      · intro q hq
        rw [Finset.mem_erase] at hq
        have hpq : p ≠ q := Ne.symm hq.1
        by_cases hlt : p < q
        · obtain ⟨z, hz⟩ := zmodToFin_surjective ((π ⟨(p, q), hlt⟩).symm j)
          refine ⟨(q, z - x), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowupPermColoring,
            dif_neg hpq, dif_pos hlt]
          refine ⟨fun h => hpq (Prod.mk.inj h).1.symm, ?_⟩
          ext; dsimp only; rw [add_sub_cancel, hz, Equiv.apply_symm_apply]; dsimp only [j]; omega
        · have hgt : q < p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hpq)
          obtain ⟨z, hz⟩ := zmodToFin_surjective ((π ⟨(q, p), hgt⟩).symm j)
          refine ⟨(q, z - x), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowupPermColoring,
            dif_neg hpq, dif_neg hlt]
          refine ⟨fun h => hpq (Prod.mk.inj h).1.symm, ?_⟩
          ext; dsimp only; rw [sub_add_cancel, hz, Equiv.apply_symm_apply]; dsimp only [j]; omega
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
    omega

/-- Elementary bound `a * b ≤ 2 * l_in` whenever `a.choose 2 + b.choose 2 ≤ l_in` and `1 ≤ l_in`. -/
lemma mul_le_two_mul_of_choose_add {a b l_in : ℕ} (hl : 1 ≤ l_in)
    (h : a.choose 2 + b.choose 2 ≤ l_in) : a * b ≤ 2 * l_in := by
  have ha : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self a))
  have hb : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self b))
  have hsum : a * (a - 1) + b * (b - 1) ≤ 2 * l_in := by omega
  rcases a with _ | _ | a'
  · simp
  · rcases b with _ | _ | b'
    · simp
    · omega
    · simp only [Nat.add_sub_cancel] at hsum; nlinarith
  · rcases b with _ | _ | b'
    · simp
    · simp only [Nat.add_sub_cancel] at hsum; nlinarith
    · simp only [Nat.add_sub_cancel] at hsum
      have hcs : 2 * ((a' + 2) * (b' + 2)) ≤ (a' + 2) ^ 2 + (b' + 2) ^ 2 := by
        zify; nlinarith [sq_nonneg (((a' : ℤ) + 2) - ((b' : ℤ) + 2))]
      nlinarith

/-- **First-Moment Existence Theorem:**
If `(t * s)^q * s! < q! * (s - 2 * l_in + 1)^s`, then there EXISTS a permutation tuple
`π : {p : Fin t × Fin t // p.1 < p.2} → Equiv.Perm (Fin s)` such that
`blowupPermColoring π` contains no rainbow `K_q`. -/
theorem exists_noRainbow_blowupPerm {q t r l_in s : ℕ} [NeZero s]
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hl_in : 1 ≤ l_in)
    (hs : s = 2 * r * l_in + 1) (hl_sum : l_in + s = q.choose 2)
    (hB_le : 2 * l_in ≤ s)
    (hineq : (t * s) ^ q * s.factorial < q.factorial * (s - 2 * l_in + 1) ^ s) :
    ∃ π : {p : Fin t × Fin t // p.1 < p.2} → Equiv.Perm (Fin s),
      (blowupPermColoring hr hl_in hs π).NoRainbowClique q := by
  classical
  let I := {p : Fin t × Fin t // p.1 < p.2}
  let Ω := I → Equiv.Perm (Fin s)
  let V := Fin t × ZMod s
  let Cliques := (Finset.univ : Finset V).powersetCard q
  -- Predicate: S is a rainbow clique under C_π
  let IsRb (π : Ω) (S : Finset V) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
      (blowupPermColoring hr hl_in hs π).col a b ≠ (blowupPermColoring hr hl_in hs π).col c d
  -- Step 1: Bound per-clique count `({π | IsRb π S}).card * (s - 2*l_in + 1)^s ≤ s! * |Ω|`!
  have hper_clique : ∀ S ∈ Cliques,
      (Finset.univ.filter fun π : Ω => IsRb π S).card * (s - 2 * l_in + 1) ^ s ≤
        s.factorial * Fintype.card Ω := by
    intro S hS
    have hScard : S.card = q := (Finset.mem_powersetCard.mp hS).2
    let P : Fin t → Finset (ZMod s) := fun i => Finset.univ.filter (fun x => (i, x) ∈ S)
    have hmemP : ∀ i x, x ∈ P i ↔ (i, x) ∈ S := fun i x => by simp [P]
    have hsumP : ∑ i : Fin t, (P i).card = q := by
      have hbi : S = Finset.univ.biUnion (fun i : Fin t => (P i).image (fun x => (i, x))) := by
        ext ⟨i, x⟩
        constructor
        · intro h
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x, (hmemP i x).mpr h, rfl⟩⟩
        · intro h
          rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp hj with ⟨y, hy, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact (hmemP j y).mp hy
      rw [← hScard, hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro i _
        exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hij (Prod.mk.inj heq).1.symm
    -- Define cross pre-image set E e = {(x + y) as Fin s | x ∈ P e.1, y ∈ P e.2} for each e ∈ I
    let E : I → Finset (Fin s) := fun e =>
      ((P e.1.1) ×ˢ (P e.1.2)).image (fun xy => zmodToFin (xy.1 + xy.2))
    -- Check if ∑ e, (E e).card = s AND ∑ i, (P i).card.choose 2 = l_in; otherwise filter is EMPTY!
    by_cases hvalid : (∑ i : Fin t, (P i).card.choose 2 = l_in) ∧
                      (∀ e : I, (E e).card = (P e.1.1).card * (P e.1.2).card)
    · obtain ⟨hin_eq, hE_card⟩ := hvalid
      -- Show ∑ e : I, (E e).card = s!
      have hsumE : ∑ e : I, (E e).card = s := by
        -- Standard identity: 2 * (∑ i < j, a_i * a_j) + ∑ i, a_i * (a_i - 1) = q * (q - 1)
        have hcross_sum : ∑ e : I, (P e.1.1).card * (P e.1.2).card = s := by
          have hsq : (∑ i : Fin t, (P i).card) ^ 2 =
              (∑ i : Fin t, (P i).card ^ 2) + 2 * ∑ e : I, (P e.1.1).card * (P e.1.2).card := by
            rw [sq, Finset.sum_mul_sum]
            have hpart : (Finset.univ : Finset (Fin t × Fin t)) =
                (Finset.univ.filter fun p : Fin t × Fin t => p.1 = p.2) ∪
                ((Finset.univ.filter fun p : Fin t × Fin t => p.1 < p.2) ∪
                 (Finset.univ.filter fun p : Fin t × Fin t => p.2 < p.1)) := by
              ext ⟨a, b⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
              rcases lt_trichotomy a b with h | h | h <;> tauto
            have hsum_all : ∑ p : Fin t × Fin t, (P p.1).card * (P p.2).card =
                (∑ i : Fin t, (P i).card ^ 2) + 2 * ∑ e : I, (P e.1.1).card * (P e.1.2).card := by
              rw [show (∑ p : Fin t × Fin t, (P p.1).card * (P p.2).card) =
                ∑ p ∈ (Finset.univ : Finset (Fin t × Fin t)), (P p.1).card * (P p.2).card from rfl, hpart]
              rw [Finset.sum_union, Finset.sum_union]
              · have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin t × Fin t => p.1 = p.2),
                    (P p.1).card * (P p.2).card = ∑ i : Fin t, (P i).card ^ 2 := by
                  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
                  · intro p _; exact Finset.mem_univ _
                  · intro p₁ h1 p₂ h2 heq
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                    exact Prod.ext heq (h1.symm.trans (heq.trans h2))
                  · intro i _; exact ⟨(i, i), by simp, rfl⟩
                  · intro p hp
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                    rw [hp, sq]
                have hlt : ∑ p ∈ Finset.univ.filter (fun p : Fin t × Fin t => p.1 < p.2),
                    (P p.1).card * (P p.2).card = ∑ e : I, (P e.1.1).card * (P e.1.2).card := by
                  refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro _ _ _ _ h; exact congrArg Subtype.val h
                  · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
                  · intro _ _; rfl
                have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin t × Fin t => p.2 < p.1),
                    (P p.1).card * (P p.2).card = ∑ e : I, (P e.1.1).card * (P e.1.2).card := by
                  refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro p₁ _ p₂ _ h
                    have h' := Prod.mk.inj (congrArg Subtype.val h)
                    exact Prod.ext h'.2 h'.1
                  · intro e _; exact ⟨(e.1.2, e.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
                  · intro p _; exact mul_comm _ _
                rw [hdiag, hlt, hgt]; ring
              · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact absurd h1 (not_lt.mpr (le_of_lt h2))
              · rw [Finset.disjoint_left]; intro p h1 h2
                simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2
                rcases h2 with h2 | h2 <;> exact lt_irrefl p.1 (h1 ▸ h2)
            rw [← Fintype.sum_prod_type', hsum_all]
          rw [hsumP] at hsq
          have h2in : 2 * ∑ i : Fin t, (P i).card.choose 2 + ∑ i : Fin t, (P i).card =
              ∑ i : Fin t, (P i).card ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            have hc : 2 * (P i).card.choose 2 = (P i).card * ((P i).card - 1) := by
              rw [Nat.choose_two_right]
              exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))
            rw [hc, sq]
            cases (P i).card with
            | zero => simp
            | succ n => simp [Nat.mul_succ, add_comm]
          have h2q : 2 * q.choose 2 + q = q ^ 2 := by
            have hc : 2 * q.choose 2 = q * (q - 1) := by
              rw [Nat.choose_two_right]
              exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self q))
            rw [hc, sq]; cases q with | zero => simp | succ n => simp [Nat.mul_succ, add_comm]
          rw [hin_eq, hsumP] at h2in
          omega
        calc ∑ e : I, (E e).card = ∑ e : I, (P e.1.1).card * (P e.1.2).card :=
              Finset.sum_congr rfl (fun e _ => hE_card e)
          _ = s := hcross_sum
      -- Every rainbow π makes {(E e).image (π e)} pairwise disjoint!
      have hsubM : (Finset.univ.filter fun π : Ω => IsRb π S) ⊆
          Finset.univ.filter fun π : Ω =>
            ∀ e₁ e₂ : I, e₁ ≠ e₂ → Disjoint ((E e₁).image (π e₁)) ((E e₂).image (π e₂)) := by
        intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        intro e₁ e₂ hene
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rcases Finset.mem_image.mp hc1 with ⟨z₁, hz₁, rfl⟩
        rcases Finset.mem_image.mp hc2 with ⟨z₂, hz₂, hceq⟩
        rcases Finset.mem_image.mp hz₁ with ⟨⟨x₁, y₁⟩, hxy1, rfl⟩
        rcases Finset.mem_image.mp hz₂ with ⟨⟨x₂, y₂⟩, hxy2, rfl⟩
        rcases Finset.mem_product.mp hxy1 with ⟨hx₁, hy₁⟩
        rcases Finset.mem_product.mp hxy2 with ⟨hx₂, hy₂⟩
        have hp1 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2
        have hp2 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
        have hne_sym : s((e₁.1.1, x₁), (e₁.1.2, y₁)) ≠ s((e₂.1.1, x₂), (e₂.1.2, y₂)) := by
          intro hs'; rw [Sym2.eq_iff] at hs'
          rcases hs' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hene (Subtype.ext (Prod.ext (Prod.mk.inj h1').1 (Prod.mk.inj h2').1))
          · have hlt1 := e₁.2; have hlt2 := e₂.2
            rw [(Prod.mk.inj h1').1, (Prod.mk.inj h2').1] at hlt1
            exact lt_asymm hlt1 hlt2
        have hcol_eq : (blowupPermColoring hr hl_in hs π).col (e₁.1.1, x₁) (e₁.1.2, y₁) =
            (blowupPermColoring hr hl_in hs π).col (e₂.1.1, x₂) (e₂.1.2, y₂) := by
          simp only [blowupPermColoring, dif_neg hp1, dif_neg hp2, dif_pos e₁.2, dif_pos e₂.2]
          ext; dsimp; rw [hceq]
        exact hπ (e₁.1.1, x₁) ((hmemP _ _).mp hx₁) (e₁.1.2, y₁) ((hmemP _ _).mp hy₁)
          (e₂.1.1, x₂) ((hmemP _ _).mp hx₂) (e₂.1.2, y₂) ((hmemP _ _).mp hy₂)
          (fun h => hp1 (congrArg Prod.fst h)) (fun h => hp2 (congrArg Prod.fst h)) hne_sym hcol_eq
      -- Apply card_disjoint_images_le and factorial_mul_pow_le!
      have hM_le := card_disjoint_images_le E hsumE
      have hcard_le : (Finset.univ.filter fun π : Ω => IsRb π S).card ≤
          s.factorial * ∏ e : I, (s - (E e).card).factorial :=
        le_trans (Finset.card_le_card hsubM) hM_le
      have hprod_le : (∏ e : I, (s - (E e).card).factorial) * (s - 2 * l_in + 1) ^ s ≤
          Fintype.card Ω := by
        have hΩ : Fintype.card Ω = ∏ _e : I, s.factorial := by
          simp [Ω, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
        have hpow_eq : (s - 2 * l_in + 1) ^ s = ∏ e : I, (s - 2 * l_in + 1) ^ (E e).card := by
          rw [Finset.prod_pow_eq_pow_sum, hsumE]
        rw [hΩ, hpow_eq, ← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod'
        intro e _
        have he_le : (E e).card ≤ 2 * l_in := by
          rw [hE_card e]
          have hpair_le : (P e.1.1).card.choose 2 + (P e.1.2).card.choose 2 ≤ l_in := by
            rw [← hin_eq]
            have hsub2 : ({e.1.1, e.1.2} : Finset (Fin t)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum2 : ∑ x ∈ ({e.1.1, e.1.2} : Finset (Fin t)), (P x).card.choose 2 ≤
                ∑ x : Fin t, (P x).card.choose 2 :=
              Finset.sum_le_sum_of_subset hsub2
            rw [Finset.sum_pair (ne_of_lt e.2)] at hsum2
            exact hsum2
          exact mul_le_two_mul_of_choose_add hl_in hpair_le
        exact factorial_mul_pow_le hB_le (E e).card he_le
      calc (Finset.univ.filter fun π : Ω => IsRb π S).card * (s - 2 * l_in + 1) ^ s
          ≤ (s.factorial * ∏ e : I, (s - (E e).card).factorial) * (s - 2 * l_in + 1) ^ s :=
            Nat.mul_le_mul_right _ hcard_le
        _ = s.factorial * ((∏ e : I, (s - (E e).card).factorial) * (s - 2 * l_in + 1) ^ s) := by ring
        _ ≤ s.factorial * Fintype.card Ω := Nat.mul_le_mul_left _ hprod_le
    · -- Invalid partition or pre-permutation cross collision => ZERO rainbow π!
      have hempty : Finset.univ.filter (fun π : Ω => IsRb π S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have hrb := (Finset.mem_filter.mp hπ).2
        apply hvalid
        constructor
        · -- Show ∑ i, (P i).card.choose 2 = l_in via internal ≤ l_in and cross ≤ s
          let E_all := S.powersetCard 2
          let E_in := E_all.filter (fun e => ∃ i : Fin t, ∀ u ∈ e, u.1 = i)
          let E_out := E_all.filter (fun e => ¬ ∃ i : Fin t, ∀ u ∈ e, u.1 = i)
          have hE_all : E_all.card = l_in + s := by rw [Finset.card_powersetCard, hScard, hl_sum]
          have hE_split : E_in.card + E_out.card = l_in + s := by
            rw [← Finset.card_union_of_disjoint, ← hE_all]
            · congr 1; ext e; simp only [E_in, E_out, Finset.mem_union, Finset.mem_filter]; tauto
            · rw [Finset.disjoint_filter]; intro e _ h1 h2; exact h2 h1
          have hE_in_eq : E_in.card = ∑ i : Fin t, (P i).card.choose 2 := by
            have hbi : E_in = Finset.univ.biUnion (fun i : Fin t =>
                ((P i).powersetCard 2).image (fun u => u.image (fun x => (i, x)))) := by
              ext e
              simp only [E_in, E_all, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion,
                Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨⟨hesub, hecard⟩, i, hi⟩
                refine ⟨i, e.image Prod.snd, ⟨?_, ?_⟩, ?_⟩
                · intro x hx
                  rcases Finset.mem_image.mp hx with ⟨⟨j, y⟩, hm, rfl⟩
                  have hj := hi (j, y) hm; subst hj; exact (hmemP j y).mpr (hesub hm)
                · rw [Finset.card_image_of_injOn]
                  · exact hecard
                  · intro u hu v hv huv; exact Prod.ext ((hi u hu).trans (hi v hv).symm) huv
                · ext ⟨j, y⟩; simp only [Finset.mem_image]
                  constructor
                  · rintro ⟨x, ⟨u, hu, rfl⟩, heq⟩
                    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    have hiu : (i, u.2) = u := Prod.ext (hi u hu).symm rfl
                    rwa [hiu]
                  · intro hm; exact ⟨y, ⟨(j, y), hm, rfl⟩, Prod.ext (hi (j, y) hm).symm rfl⟩
              · rintro ⟨i, u, ⟨husub, hucard⟩, rfl⟩
                refine ⟨⟨?_, ?_⟩, i, ?_⟩
                · intro w hw; rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩; exact (hmemP i x).mp (husub hx)
                · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hucard]
                · intro w hw; rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩; rfl
            rw [hbi, Finset.card_biUnion]
            · apply Finset.sum_congr rfl; intro i _
              rw [Finset.card_image_of_injective, Finset.card_powersetCard]
              intro u₁ u₂ h; dsimp only at h; ext x
              have hx : (i, x) ∈ u₁.image (fun y => (i, y)) ↔ (i, x) ∈ u₂.image (fun y => (i, y)) := by rw [h]
              simpa using hx
            · intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro e h1 h2
              rcases Finset.mem_image.mp h1 with ⟨u₁, hu1, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hu1).2]; omega)
              have hm : (i, x) ∈ u₂.image (fun y => (j, y)) := by rw [heq]; exact Finset.mem_image_of_mem _ hx
              rcases Finset.mem_image.mp hm with ⟨_, _, h'⟩; exact hij (Prod.mk.inj h').1.symm
          -- Map each e ∈ E_all to its color in Fin (l_in + s)
          have edgeCol : ∀ e : Finset V, e ∈ E_all → ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ e = {u, v} := by
            intro e he
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
            exact ⟨u, by simp, v, by simp, huv, rfl⟩
          let colE : Finset V → Fin (l_in + s) := fun e =>
            if h : e ∈ E_all then
              (blowupPermColoring hr hl_in hs π).col (edgeCol e h).choose (edgeCol e h).choose_spec.2.choose
            else ⟨0, by omega⟩
          have hcolE_spec : ∀ e (he : e ∈ E_all) u v, u ≠ v → e = {u, v} →
              colE e = (blowupPermColoring hr hl_in hs π).col u v := by
            intro e he u v huv heq
            simp only [colE, dif_pos he]
            set u' := (edgeCol e he).choose
            set v' := (edgeCol e he).choose_spec.2.choose
            change (blowupPermColoring hr hl_in hs π).col u' v' = (blowupPermColoring hr hl_in hs π).col u v
            have hspec := (edgeCol e he).choose_spec.2.choose_spec
            have hpair : ({u', v'} : Finset _) = {u, v} := hspec.2.2.symm.trans heq
            have hu' : u' = u ∨ u' = v := by
              have hmem : u' ∈ ({u, v} : Finset _) := by rw [← hpair]; simp
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
            have hv' : v' = u ∨ v' = v := by
              have hmem : v' ∈ ({u, v} : Finset _) := by rw [← hpair]; simp
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
            rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
            · exact absurd (hu'.trans hv'.symm) hspec.2.1
            · rw [hu', hv']
            · rw [hu', hv']; exact (blowupPermColoring hr hl_in hs π).symm v u huv.symm
            · exact absurd (hu'.trans hv'.symm) hspec.2.1
          have hcolE_inj : Set.InjOn colE (E_all : Set _) := by
            intro e₁ h1 e₂ h2 hceq
            obtain ⟨u₁, _, v₁, _, hne1, heq1⟩ := edgeCol e₁ h1
            obtain ⟨u₂, _, v₂, _, hne2, heq2⟩ := edgeCol e₂ h2
            rw [hcolE_spec e₁ h1 u₁ v₁ hne1 heq1, hcolE_spec e₂ h2 u₂ v₂ hne2 heq2] at hceq
            by_contra hne_e
            have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := by
              intro hs'; apply hne_e; rw [heq1, heq2]; rw [Sym2.eq_iff] at hs'
              rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Finset.pair_comm _ _
            exact hrb u₁ ((Finset.mem_powersetCard.mp h1).1 (by rw [heq1]; simp))
              v₁ ((Finset.mem_powersetCard.mp h1).1 (by rw [heq1]; simp))
              u₂ ((Finset.mem_powersetCard.mp h2).1 (by rw [heq2]; simp))
              v₂ ((Finset.mem_powersetCard.mp h2).1 (by rw [heq2]; simp))
              hne1 hne2 hne_s hceq
          have hE_in_le : E_in.card ≤ l_in := by
            have hsub : E_in.image (fun e => (colE e).val) ⊆ Finset.range l_in := by
              intro c hc; rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
              have he_all := (Finset.mem_filter.mp he).1
              obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
              obtain ⟨u, hu, v, hv, huv, heq⟩ := edgeCol e he_all
              rw [hcolE_spec e he_all u v huv heq, Finset.mem_range]
              simp only [blowupPermColoring, dif_pos ((hi u hu).trans (hi v hv).symm)]
              exact circBlock_lt hr hl_in hs (u.2 - v.2)
            have hinj : Set.InjOn (fun e => (colE e).val) (E_in : Set _) :=
              fun e₁ h1 e₂ h2 hv => hcolE_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (Fin.ext hv)
            calc E_in.card = (E_in.image (fun e => (colE e).val)).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.range l_in).card := Finset.card_le_card hsub
              _ = l_in := Finset.card_range l_in
          have hE_out_le : E_out.card ≤ s := by
            have hsub : E_out.image (fun e => (colE e).val - l_in) ⊆ Finset.range s := by
              intro c hc; rcases Finset.mem_image.mp hc with ⟨e, _, rfl⟩
              rw [Finset.mem_range]; have := (colE e).isLt; omega
            have hinj : Set.InjOn (fun e => (colE e).val - l_in) (E_out : Set _) := by
              intro e₁ h1 e₂ h2 hv
              have hge : ∀ e ∈ E_out, l_in ≤ (colE e).val := by
                intro e he
                have he_all := (Finset.mem_filter.mp he).1
                have hnot := (Finset.mem_filter.mp he).2
                obtain ⟨u, _, v, _, huv, heq⟩ := edgeCol e he_all
                have hne1 : u.1 ≠ v.1 := by
                  intro h12; apply hnot; refine ⟨u.1, fun w hw => ?_⟩
                  rw [heq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · rfl
                  · exact h12.symm
                rw [hcolE_spec e he_all u v huv heq]
                simp only [blowupPermColoring, dif_neg hne1]
                split_ifs <;> (dsimp; omega)
              have h1' := hge e₁ h1; have h2' := hge e₂ h2
              dsimp only at hv
              exact hcolE_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (Fin.ext (by omega))
            calc E_out.card = (E_out.image (fun e => (colE e).val - l_in)).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.range s).card := Finset.card_le_card hsub
              _ = s := Finset.card_range s
          omega
        · -- Show (E e).card = (P e.1.1).card * (P e.1.2).card for every e ∈ I!
          intro e
          rw [← Finset.card_product (P e.1.1) (P e.1.2)]
          apply Finset.card_image_of_injOn
          rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hsum_eq
          rcases Finset.mem_product.mp h1 with ⟨hx₁, hy₁⟩
          rcases Finset.mem_product.mp h2 with ⟨hx₂, hy₂⟩
          have hxy : x₁ + y₁ = x₂ + y₂ := zmodToFin_injective hsum_eq
          by_contra hne
          have hp : e.1.1 ≠ e.1.2 := ne_of_lt e.2
          have hne_s : s((e.1.1, x₁), (e.1.2, y₁)) ≠ s((e.1.1, x₂), (e.1.2, y₂)) := by
            intro hs'; rw [Sym2.eq_iff] at hs'
            rcases hs' with ⟨h1', h2'⟩ | ⟨h1', _⟩
            · exact hne (Prod.ext (Prod.mk.inj h1').2 (Prod.mk.inj h2').2)
            · exact hp (Prod.mk.inj h1').1
          exact hrb (e.1.1, x₁) ((hmemP _ _).mp hx₁) (e.1.2, y₁) ((hmemP _ _).mp hy₁)
            (e.1.1, x₂) ((hmemP _ _).mp hx₂) (e.1.2, y₂) ((hmemP _ _).mp hy₂)
            (fun h => hp (congrArg Prod.fst h)) (fun h => hp (congrArg Prod.fst h)) hne_s
            (by ext; simp only [blowupPermColoring, dif_neg hp, dif_pos e.2, Fin.val_mk, hxy])
      rw [hempty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  -- Step 2: Sum over all S ∈ Cliques and swap double sum to get an element π with 0 rainbow cliques!
  let badCount (π : Ω) : ℕ := (Cliques.filter fun S => IsRb π S).card
  have hsum_swap : ∑ π : Ω, badCount π = ∑ S ∈ Cliques, (Finset.univ.filter fun π : Ω => IsRb π S).card := by
    simp only [badCount, Finset.card_filter]
    convert Finset.sum_comm
  have hCliques_card : Cliques.card = (t * s).choose q := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hchoose_le : Cliques.card * q.factorial ≤ (t * s) ^ q := by
    rw [hCliques_card, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (t * s) q
  have htotal_lt : (∑ π : Ω, badCount π) < Fintype.card Ω := by
    have hΩ_pos : 0 < Fintype.card Ω := by
      have : Nonempty Ω := ⟨fun _ => 1⟩
      exact Fintype.card_pos
    have hpow_pos : 0 < (s - 2 * l_in + 1) ^ s := Nat.pow_pos (by omega)
    have hqfac_pos : 0 < q.factorial := Nat.factorial_pos q
    have hmul : (∑ π : Ω, badCount π) * (s - 2 * l_in + 1) ^ s * q.factorial <
        Fintype.card Ω * (s - 2 * l_in + 1) ^ s * q.factorial := by
      calc (∑ π : Ω, badCount π) * (s - 2 * l_in + 1) ^ s * q.factorial
          = (∑ S ∈ Cliques, (Finset.univ.filter fun π : Ω => IsRb π S).card * (s - 2 * l_in + 1) ^ s) * q.factorial := by
            rw [hsum_swap, Finset.sum_mul]
        _ ≤ (∑ _S ∈ Cliques, s.factorial * Fintype.card Ω) * q.factorial := by
            apply Nat.mul_le_mul_right
            exact Finset.sum_le_sum hper_clique
        _ = (Cliques.card * q.factorial) * s.factorial * Fintype.card Ω := by
            simp [Finset.sum_const]; ring
        _ ≤ (t * s) ^ q * s.factorial * Fintype.card Ω := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_right _ hchoose_le
        _ < q.factorial * (s - 2 * l_in + 1) ^ s * Fintype.card Ω :=
            Nat.mul_lt_mul_of_pos_right hineq hΩ_pos
        _ = Fintype.card Ω * (s - 2 * l_in + 1) ^ s * q.factorial := by ring
    have hpos : 0 < (s - 2 * l_in + 1) ^ s * q.factorial := Nat.mul_pos hpow_pos hqfac_pos
    have hmul' : (∑ π : Ω, badCount π) * ((s - 2 * l_in + 1) ^ s * q.factorial) <
        Fintype.card Ω * ((s - 2 * l_in + 1) ^ s * q.factorial) := by
      simpa only [mul_assoc] using hmul
    exact Nat.lt_of_mul_lt_mul_right hmul'
  have hsum_lt : ∑ π : Ω, badCount π < ∑ _π : Ω, 1 := by simpa using htotal_lt
  obtain ⟨π, _, hπ_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hπ0 : badCount π = 0 := by omega
  refine ⟨π, ?_⟩
  intro S hS
  by_contra hrb
  push Not at hrb
  have hmem : S ∈ Cliques.filter (fun T => IsRb π T) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, hrb⟩
  have hpos : 0 < badCount π := Finset.card_pos.mpr ⟨S, hmem⟩
  omega

/-! ### Elementary Factorial Inequality `(t * s)^q * s! < q! * (s - 2*l_in + 1)^s` for `q ≥ 16` -/

/-- 5-line elementary factorial upper bound: `n! ≤ e * n * (n / e)^n` for `n ≥ 1`. -/
lemma factorial_le_exp_mul (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one]
      field_simp; linarith
    | succ m =>
      set a := m + 1
      have ha1 : 1 ≤ a := by omega
      have ha_pos : (0 : ℝ) < a := by positivity
      have ha1_pos : (0 : ℝ) < a + 1 := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hih := ih ha1
      -- Key step: e ≤ ((a + 1) / a)^(a + 1) from 1 - 1/(a+1) ≤ exp(-1/(a+1))!
      have hstep : Real.exp 1 * (a : ℝ) ^ (a + 1) ≤ ((a + 1 : ℕ) : ℝ) ^ (a + 1) := by
        have h1 := Real.add_one_le_exp (-(1 / ((a + 1 : ℕ) : ℝ)))
        have hlhs : -(1 / ((a + 1 : ℕ) : ℝ)) + 1 = (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [hlhs] at h1
        have hpow : ((a : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ (a + 1) ≤
            (Real.exp (-(1 / ((a + 1 : ℕ) : ℝ)))) ^ (a + 1) :=
          pow_le_pow_left₀ (by positivity) h1 (a + 1)
        rw [← Real.exp_nat_mul] at hpow
        have hexp_eq : ((a + 1 : ℕ) : ℝ) * -(1 / ((a + 1 : ℕ) : ℝ)) = -1 := by
          field_simp
        rw [hexp_eq, Real.exp_neg, div_pow] at hpow
        have hden_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) ^ (a + 1) := by positivity
        rw [div_le_iff₀ hden_pos] at hpow
        calc Real.exp 1 * (a : ℝ) ^ (a + 1)
            ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * ((a + 1 : ℕ) : ℝ) ^ (a + 1)) := by
              gcongr
          _ = ((a + 1 : ℕ) : ℝ) ^ (a + 1) := by field_simp
      rw [show a + 1 = m + 2 from rfl] at hstep
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * (a.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      calc ((m + 2 : ℕ) : ℝ) * (a.factorial : ℝ)
          ≤ ((m + 2 : ℕ) : ℝ) * (Real.exp 1 * a * ((a : ℝ) / Real.exp 1) ^ a) := by gcongr
        _ = ((m + 2 : ℕ) : ℝ) * (Real.exp 1 * (a : ℝ) ^ (a + 1)) / (Real.exp 1) ^ a := by
            rw [div_pow]; field_simp; ring
        _ ≤ ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (m + 2) / (Real.exp 1) ^ a := by
            gcongr
        _ = Real.exp 1 * ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) / Real.exp 1) ^ (m + 2) := by
            rw [div_pow, show m + 2 = a + 1 from rfl, pow_succ (Real.exp 1) a]
            field_simp

/-- Elementary lower bound `(q / e)^q ≤ q!` from `q^q / q! ≤ exp q`. -/
lemma pow_div_exp_le_factorial (q : ℕ) :
    ((q : ℝ) / Real.exp 1) ^ q ≤ (q.factorial : ℝ) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp (q : ℝ) :=
    Real.pow_div_factorial_le_exp (q : ℝ) (Nat.cast_nonneg q) q
  rw [show Real.exp (q : ℝ) = (Real.exp 1) ^ q by rw [← Real.exp_nat_mul, mul_one]] at h1
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- Induction bound: `3 * q^2 < 2 ^ (q / 2 - 2)` for all `q ≥ 28`. -/
lemma three_mul_sq_lt_two_pow (q : ℕ) (hq : 28 ≤ q) :
    3 * q ^ 2 < 2 ^ (q / 2 - 2) := by
  have haux : ∀ m : ℕ, 12 ≤ m → 3 * (2 * m + 5) ^ 2 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hsq : 3 * (2 * (k + 1) + 5) ^ 2 ≤ 2 * (3 * (2 * k + 5) ^ 2) := by nlinarith
      calc 3 * (2 * (k + 1) + 5) ^ 2 ≤ 2 * (3 * (2 * k + 5) ^ 2) := hsq
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have h1 := haux (q / 2 - 2) (by omega)
  have h2 : q ≤ 2 * (q / 2 - 2) + 5 := by omega
  calc 3 * q ^ 2 ≤ 3 * (2 * (q / 2 - 2) + 5) ^ 2 := by nlinarith
    _ < 2 ^ (q / 2 - 2) := h1

/-- Exact `ℕ` factorial inequality for all `q ≥ 16` with `Even (q.choose 2)`. -/
lemma blowup_ineq_ge_28 {q t l_in s : ℕ} (hq : 28 ≤ q)
    (ht : t ≤ q + 1) (hl_sum : l_in + s = q.choose 2) (h2lin : 2 * l_in ≤ q + 1) :
    (t * s) ^ q * s.factorial < q.factorial * (s - 2 * l_in + 1) ^ s := by
  have h2l : 2 * q.choose 2 = q * (q - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self q))
  have hs_lo : q * (q - 1) ≤ 2 * s + (q + 1) := by omega
  have hs_ge1 : 1 ≤ s := by
    zify [show 1 ≤ q by omega] at h2l hs_lo ⊢; nlinarith
  have hs_le : 2 * s ≤ q ^ 2 := by
    zify [show 1 ≤ q by omega] at h2l hl_sum ⊢; nlinarith
  have hB_le : 2 * l_in ≤ s := by
    zify [show 1 ≤ q by omega] at h2l hs_lo h2lin ⊢; nlinarith
  -- Work in ℝ using factorial_le_exp_mul & pow_div_exp_le_factorial
  suffices hR : ((t * s : ℕ) : ℝ) ^ q * (s.factorial : ℝ) <
      (q.factorial : ℝ) * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s by
    exact_mod_cast hR
  have he_lo : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : (0 : ℝ) < Real.exp 1 := by linarith
  have hq_pos : (0 : ℝ) < q := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  -- Bound (1): e * t * s / q ≤ 2 * q^2
  have hterm1 : Real.exp 1 * (t * s : ℕ) / (q : ℝ) ≤ (2 * q ^ 2 : ℕ) := by
    have hts : ((t * s : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((q : ℝ) ^ 2 / 2) := by
      have ht' : (t : ℝ) ≤ q + 1 := by exact_mod_cast ht
      have hs' : (s : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
        have : (2 * s : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hs_le
        linarith
      push_cast; nlinarith
    rw [div_le_iff₀ hq_pos]
    have hq28 : (28 : ℝ) ≤ q := by exact_mod_cast hq
    have hlin : Real.exp 1 * ((q + 1 : ℝ) / 2) ≤ 2 * (q : ℝ) := by nlinarith
    push_cast
    calc Real.exp 1 * ((t : ℝ) * (s : ℝ))
        ≤ Real.exp 1 * ((q + 1 : ℝ) * ((q : ℝ) ^ 2 / 2)) := by
          have : (t : ℝ) * (s : ℝ) ≤ (q + 1 : ℝ) * ((q : ℝ) ^ 2 / 2) := by
            simpa [Nat.cast_mul] using hts
          gcongr
      _ = (Real.exp 1 * ((q + 1 : ℝ) / 2)) * (q : ℝ) ^ 2 := by ring
      _ ≤ (2 * (q : ℝ)) * (q : ℝ) ^ 2 := by gcongr
      _ = 2 * (q : ℝ) ^ 2 * (q : ℝ) := by ring
  -- Bound (2): e * s ≤ 3 * q^2
  have hterm2 : Real.exp 1 * (s : ℝ) ≤ (3 * q ^ 2 : ℕ) := by
    have hs' : (s : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
      have : (2 * s : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hs_le
      linarith
    push_cast; nlinarith
  -- Bound (3): 2 ≤ e * (s - 2*l_in + 1) / s
  have hterm3 : (2 : ℝ) ≤ Real.exp 1 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    have hsub : ((s - 2 * l_in + 1 : ℕ) : ℝ) = (s : ℝ) - (2 * l_in : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hB_le]; push_cast; rfl
    have hq_le_s : 4 * (q : ℝ) ≤ (s : ℝ) := by
      have hnat : 8 * q ≤ 2 * s := by
        zify [show 1 ≤ q by omega] at h2l hs_lo ⊢; nlinarith
      have : (8 * q : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hnat
      linarith
    have h2lin' : (2 * l_in : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast h2lin
    have hsub_nn : (0 : ℝ) ≤ (s : ℝ) - (2 * l_in : ℝ) + 1 := by linarith
    rw [hsub]
    nlinarith
  -- Bound (4): (2 * q^2)^q * (3 * q^2) < 2^s in ℕ!
  have hnat_pow : (2 * q ^ 2) ^ q * (3 * q ^ 2) < 2 ^ s := by
    have hlt := three_mul_sq_lt_two_pow q hq
    have hlt2 : 2 * q ^ 2 < 2 ^ (q / 2 - 2) := by omega
    have hexp_le : (q / 2 - 2) * (q + 1) ≤ s := by
      have h1 : 2 * ((q / 2 - 2) * (q + 1)) ≤ (q - 4) * (q + 1) := by
        have : 2 * (q / 2 - 2) ≤ q - 4 := by omega
        calc 2 * ((q / 2 - 2) * (q + 1)) = (2 * (q / 2 - 2)) * (q + 1) := by ring
          _ ≤ (q - 4) * (q + 1) := Nat.mul_le_mul_right _ this
      have h2 : (q - 4) * (q + 1) ≤ 2 * s := by
        zify [show 1 ≤ q by omega, show 4 ≤ q by omega] at h2l hs_lo ⊢; nlinarith
      omega
    calc (2 * q ^ 2) ^ q * (3 * q ^ 2)
        < (2 ^ (q / 2 - 2)) ^ q * 2 ^ (q / 2 - 2) := by
          have hpow_le : (2 * q ^ 2) ^ q ≤ (2 ^ (q / 2 - 2)) ^ q := Nat.pow_le_pow_left (le_of_lt hlt2) q
          have hpow_pos : 0 < (2 ^ (q / 2 - 2)) ^ q := Nat.pow_pos (Nat.two_pow_pos _)
          calc (2 * q ^ 2) ^ q * (3 * q ^ 2)
              ≤ (2 ^ (q / 2 - 2)) ^ q * (3 * q ^ 2) := Nat.mul_le_mul_right _ hpow_le
            _ < (2 ^ (q / 2 - 2)) ^ q * 2 ^ (q / 2 - 2) := Nat.mul_lt_mul_of_pos_left hlt hpow_pos
      _ = 2 ^ ((q / 2 - 2) * (q + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hexp_le
  -- Combine all bounds!
  have hfac_s := factorial_le_exp_mul s hs_ge1
  have hfac_q := pow_div_exp_le_factorial q
  have hmain : (Real.exp 1 * (t * s : ℕ) / (q : ℝ)) ^ q * (Real.exp 1 * s) <
      (Real.exp 1 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s := by
    have hL : (Real.exp 1 * (t * s : ℕ) / (q : ℝ)) ^ q * (Real.exp 1 * s) ≤
        ((2 * q ^ 2 : ℕ) : ℝ) ^ q * ((3 * q ^ 2 : ℕ) : ℝ) := by
      gcongr
    have hM : ((2 * q ^ 2 : ℕ) : ℝ) ^ q * ((3 * q ^ 2 : ℕ) : ℝ) < (2 : ℝ) ^ s := by
      exact_mod_cast hnat_pow
    have hR' : (2 : ℝ) ^ s ≤ (Real.exp 1 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s :=
      pow_le_pow_left₀ (by norm_num) hterm3 s
    linarith
  -- Multiply hmain by ((q / e)^q * (s / e)^s) > 0!
  have hpos_factor : (0 : ℝ) < ((q : ℝ) / Real.exp 1) ^ q * ((s : ℝ) / Real.exp 1) ^ s := by
    positivity
  have hscaled := mul_lt_mul_of_pos_right hmain hpos_factor
  have hlhs_eq : (Real.exp 1 * (t * s : ℕ) / (q : ℝ)) ^ q * (Real.exp 1 * s) *
      (((q : ℝ) / Real.exp 1) ^ q * ((s : ℝ) / Real.exp 1) ^ s) =
      ((t * s : ℕ) : ℝ) ^ q * (Real.exp 1 * s * ((s : ℝ) / Real.exp 1) ^ s) := by
    rw [mul_div_assoc, mul_pow, div_pow, div_pow, div_pow]
    field_simp
  have hrhs_eq : (Real.exp 1 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s *
      (((q : ℝ) / Real.exp 1) ^ q * ((s : ℝ) / Real.exp 1) ^ s) =
      ((q : ℝ) / Real.exp 1) ^ q * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s := by
    rw [mul_div_assoc, mul_pow, div_pow, div_pow, div_pow]
    field_simp
  rw [hlhs_eq, hrhs_eq] at hscaled
  calc ((t * s : ℕ) : ℝ) ^ q * (s.factorial : ℝ)
      ≤ ((t * s : ℕ) : ℝ) ^ q * (Real.exp 1 * s * ((s : ℝ) / Real.exp 1) ^ s) := by gcongr
    _ < ((q : ℝ) / Real.exp 1) ^ q * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s := hscaled
    _ ≤ (q.factorial : ℝ) * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s := by gcongr

/-- Pure-power certification wrapper (avoids recursive `Nat.factorial` evaluation in kernel `decide`). -/
lemma blowup_ineq_of_pow {q t l_in s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hB : 2 * l_in ≤ s)
    (hpow : (272 * t * s) ^ q * (272 * s) * (100 * s) ^ s <
            (100 * q) ^ q * 100 * (271 * (s - 2 * l_in + 1)) ^ s) :
    (t * s) ^ q * s.factorial < q.factorial * (s - 2 * l_in + 1) ^ s := by
  suffices hR : ((t * s : ℕ) : ℝ) ^ q * (s.factorial : ℝ) <
      (q.factorial : ℝ) * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s by
    exact_mod_cast hR
  have he_lo : (271 : ℝ) / 100 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : (0 : ℝ) < Real.exp 1 := by linarith
  have hq_pos : (0 : ℝ) < q := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  have hpowR : ((272 * t * s : ℕ) : ℝ) ^ q * ((272 * s : ℕ) : ℝ) * ((100 * s : ℕ) : ℝ) ^ s <
      ((100 * q : ℕ) : ℝ) ^ q * (100 : ℝ) * ((271 * (s - 2 * l_in + 1) : ℕ) : ℝ) ^ s := by
    exact_mod_cast hpow
  have hden_pos : (0 : ℝ) < ((100 * q : ℕ) : ℝ) ^ q * (100 : ℝ) * ((100 * s : ℕ) : ℝ) ^ s := by
    positivity
  have hmain : (Real.exp 1 * (t * s : ℕ) / (q : ℝ)) ^ q * (Real.exp 1 * s) <
      (Real.exp 1 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s := by
    have hL : (Real.exp 1 * (t * s : ℕ) / (q : ℝ)) ^ q * (Real.exp 1 * s) ≤
        ((272 : ℝ) / 100 * (t * s : ℕ) / (q : ℝ)) ^ q * ((272 : ℝ) / 100 * s) := by
      gcongr
    have hR' : ((271 : ℝ) / 100 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s ≤
        (Real.exp 1 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s := by
      gcongr
    have hM : ((272 : ℝ) / 100 * (t * s : ℕ) / (q : ℝ)) ^ q * ((272 : ℝ) / 100 * s) <
        ((271 : ℝ) / 100 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s := by
      rw [← mul_lt_mul_iff_left₀ hden_pos]
      have h272 : ((272 : ℝ) / 100) ^ q * (100 : ℝ) ^ q = (272 : ℝ) ^ q := by
        rw [← mul_pow]; norm_num
      have h271 : ((271 : ℝ) / 100) ^ s * (100 : ℝ) ^ s = (271 : ℝ) ^ s := by
        rw [← mul_pow]; norm_num
      have hLHS_eq : ((272 : ℝ) / 100 * (t * s : ℕ) / (q : ℝ)) ^ q * ((272 : ℝ) / 100 * s) *
          (((100 * q : ℕ) : ℝ) ^ q * (100 : ℝ) * ((100 * s : ℕ) : ℝ) ^ s) =
          ((272 * t * s : ℕ) : ℝ) ^ q * ((272 * s : ℕ) : ℝ) * ((100 * s : ℕ) : ℝ) ^ s := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        have h1 : (272 / 100 : ℝ) ^ q * ((t : ℝ) ^ q * (s : ℝ) ^ q) / (q : ℝ) ^ q * (272 / 100 * (s : ℝ)) *
            ((100 : ℝ) ^ q * (q : ℝ) ^ q * 100 * ((100 : ℝ) ^ s * (s : ℝ) ^ s)) =
            ((272 / 100 : ℝ) ^ q * (100 : ℝ) ^ q) * ((t : ℝ) ^ q * (s : ℝ) ^ q) * (272 * (s : ℝ)) *
            ((100 : ℝ) ^ s * (s : ℝ) ^ s) := by field_simp
        rw [h1, h272]; ring
      have hRHS_eq : ((271 : ℝ) / 100 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s *
          (((100 * q : ℕ) : ℝ) ^ q * (100 : ℝ) * ((100 * s : ℕ) : ℝ) ^ s) =
          ((100 * q : ℕ) : ℝ) ^ q * (100 : ℝ) * ((271 * (s - 2 * l_in + 1) : ℕ) : ℝ) ^ s := by
        set d : ℝ := ((s - 2 * l_in + 1 : ℕ) : ℝ)
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        have h1 : (271 / 100 : ℝ) ^ s * d ^ s / (s : ℝ) ^ s *
            ((100 : ℝ) ^ q * (q : ℝ) ^ q * 100 * ((100 : ℝ) ^ s * (s : ℝ) ^ s)) =
            ((100 : ℝ) ^ q * (q : ℝ) ^ q * 100) *
            (((271 / 100 : ℝ) ^ s * (100 : ℝ) ^ s) * d ^ s) := by field_simp
        rw [h1, h271]
      rw [hLHS_eq, hRHS_eq]
      exact hpowR
    linarith
  have hfac_s := factorial_le_exp_mul s hs
  have hfac_q := pow_div_exp_le_factorial q
  have hpos_factor : (0 : ℝ) < ((q : ℝ) / Real.exp 1) ^ q * ((s : ℝ) / Real.exp 1) ^ s := by
    positivity
  have hscaled := mul_lt_mul_of_pos_right hmain hpos_factor
  have hlhs_eq : (Real.exp 1 * (t * s : ℕ) / (q : ℝ)) ^ q * (Real.exp 1 * s) *
      (((q : ℝ) / Real.exp 1) ^ q * ((s : ℝ) / Real.exp 1) ^ s) =
      ((t * s : ℕ) : ℝ) ^ q * (Real.exp 1 * s * ((s : ℝ) / Real.exp 1) ^ s) := by
    rw [mul_div_assoc, mul_pow, div_pow, div_pow, div_pow]; field_simp
  have hrhs_eq : (Real.exp 1 * ((s - 2 * l_in + 1 : ℕ) : ℝ) / (s : ℝ)) ^ s *
      (((q : ℝ) / Real.exp 1) ^ q * ((s : ℝ) / Real.exp 1) ^ s) =
      ((q : ℝ) / Real.exp 1) ^ q * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s := by
    rw [mul_div_assoc, mul_pow, div_pow, div_pow, div_pow]; field_simp
  rw [hlhs_eq, hrhs_eq] at hscaled
  calc ((t * s : ℕ) : ℝ) ^ q * (s.factorial : ℝ)
      ≤ ((t * s : ℕ) : ℝ) ^ q * (Real.exp 1 * s * ((s : ℝ) / Real.exp 1) ^ s) := by gcongr
    _ < ((q : ℝ) / Real.exp 1) ^ q * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s := hscaled
    _ ≤ (q.factorial : ℝ) * ((s - 2 * l_in + 1 : ℕ) : ℝ) ^ s := by gcongr

lemma blowup_ineq_16 : (17 * 113) ^ 16 * (113 : ℕ).factorial < (16 : ℕ).factorial * (113 - 2 * 7 + 1) ^ 113 :=
  blowup_ineq_of_pow (by omega) (by omega) (by omega) (by decide)
lemma blowup_ineq_17 : (15 * 127) ^ 17 * (127 : ℕ).factorial < (17 : ℕ).factorial * (127 - 2 * 9 + 1) ^ 127 :=
  blowup_ineq_of_pow (by omega) (by omega) (by omega) (by decide)
lemma blowup_ineq_20 : (21 * 181) ^ 20 * (181 : ℕ).factorial < (20 : ℕ).factorial * (181 - 2 * 9 + 1) ^ 181 :=
  blowup_ineq_of_pow (by omega) (by omega) (by omega) (by decide)
lemma blowup_ineq_21 : (19 * 199) ^ 21 * (199 : ℕ).factorial < (21 : ℕ).factorial * (199 - 2 * 11 + 1) ^ 199 :=
  blowup_ineq_of_pow (by omega) (by omega) (by omega) (by decide)
lemma blowup_ineq_24 : (25 * 265) ^ 24 * (265 : ℕ).factorial < (24 : ℕ).factorial * (265 - 2 * 11 + 1) ^ 265 :=
  blowup_ineq_of_pow (by omega) (by omega) (by omega) (by decide)
lemma blowup_ineq_25 : (23 * 287) ^ 25 * (287 : ℕ).factorial < (25 : ℕ).factorial * (287 - 2 * 13 + 1) ^ 287 :=
  blowup_ineq_of_pow (by omega) (by omega) (by omega) (by decide)

/-- Uniform wrapper applying `exists_noRainbow_blowupPerm` once `(t, r, l_in, s)` are fixed. -/
theorem not_hasRainbowProperty_blowup_params {q t r l_in s : ℕ}
    (hq : 16 ≤ q) (hr1 : 1 ≤ r) (hlin1 : 1 ≤ l_in)
    (ht_eq : t = 2 * r + 1) (hs_eq : s = 2 * r * l_in + 1)
    (hl_sum : l_in + s = q.choose 2) (hB_le : 2 * l_in ≤ s)
    (hineq : (t * s) ^ q * s.factorial < q.factorial * (s - 2 * l_in + 1) ^ s) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  have hts_eq : t * s = 2 * r * q.choose 2 + 1 := by
    calc t * s = (2 * r + 1) * s := by rw [ht_eq]
      _ = 2 * r * s + (2 * r * l_in + 1) := by rw [add_mul, one_mul, hs_eq]
      _ = 2 * r * (l_in + s) + 1 := by ring
      _ = 2 * r * q.choose 2 + 1 := by rw [hl_sum]
  have hs_pos : 0 < s := by omega
  have : NeZero s := ⟨by omega⟩
  obtain ⟨π, hno⟩ := exists_noRainbow_blowupPerm (by omega : 2 ≤ q) hr1 hlin1 hs_eq hl_sum hB_le hineq
  let C0 := blowupPermColoring hr1 hlin1 hs_eq π
  let C : SymColoring (Fin t × ZMod s) (q.choose 2) :=
    { col := fun u v => (C0.col u v).cast hl_sum
      symm := fun u v h => by simp [C0.symm u v h] }
  have hl_pos : 0 < q.choose 2 := Nat.choose_pos (by omega)
  apply no_rainbow_property_of_base (V := Fin t × ZMod s) (C := C) (by omega)
  · rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, hts_eq]
    have : 1 ≤ 2 * r * q.choose 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, hts_eq]
    exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr ⟨2 * r, mul_comm _ _⟩)
  · have hdiv : (Fintype.card (Fin t × ZMod s) - 1) / q.choose 2 = 2 * r := by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, hts_eq]
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_div_cancel _ hl_pos
    rw [hdiv]
    intro i v
    have hreg0 := blowupPermColoring_isRegular hr1 hlin1 hs_eq ht_eq π (i.cast hl_sum.symm) v
    have hfilt : (Finset.univ.filter fun u => u ≠ v ∧ C.col v u = i) =
        (Finset.univ.filter fun u => u ≠ v ∧ C0.col v u = i.cast hl_sum.symm) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, C]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by ext; simpa using congrArg Fin.val h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by ext; simpa using congrArg Fin.val h2⟩
    rw [hfilt]; exact hreg0
  · intro S hS
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hcol⟩ := hno S hS
    exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, by ext; simpa [C] using congrArg Fin.val hcol⟩

end RandomPermBlowup

/-- **Case 2:** Every `q ≥ 16` with `Even (q.choose 2)` fails `HasRainbowProperty`. -/
theorem not_hasRainbowProperty_even_ge_16 (q : ℕ) (hq : 16 ≤ q) (heven : Even (q.choose 2)) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  have h2l : 2 * q.choose 2 = q * (q - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self q))
  have hq4 : q % 4 = 0 ∨ q % 4 = 1 := by
    rcases heven with ⟨k, hk⟩
    have h4 : 4 ∣ q * (q - 1) := ⟨k, by omega⟩
    rcases h4 with ⟨m, hm⟩
    have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · left; exact h
    · right; exact h
    · exfalso
      set m4 := q / 4
      have h1 : q = 4 * m4 + 2 := by omega
      have h2 : q - 1 = 4 * m4 + 1 := by omega
      have hprod : q * (q - 1) = 4 * (m4 * (4 * m4 + 3)) + 2 := by
        rw [h2, h1]; ring
      omega
    · exfalso
      set m4 := q / 4
      have h1 : q = 4 * m4 + 3 := by omega
      have h2 : q - 1 = 4 * m4 + 2 := by omega
      have hprod : q * (q - 1) = 4 * (m4 * (4 * m4 + 5) + 1) + 2 := by
        rw [h2, h1]; ring
      omega
  rcases hq4 with h0 | h1
  · -- Branch q % 4 = 0: t = q + 1, r = q / 2, l_in = (q - 2) / 2, s = q.choose 2 - l_in
    have hq_eq : 2 * (q / 2) = q := by omega
    have hlin_eq : 2 * ((q - 2) / 2) = q - 2 := by omega
    have hlin_le : (q - 2) / 2 ≤ q.choose 2 := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega] at h2l hlin_eq ⊢; nlinarith
    have hl_sum : (q - 2) / 2 + (q.choose 2 - (q - 2) / 2) = q.choose 2 := by omega
    have hs_eq : q.choose 2 - (q - 2) / 2 = 2 * (q / 2) * ((q - 2) / 2) + 1 := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega, hlin_le] at h2l hq_eq hlin_eq ⊢
      nlinarith
    have hB_le : 2 * ((q - 2) / 2) ≤ q.choose 2 - (q - 2) / 2 := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega, hlin_le] at h2l hlin_eq ⊢; nlinarith
    refine not_hasRainbowProperty_blowup_params (t := q + 1) hq (by omega) (by omega) (by omega) hs_eq hl_sum hB_le ?_
    by_cases h28 : 28 ≤ q
    · exact blowup_ineq_ge_28 h28 (by omega) hl_sum (by omega)
    · interval_cases q
      · rw [show (16 + 1 : ℕ) = 17 from rfl, show (16 - 2) / 2 = 7 from rfl,
            show Nat.choose 16 2 - 7 = 113 by decide]
        exact blowup_ineq_16
      · omega
      · omega
      · omega
      · rw [show (20 + 1 : ℕ) = 21 from rfl, show (20 - 2) / 2 = 9 from rfl,
            show Nat.choose 20 2 - 9 = 181 by decide]
        exact blowup_ineq_20
      · omega
      · omega
      · omega
      · rw [show (24 + 1 : ℕ) = 25 from rfl, show (24 - 2) / 2 = 11 from rfl,
            show Nat.choose 24 2 - 11 = 265 by decide]
        exact blowup_ineq_24
      · omega
      · omega
      · omega
  · -- Branch q % 4 = 1: t = q - 2, r = (q - 3) / 2, l_in = (q + 1) / 2, s = q.choose 2 - l_in
    have hr_eq : 2 * ((q - 3) / 2) = q - 3 := by omega
    have hlin_eq : 2 * ((q + 1) / 2) = q + 1 := by omega
    have hlin_le : (q + 1) / 2 ≤ q.choose 2 := by
      zify [show 1 ≤ q by omega] at h2l hlin_eq ⊢; nlinarith
    have hl_sum : (q + 1) / 2 + (q.choose 2 - (q + 1) / 2) = q.choose 2 := by omega
    have hs_eq : q.choose 2 - (q + 1) / 2 = 2 * ((q - 3) / 2) * ((q + 1) / 2) + 1 := by
      zify [show 1 ≤ q by omega, show 3 ≤ q by omega, hlin_le] at h2l hr_eq hlin_eq ⊢
      nlinarith
    have hB_le : 2 * ((q + 1) / 2) ≤ q.choose 2 - (q + 1) / 2 := by
      zify [show 1 ≤ q by omega, hlin_le] at h2l hlin_eq ⊢; nlinarith
    refine not_hasRainbowProperty_blowup_params (t := q - 2) hq (by omega) (by omega) (by omega) hs_eq hl_sum hB_le ?_
    by_cases h28 : 28 ≤ q
    · exact blowup_ineq_ge_28 h28 (by omega) hl_sum (by omega)
    · interval_cases q
      · omega
      · rw [show (17 - 2 : ℕ) = 15 from rfl, show (17 + 1) / 2 = 9 from rfl,
            show Nat.choose 17 2 - 9 = 127 by decide]
        exact blowup_ineq_17
      · omega
      · omega
      · omega
      · rw [show (21 - 2 : ℕ) = 19 from rfl, show (21 + 1) / 2 = 11 from rfl,
            show Nat.choose 21 2 - 11 = 199 by decide]
        exact blowup_ineq_21
      · omega
      · omega
      · omega
      · rw [show (25 - 2 : ℕ) = 23 from rfl, show (25 + 1) / 2 = 13 from rfl,
            show Nat.choose 25 2 - 13 = 287 by decide]
        exact blowup_ineq_25
      · omega
      · omega

/-! ## Case 3: Diametral-Swap 2-factorization (`l % 4 = 2`, covers `q = 12, 13`) -/

/-- Diametral-swap balanced `l`-coloring of `K_{2l+1}` for even `l ≥ 2`:
all edges have sum color `a + b` except the `l/2` diametral edges in layer `false`
(`b - a = l/2`) and the `none`-edges to layer `false` (`2a + l/2`, all odd when `l % 4 = 2`). -/
def diametralEvenColoring (l : ℕ) [NeZero l] (heven : Even l) :
    SymColoring (Option (ZMod l × Bool)) l where
  col u v := match u, v with
    | some (a, false), some (b, false) =>
      if b - a = ((l / 2 : ℕ) : ZMod l) then zmodToFin (a + a) else zmodToFin (a + b)
    | some (a, true), some (b, true) => zmodToFin (a + b)
    | some (a, false), some (b, true) => zmodToFin (a + b)
    | some (a, true), some (b, false) => zmodToFin (a + b)
    | none, some (a, false) => zmodToFin (a + a + ((l / 2 : ℕ) : ZMod l))
    | some (a, false), none => zmodToFin (a + a + ((l / 2 : ℕ) : ZMod l))
    | none, some (a, true) => zmodToFin (a + a)
    | some (a, true), none => zmodToFin (a + a)
    | none, none => ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩
  symm u v _ := by
    have hh2 : ((l / 2 : ℕ) : ZMod l) + ((l / 2 : ℕ) : ZMod l) = 0 := by
      have h2h : l / 2 + l / 2 = l := by rcases heven with ⟨k, rfl⟩; omega
      rw [← Nat.cast_add, h2h, ZMod.natCast_self]
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some q => rcases q with ⟨b, s⟩; cases s <;> rfl
    | some p =>
      rcases p with ⟨a, s1⟩
      cases v with
      | none => cases s1 <;> rfl
      | some q =>
        rcases q with ⟨b, s2⟩
        cases s1 <;> cases s2
        · by_cases hba : b - a = ((l / 2 : ℕ) : ZMod l)
          · have hab : a - b = ((l / 2 : ℕ) : ZMod l) := by linear_combination -hba - hh2
            have haa : a + a = b + b := by linear_combination -2 * hba - hh2
            simp [hba, hab, haa]
          · have hab : a - b ≠ ((l / 2 : ℕ) : ZMod l) := fun h => hba (by linear_combination -h - hh2)
            simp [hba, hab, add_comm]
        · simp [add_comm]
        · simp [add_comm]
        · simp [add_comm]

lemma diametralEvenColoring_isRegular (l : ℕ) (hl : 2 ≤ l) (hmod4 : l % 4 = 2) (heven : Even l) :
    letI : NeZero l := ⟨by omega⟩
    (diametralEvenColoring l heven).IsRegular 2 := by
  have : NeZero l := ⟨by omega⟩
  let hz : ZMod l := ((l / 2 : ℕ) : ZMod l)
  have hz_val : hz.val = l / 2 := by
    simp only [hz, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hz2 : hz + hz = 0 := by
    rw [show hz + hz = ((l / 2 + l / 2 : ℕ) : ZMod l) by push_cast; rfl,
      show l / 2 + l / 2 = l by omega, ZMod.natCast_self]
  have hz_ne : hz ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0; rw [hz_val, ZMod.val_zero] at this; omega
  intro i v
  have hilt : i.val < l := i.isLt
  let xi : ZMod l := (i.val : ZMod l)
  have hxi : zmodToFin xi = i := by
    ext; simp [zmodToFin, xi, ZMod.val_natCast, Nat.mod_eq_of_lt hilt]
  have hxi_val : xi.val = i.val := by
    simp [xi, ZMod.val_natCast, Nat.mod_eq_of_lt hilt]
  have h2_sols : ∀ (y : ZMod l) (hy : y.val % 2 = 0),
      let a₀ : ZMod l := ((y.val / 2 : ℕ) : ZMod l)
      (∀ b : ZMod l, b + b = y ↔ b = a₀ ∨ b = a₀ + hz) ∧ a₀ ≠ a₀ + hz := by
    intro y hy
    let a₀ : ZMod l := ((y.val / 2 : ℕ) : ZMod l)
    have ha₀_val : a₀.val = y.val / 2 := by
      simp only [a₀, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (by have := ZMod.val_lt y; omega)
    have ha₀_eq : a₀ + a₀ = y := by
      apply ZMod.val_injective l
      rw [ZMod.val_add, ha₀_val]
      have hylt := ZMod.val_lt y
      rw [show y.val / 2 + y.val / 2 = y.val by omega, Nat.mod_eq_of_lt hylt]
    refine ⟨fun b => ?_, fun h => hz_ne (by linear_combination -h)⟩
    constructor
    · intro hb
      have hdiff : (b - a₀) + (b - a₀) = 0 := by linear_combination hb - ha₀_eq
      by_cases h0 : b - a₀ = 0
      · left; linear_combination h0
      · right
        have hdh := zmod_double_eq_zero_unique h0 hz_ne hdiff hz2
        linear_combination hdh
    · rintro (rfl | rfl)
      · exact ha₀_eq
      · linear_combination ha₀_eq + hz2
  have h2_even : ∀ b : ZMod l, (b + b).val % 2 = 0 := by
    intro b
    rw [ZMod.val_add]
    have hblt := ZMod.val_lt b
    by_cases hlt : b.val + b.val < l
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : b.val + b.val = (2 * b.val - l) + l := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 * b.val - l < l by omega)]; omega
  cases v with
  | none =>
    by_cases hpar : i.val % 2 = 0
    · obtain ⟨hsol, hne⟩ := h2_sols xi (by rw [hxi_val]; exact hpar)
      set a₀ : ZMod l := ((xi.val / 2 : ℕ) : ZMod l)
      have hset : (Finset.univ.filter fun u : Option (ZMod l × Bool) =>
          u ≠ none ∧ (diametralEvenColoring l heven).col none u = i) =
          {some (a₀, true), some (a₀ + hz, true)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        cases u with
        | none => simp
        | some p =>
          rcases p with ⟨b, s⟩
          cases s
          · simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false, or_self, iff_false]
            rw [← hxi, zmodToFin_eq_iff]
            intro hcol
            have hv := congrArg ZMod.val hcol
            rw [ZMod.val_add, show ((l / 2 : ℕ) : ZMod l).val = l / 2 from hz_val, hxi_val] at hv
            have hev := h2_even b
            have hblt := ZMod.val_lt (b + b)
            by_cases hlt : (b + b).val + l / 2 < l
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have : (b + b).val + l / 2 = ((b + b).val + l / 2 - l) + l := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              Option.some.injEq, Prod.mk.injEq, and_true]
            rw [← hxi, zmodToFin_eq_iff]
            exact hsol b
      rw [hset, Finset.card_pair (by intro h'; exact hne (Prod.mk.inj (Option.some.inj h')).1)]
    · have hy_even : (xi - hz).val % 2 = 0 := by
        have hadd : xi - hz = xi + hz := by linear_combination -hz2
        rw [hadd, ZMod.val_add, hxi_val, hz_val]
        by_cases hlt : i.val + l / 2 < l
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : i.val + l / 2 = (i.val + l / 2 - l) + l := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val + l / 2 - l < l by omega)]; omega
      obtain ⟨hsol, hne⟩ := h2_sols (xi - hz) hy_even
      set a₀ : ZMod l := (((xi - hz).val / 2 : ℕ) : ZMod l)
      have hset : (Finset.univ.filter fun u : Option (ZMod l × Bool) =>
          u ≠ none ∧ (diametralEvenColoring l heven).col none u = i) =
          {some (a₀, false), some (a₀ + hz, false)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        cases u with
        | none => simp
        | some p =>
          rcases p with ⟨b, s⟩
          cases s
          · simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              Option.some.injEq, Prod.mk.injEq, and_true]
            rw [← hxi, zmodToFin_eq_iff]
            have hiff : b + b + hz = xi ↔ b + b = xi - hz :=
              ⟨fun h' => by linear_combination h', fun h' => by linear_combination h'⟩
            change b + b + hz = xi ↔ b = a₀ ∨ b = a₀ + hz
            rw [hiff]
            exact hsol b
          · simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false, or_self, iff_false]
            rw [← hxi, zmodToFin_eq_iff]
            intro hcol
            have hv := congrArg ZMod.val hcol
            rw [hxi_val] at hv
            have hev := h2_even b
            omega
      rw [hset, Finset.card_pair (by intro h'; exact hne (Prod.mk.inj (Option.some.inj h')).1)]
  | some p =>
    rcases p with ⟨a, s⟩
    cases s
    · by_cases hi1 : xi = a + a + hz
      · have hset : (Finset.univ.filter fun u : Option (ZMod l × Bool) =>
            u ≠ some (a, false) ∧ (diametralEvenColoring l heven).col (some (a, false)) u = i) =
            {none, some (xi - a, true)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          cases u with
          | none =>
            simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              true_or, iff_true]
            rw [← hxi, zmodToFin_eq_iff, hi1]
          | some q =>
            rcases q with ⟨b, t⟩
            cases t
            · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                reduceCtorEq, Bool.false_eq_true, and_false, or_self, iff_false, not_and]
              intro _ hcol
              by_cases hba : b - a = hz
              · rw [if_pos hba, ← hxi, zmodToFin_eq_iff, hi1] at hcol
                exact hz_ne (by linear_combination -hcol)
              · rw [if_neg hba, ← hxi, zmodToFin_eq_iff, hi1] at hcol
                exact hba (by linear_combination hcol)
            · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                reduceCtorEq, false_or, and_true, ← hxi, zmodToFin_eq_iff]
              constructor
              · rintro ⟨_, hcol⟩; linear_combination hcol
              · rintro rfl; exact ⟨by simp, by ring⟩
        rw [hset, Finset.card_pair (by simp)]
      · by_cases hi0 : xi = a + a
        · have hset : (Finset.univ.filter fun u : Option (ZMod l × Bool) =>
              u ≠ some (a, false) ∧ (diametralEvenColoring l heven).col (some (a, false)) u = i) =
              {some (a + hz, false), some (a, true)} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            cases u with
            | none =>
              simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
                or_self, iff_false]
              rw [← hxi, zmodToFin_eq_iff]; exact Ne.symm hi1
            | some q =>
              rcases q with ⟨b, t⟩
              cases t
              · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                  and_true, Bool.false_eq_true, and_false, or_false]
                by_cases hba : b - a = hz
                · rw [if_pos hba, ← hxi, zmodToFin_eq_iff, hi0]
                  constructor
                  · intro _; linear_combination hba
                  · intro _; exact ⟨fun h' => hz_ne (by linear_combination -hba + h'), rfl⟩
                · rw [if_neg hba, ← hxi, zmodToFin_eq_iff, hi0]
                  constructor
                  · rintro ⟨hne, hcol⟩; exact absurd (by linear_combination hcol) hne
                  · intro h'; exact absurd (by linear_combination h') hba
              · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                  Bool.true_eq_false, and_false, false_or, and_true, ← hxi, zmodToFin_eq_iff, hi0]
                constructor
                · rintro ⟨_, hcol⟩; linear_combination hcol
                · rintro rfl; exact ⟨by simp, rfl⟩
          rw [hset, Finset.card_pair (by simp)]
        · have hset : (Finset.univ.filter fun u : Option (ZMod l × Bool) =>
              u ≠ some (a, false) ∧ (diametralEvenColoring l heven).col (some (a, false)) u = i) =
              {some (xi - a, false), some (xi - a, true)} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            cases u with
            | none =>
              simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
                or_self, iff_false]
              rw [← hxi, zmodToFin_eq_iff]; exact Ne.symm hi1
            | some q =>
              rcases q with ⟨b, t⟩
              cases t
              · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                  and_true, Bool.false_eq_true, and_false, or_false]
                by_cases hba : b - a = hz
                · rw [if_pos hba, ← hxi, zmodToFin_eq_iff]
                  constructor
                  · rintro ⟨_, hcol⟩; exact absurd hcol.symm hi0
                  · intro h'; exact absurd (by linear_combination -h' + hba) hi1
                · rw [if_neg hba, ← hxi, zmodToFin_eq_iff]
                  constructor
                  · rintro ⟨_, hcol⟩; linear_combination hcol
                  · rintro rfl; exact ⟨fun h' => hi0 (by linear_combination h'), by ring⟩
              · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                  Bool.true_eq_false, and_false, false_or, and_true, ← hxi, zmodToFin_eq_iff]
                constructor
                · rintro ⟨_, hcol⟩; linear_combination hcol
                · rintro rfl; exact ⟨by simp, by ring⟩
          rw [hset, Finset.card_pair (by simp)]
    · by_cases hi0 : xi = a + a
      · have hset : (Finset.univ.filter fun u : Option (ZMod l × Bool) =>
            u ≠ some (a, true) ∧ (diametralEvenColoring l heven).col (some (a, true)) u = i) =
            {none, some (a, false)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          cases u with
          | none =>
            simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              true_or, iff_true]
            rw [← hxi, zmodToFin_eq_iff, hi0]
          | some q =>
            rcases q with ⟨b, t⟩
            cases t
            · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                reduceCtorEq, false_or, and_true, ← hxi, zmodToFin_eq_iff, hi0]
              constructor
              · rintro ⟨_, hcol⟩; linear_combination hcol
              · rintro rfl; exact ⟨by simp, rfl⟩
            · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                reduceCtorEq, Bool.true_eq_false, and_false, and_true, or_self, iff_false, not_and]
              intro hne hcol
              rw [← hxi, zmodToFin_eq_iff, hi0] at hcol
              exact hne (by linear_combination hcol)
        rw [hset, Finset.card_pair (by simp)]
      · have hset : (Finset.univ.filter fun u : Option (ZMod l × Bool) =>
            u ≠ some (a, true) ∧ (diametralEvenColoring l heven).col (some (a, true)) u = i) =
            {some (xi - a, false), some (xi - a, true)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          cases u with
          | none =>
            simp only [diametralEvenColoring, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              or_self, iff_false]
            rw [← hxi, zmodToFin_eq_iff]; exact Ne.symm hi0
          | some q =>
            rcases q with ⟨b, t⟩
            cases t
            · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                and_true, Bool.false_eq_true, and_false, or_false, ← hxi, zmodToFin_eq_iff]
              constructor
              · rintro ⟨_, hcol⟩; linear_combination hcol
              · rintro rfl; exact ⟨by simp, by ring⟩
            · simp only [diametralEvenColoring, ne_eq, Option.some.injEq, Prod.mk.injEq,
                Bool.true_eq_false, and_false, false_or, and_true, ← hxi, zmodToFin_eq_iff]
              constructor
              · rintro ⟨_, hcol⟩; linear_combination hcol
              · rintro rfl; exact ⟨fun h' => hi0 (by linear_combination h'), by ring⟩
        rw [hset, Finset.card_pair (by simp)]

/-- **Case 3:** Every `q ≥ 12` with `q.choose 2 % 4 = 2` (in particular `q = 12, 13`) fails
`HasRainbowProperty`. -/
theorem not_hasRainbowProperty_diametral_ge_12 (q : ℕ) (hq : 12 ≤ q) (hmod4 : q.choose 2 % 4 = 2) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  let l := q.choose 2
  have h2l : 2 * l = q * (q - 1) := by
    show 2 * q.choose 2 = q * (q - 1)
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self q))
  have hl2 : 2 ≤ l := by
    zify [show 1 ≤ q by omega] at h2l ⊢; nlinarith
  have heven : Even l := ⟨l / 2, by omega⟩
  have : NeZero l := ⟨by omega⟩
  let hz : ZMod l := ((l / 2 : ℕ) : ZMod l)
  have hz_val : hz.val = l / 2 := by
    simp only [hz, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have hz2 : hz + hz = 0 := by
    rw [show hz + hz = ((l / 2 + l / 2 : ℕ) : ZMod l) by push_cast; rfl,
      show l / 2 + l / 2 = l by omega, ZMod.natCast_self]
  have hz_ne : hz ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0; rw [hz_val, ZMod.val_zero] at this; omega
  apply no_rainbow_property_of_base (V := Option (ZMod l × Bool)) (C := diametralEvenColoring l heven) (by omega)
  · simp [Fintype.card_option, Fintype.card_prod, ZMod.card]; omega
  · have hcard : Fintype.card (Option (ZMod l × Bool)) = l * 2 + 1 := by
      simp [Fintype.card_option, Fintype.card_prod, ZMod.card]
    rw [hcard]
    exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr ⟨2, rfl⟩)
  · have hdiv : (Fintype.card (Option (ZMod l × Bool)) - 1) / l = 2 := by
      simp [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_div_cancel_left _ (by omega : 0 < l)]
    rw [hdiv]
    exact diametralEvenColoring_isRegular l hl2 hmod4 heven
  · intro S hS
    by_contra hrb
    push Not at hrb
    let A0 : Finset (ZMod l) := Finset.univ.filter (fun a => some (a, false) ∈ S)
    let A1 : Finset (ZMod l) := Finset.univ.filter (fun b => some (b, true) ∈ S)
    have hmem0 : ∀ a ∈ A0, some (a, false) ∈ S := by
      intro a ha; simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha
    have hmem1 : ∀ b ∈ A1, some (b, true) ∈ S := by
      intro b hb; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hb; exact hb
    have hS_le : S.card ≤ A0.card + A1.card + 1 := by
      have hcov : S ⊆ (A0.image fun a => some (a, false)) ∪ (A1.image fun b => some (b, true)) ∪ {none} := by
        intro x hx
        cases x with
        | none => simp
        | some p => rcases p with ⟨a, s⟩; cases s <;> simp [A0, A1, hx]
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le ((A0.image fun a => some (a, false)) ∪ (A1.image fun b => some (b, true))) {none}
      have h3 := Finset.card_union_le (A0.image fun a => some (a, false)) (A1.image fun b => some (b, true))
      have hi0 : (A0.image fun a => some (a, false)).card = A0.card :=
        Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).1)
      have hi1 : (A1.image fun b => some (b, true)).card = A1.card :=
        Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).1)
      simp only [Finset.card_singleton] at h2
      omega
    have hDisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro a ha0 ha1
      have hA1_sub : A1 ⊆ {a} := by
        intro b hb
        rw [Finset.mem_singleton]
        by_contra hba
        exact hrb (some (a, true)) (hmem1 a ha1) (some (b, true)) (hmem1 b hb)
          (some (a, false)) (hmem0 a ha0) (some (b, true)) (hmem1 b hb)
          (by simp [Ne.symm hba]) (by simp) (by simp)
          (by simp [diametralEvenColoring])
      have hA0_sub : A0 ⊆ {a, a + hz} := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        have hba : b - a ≠ hz := fun h' => hnot.2 (by linear_combination h')
        exact hrb (some (a, false)) (hmem0 a ha0) (some (b, false)) (hmem0 b hb)
          (some (b, false)) (hmem0 b hb) (some (a, true)) (hmem1 a ha1)
          (by simp [Ne.symm hnot.1]) (by simp) (by simp)
          (by simp only [diametralEvenColoring]; rw [if_neg hba]; simp [add_comm])
      have hc1 : A1.card ≤ 1 := le_trans (Finset.card_le_card hA1_sub) (by simp)
      have hc0 : A0.card ≤ 2 := le_trans (Finset.card_le_card hA0_sub) Finset.card_le_two
      omega
    let D := A0.filter (fun a => a + hz ∈ A0 ∧ a.val < l / 2)
    have hD_le1 : D.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a1 ha1 a2 ha2
      by_contra h12
      simp only [D, Finset.mem_filter] at ha1 ha2
      have hsub_ne : a2 - a1 ≠ hz := by
        intro heq
        have hv : a2 = a1 + hz := by linear_combination heq
        have hval := congrArg ZMod.val hv
        rw [ZMod.val_add, hz_val, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hsub_ne2 : (a2 + hz) - (a1 + hz) ≠ hz := by simpa using hsub_ne
      have h1_ne_2h : a1 ≠ a2 + hz := by
        intro heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_add, hz_val, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hcol_eq : (diametralEvenColoring l heven).col (some (a1, false)) (some (a2, false)) =
          (diametralEvenColoring l heven).col (some (a1 + hz, false)) (some (a2 + hz, false)) := by
        simp only [diametralEvenColoring]
        rw [if_neg hsub_ne, if_neg hsub_ne2, zmodToFin_eq_iff]
        linear_combination -hz2
      exact hrb (some (a1, false)) (hmem0 a1 ha1.1) (some (a2, false)) (hmem0 a2 ha2.1)
        (some (a1 + hz, false)) (hmem0 _ ha1.2.1) (some (a2 + hz, false)) (hmem0 _ ha2.2.1)
        (by simp [h12]) (by simp [h12])
        (by
          intro hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h', _⟩ | ⟨h', _⟩
          · exact hz_ne (by linear_combination -(Prod.mk.inj (Option.some.inj h')).1)
          · exact h1_ne_2h (Prod.mk.inj (Option.some.inj h')).1)
        hcol_eq
    let A0' := A0 \ D
    let B := A0' ∪ A1
    have hB_card : q - 2 ≤ B.card := by
      have hDisj' : Disjoint A0' A1 := Disjoint.mono_left Finset.sdiff_subset hDisj
      rw [Finset.card_union_of_disjoint hDisj']
      have hDsub : D ⊆ A0 := Finset.filter_subset _ _
      have hsdiff : A0'.card + D.card = A0.card := Finset.card_sdiff_add_card_eq_card hDsub
      omega
    let toV : ZMod l → Option (ZMod l × Bool) :=
      fun x => if x ∈ A0' then some (x, false) else some (x, true)
    have htoV_mem : ∀ x ∈ B, toV x ∈ S := by
      intro x hx
      by_cases hx0 : x ∈ A0'
      · simp only [toV, if_pos hx0]; exact hmem0 x (Finset.mem_sdiff.mp hx0).1
      · simp only [toV, if_neg hx0]
        have hx1 : x ∈ A1 := (Finset.mem_union.mp hx).resolve_left hx0
        exact hmem1 x hx1
    have htoV_inj : ∀ x ∈ B, ∀ y ∈ B, toV x = toV y → x = y := by
      intro x _ y _ hxy
      simp only [toV] at hxy
      split_ifs at hxy <;> exact (Prod.mk.inj (Option.some.inj hxy)).1
    have htoV_col : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        (diametralEvenColoring l heven).col (toV x) (toV y) = zmodToFin (x + y) := by
      intro x hx y hy hxy
      simp only [toV]
      by_cases hx0 : x ∈ A0' <;> by_cases hy0 : y ∈ A0'
      · simp only [if_pos hx0, if_pos hy0, diametralEvenColoring]
        have hnot_diam : y - x ≠ hz := by
          intro hd
          have hy_eq : y = x + hz := by linear_combination hd
          have hx_eq : x = y + hz := by linear_combination -hd - hz2
          rcases lt_or_ge x.val (l / 2) with hlt | hge
          · exact (Finset.mem_sdiff.mp hx0).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hx0).1, hy_eq ▸ (Finset.mem_sdiff.mp hy0).1, hlt⟩)
          · have hylt : y.val < l / 2 := by
              have hval := congrArg ZMod.val hy_eq
              rw [ZMod.val_add, hz_val] at hval
              have hxlt := ZMod.val_lt x
              have : x.val + l / 2 = (x.val - l / 2) + l := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
              omega
            exact (Finset.mem_sdiff.mp hy0).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hy0).1, hx_eq ▸ (Finset.mem_sdiff.mp hx0).1, hylt⟩)
        rw [if_neg hnot_diam]
      · simp [if_pos hx0, if_neg hy0, diametralEvenColoring]
      · simp [if_neg hx0, if_pos hy0, diametralEvenColoring]
      · simp [if_neg hx0, if_neg hy0, diametralEvenColoring]
    have hsid : ∀ a1 ∈ B, ∀ a2 ∈ B, ∀ a3 ∈ B, ∀ a4 ∈ B,
        a1 ≠ a2 → a3 ≠ a4 → a1 + a2 = a3 + a4 → (a1 = a3 ∧ a2 = a4) ∨ (a1 = a4 ∧ a2 = a3) := by
      intro a1 ha1 a2 ha2 a3 ha3 a4 ha4 h12 h34 hsum
      by_contra hne_p
      have hne_s : s(toV a1, toV a2) ≠ s(toV a3, toV a4) := by
        intro hs; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact hne_p (Or.inl ⟨htoV_inj a1 ha1 a3 ha3 h1', htoV_inj a2 ha2 a4 ha4 h2'⟩)
        · exact hne_p (Or.inr ⟨htoV_inj a1 ha1 a4 ha4 h1', htoV_inj a2 ha2 a3 ha3 h2'⟩)
      exact hrb (toV a1) (htoV_mem a1 ha1) (toV a2) (htoV_mem a2 ha2)
        (toV a3) (htoV_mem a3 ha3) (toV a4) (htoV_mem a4 ha4)
        (fun h' => h12 (htoV_inj a1 ha1 a2 ha2 h'))
        (fun h' => h34 (htoV_inj a3 ha3 a4 ha4 h'))
        hne_s
        (by rw [htoV_col a1 ha1 a2 ha2 h12, htoV_col a3 ha3 a4 ha4 h34, hsum])
    have hbound := (weak_sidon_bound hl2 B hsid).1
    zify [show 1 ≤ q by omega, show 2 ≤ q by omega] at h2l hB_card hbound ⊢
    nlinarith

end Erdos811
