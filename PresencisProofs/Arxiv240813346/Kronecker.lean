module

public import PresencisProofs.Arxiv240813346.Basic
public import PresencisProofs.Arxiv240813346.Small
public import PresencisProofs.Arxiv240813346.Analytic

@[expose] public section

/-!
# Pentagonal-Newton Kronecker Certificates for `arXiv:2408.13346`

Certifies in the pure Lean 4 kernel (`by decide`, zero `native_decide`, zero `set_option`):
1. Exact values of `q m = #(Nat.Partition.odds m)` for all `0 ≤ m ≤ 5200`, via Euler's
   Pentagonal Number Theorem (`Q(X) * E(X) ≡ E(X^2) (mod X^{5201})`) at Kronecker slot width `B = 400`.
2. Exact values of `#(G_le1 n) = H.coeff n + G1.coeff n` for all `0 ≤ n ≤ 5200`, via the
   generating-function identities `H(X) * R(X^3) ≡ R(X) (mod X^{5201})` and
   `G1(X) ≡ H(X) * S_G1(X) (mod X^{5201})`.
3. `finite_range_77_5200`: `distinctCount 3 n ≤ oddCount 3 n` for all `77 ≤ n ≤ 5200`.
4. `q_base_lt_5200`: `(1 / 280) * exp (1.77 * √m) ≤ q m` for all `m < 5200`.
5. `small_range_21_76`: `distinctCount 3 n ≤ oddCount 3 n` for all `21 ≤ n ≤ 76`.
-/

namespace Arxiv240813346

open Polynomial
open scoped Finset

/-! ### Part 1: Base-256 `pow2Fast`, `packPoly`, `unpackPoly`, and 4-slot tree helpers -/

/-- Base-256 fast power of `2` (depth ≤ 3 for exponents `< 256^3`; all `2 ^ k` use `k < 256`). -/
def pow2Fast : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n < 256 then 2 ^ n
    else
      let h := pow2Fast fuel (n / 256)
      let h2 := h * h; let h4 := h2 * h2; let h8 := h4 * h4; let h16 := h8 * h8
      let h32 := h16 * h16; let h64 := h32 * h32; let h128 := h64 * h64; let h256 := h128 * h128
      h256 * (2 ^ (n % 256))

lemma pow2Fast_eq : ∀ fuel n : ℕ, n < 256 ^ fuel → pow2Fast fuel n = 2 ^ n
  | 0, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; rfl
  | fuel + 1, n, hn => by
    unfold pow2Fast
    split_ifs with hlt
    · rfl
    · have hdiv : n / 256 < 256 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 256)]
        rwa [pow_succ] at hn
      have ih := pow2Fast_eq fuel (n / 256) hdiv
      dsimp only
      rw [ih]
      have hsq : ∀ a : ℕ, (2 ^ a) * (2 ^ a) = 2 ^ (2 * a) := fun a => by
        rw [← pow_add, two_mul]
      rw [hsq, hsq, hsq, hsq, hsq, hsq, hsq, hsq, ← pow_add]
      congr 1
      omega

def B400 : ℕ := 400
def N5200 : ℕ := 5200
def base400 : ℕ := pow2Fast 4 B400
def cap400 : ℕ := pow2Fast 4 ((5200 + 1) * B400)

lemma pow2Fast4_eq {n : ℕ} (hn : n < 256 ^ 4) : pow2Fast 4 n = 2 ^ n :=
  pow2Fast_eq 4 n hn

lemma base400_eq : base400 = 2 ^ 400 := by
  unfold base400 B400
  exact pow2Fast4_eq (by norm_num)

lemma cap400_eq : cap400 = 2 ^ ((5200 + 1) * 400) := by
  unfold cap400 B400
  exact pow2Fast4_eq (by norm_num)

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma mod_pow_div_mod {x b j m : ℕ} (hb : 0 < b) (hjm : j < m) :
    (x % b ^ m / b ^ j) % b = (x / b ^ j) % b := by
  have hpow : b ^ m = b ^ j * b * b ^ (m - j - 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have h1 : x = x % b ^ m + (b * (b ^ (m - j - 1) * (x / b ^ m))) * b ^ j := by
    calc x = x % b ^ m + b ^ m * (x / b ^ m) := (Nat.mod_add_div x (b ^ m)).symm
      _ = x % b ^ m + (b ^ j * b * b ^ (m - j - 1)) * (x / b ^ m) := by rw [hpow]
      _ = x % b ^ m + (b * (b ^ (m - j - 1) * (x / b ^ m))) * b ^ j := by ring
  have h2 : x / b ^ j = x % b ^ m / b ^ j + b * (b ^ (m - j - 1) * (x / b ^ m)) := by
    conv_lhs => rw [h1]
    exact Nat.add_mul_div_right _ _ (Nat.pow_pos hb)
  rw [h2, Nat.add_mul_mod_self_left]

private lemma mod_pow2_div_mod {x j m : ℕ} (hjm : j < m) :
    (x % 2 ^ (m * 400) / 2 ^ (j * 400)) % 2 ^ 400 = (x / 2 ^ (j * 400)) % 2 ^ 400 := by
  have h := mod_pow_div_mod (x := x) (b := 2 ^ 400) (j := j) (m := m) (Nat.two_pow_pos 400) hjm
  have h1 : (2 ^ 400) ^ m = 2 ^ (m * 400) := by rw [← pow_mul, mul_comm]
  have h2 : (2 ^ 400) ^ j = 2 ^ (j * 400) := by rw [← pow_mul, mul_comm]
  rw [h1, h2] at h
  exact h

private lemma mul_pow2_lt_400 {a b : ℕ} (h : a + b + 13 ≤ 400) :
    5201 * 2 ^ a * 2 ^ b < 2 ^ 400 := by
  have h5201 : 5201 < 2 ^ 13 := by decide
  calc 5201 * 2 ^ a * 2 ^ b < 2 ^ 13 * 2 ^ a * 2 ^ b :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h5201 (Nat.two_pow_pos a)) (Nat.two_pow_pos b)
    _ = 2 ^ (13 + a + b) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ 400 := Nat.pow_le_pow_right (by omega) (by omega)

private lemma pow2_lt_pow2 {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega) h

/-- Kronecker packing of the degree `≤ N` part of `P : Polynomial ℕ` at slot width `B`. -/
def packPoly (B N : ℕ) (P : Polynomial ℕ) : ℕ :=
  ∑ k ∈ Finset.range (N + 1), P.coeff k * 2 ^ (k * B)

/-- Unpacking a Kronecker integer at slot width `B` into a `Polynomial ℕ` of degree `≤ N`. -/
noncomputable def unpackPoly (B N : ℕ) (x : ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C ((x / 2 ^ (k * B)) % 2 ^ B) * Polynomial.X ^ k

lemma unpackPoly_coeff (B N x k : ℕ) :
    (unpackPoly B N x).coeff k = if k ≤ N then (x / 2 ^ (k * B)) % 2 ^ B else 0 := by
  unfold unpackPoly
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hbN : b ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : k ≠ b := by omega
    simp [hne]

lemma packPoly_lt {B N : ℕ} {P : Polynomial ℕ} (h : ∀ k ≤ N, P.coeff k < 2 ^ B) :
    packPoly B N P < 2 ^ ((N + 1) * B) := by
  induction N with
  | zero =>
    unfold packPoly
    simp only [Nat.zero_add, Finset.sum_range_one, zero_mul, pow_zero, mul_one, one_mul]
    exact h 0 le_rfl
  | succ N ih =>
    unfold packPoly at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 : P.coeff (N + 1) + 1 ≤ 2 ^ B := h (N + 1) le_rfl
    have hpow : 2 ^ ((N + 1 + 1) * B) = 2 ^ B * 2 ^ ((N + 1) * B) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    calc (∑ k ∈ Finset.range (N + 1), P.coeff k * 2 ^ (k * B)) + P.coeff (N + 1) * 2 ^ ((N + 1) * B)
        < 2 ^ ((N + 1) * B) + P.coeff (N + 1) * 2 ^ ((N + 1) * B) := Nat.add_lt_add_right h1 _
      _ = (P.coeff (N + 1) + 1) * 2 ^ ((N + 1) * B) := by ring
      _ ≤ 2 ^ B * 2 ^ ((N + 1) * B) := Nat.mul_le_mul_right _ h2

lemma packPoly_unpackPoly (B N x : ℕ) :
    packPoly B N (unpackPoly B N x) = x % 2 ^ ((N + 1) * B) := by
  unfold packPoly
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, unpackPoly_coeff, le_refl, ↓reduceIte,
      zero_mul, pow_zero, Nat.div_one, mul_one, one_mul]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hlow : (∑ k ∈ Finset.range (N + 1), (unpackPoly B (N + 1) x).coeff k * 2 ^ (k * B)) =
        ∑ k ∈ Finset.range (N + 1), (unpackPoly B N x).coeff k * 2 ^ (k * B) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [unpackPoly_coeff, hkN, Nat.le_succ_of_le hkN]
    rw [hlow, ih, unpackPoly_coeff]
    simp only [le_refl, ↓reduceIte]
    have hpow : 2 ^ ((N + 1 + 1) * B) = 2 ^ ((N + 1) * B) * 2 ^ B := by
      rw [← pow_add]; congr 1; ring
    rw [hpow, Nat.mod_mul]
    ring

lemma packPoly_coeff_extract {B N k : ℕ} {P : Polynomial ℕ}
    (h : ∀ j ≤ N, P.coeff j < 2 ^ B) (hk : k ≤ N) :
    (packPoly B N P / 2 ^ (k * B)) % 2 ^ B = P.coeff k := by
  have hlt_lo : (∑ j ∈ Finset.range k, P.coeff j * 2 ^ (j * B)) < 2 ^ (k * B) := by
    cases k with
    | zero => simp
    | succ k' =>
      exact packPoly_lt (B := B) (N := k') (P := P) (fun j hj => h j (by omega))
  have hsplit : packPoly B N P =
      (∑ j ∈ Finset.range k, P.coeff j * 2 ^ (j * B)) +
      (P.coeff k + 2 ^ B * (∑ j ∈ Finset.Ico (k + 1) (N + 1), P.coeff j * 2 ^ ((j - (k + 1)) * B))) *
        2 ^ (k * B) := by
    unfold packPoly
    have h1 := (Finset.sum_range_add_sum_Ico (fun j => P.coeff j * 2 ^ (j * B))
      (Nat.le_succ_of_le hk)).symm
    rw [h1]
    congr 1
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hk)]
    rw [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hexp : 2 ^ (j * B) = 2 ^ B * 2 ^ ((j - (k + 1)) * B) * 2 ^ (k * B) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have : j = 1 + (j - (k + 1)) + k := by omega
      calc j * B = (1 + (j - (k + 1)) + k) * B := by rw [← this]
        _ = B + (j - (k + 1)) * B + k * B := by ring
    rw [hexp]; ring
  rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt_lo, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h k hk)]

lemma packPoly_add (B N : ℕ) (P Q : Polynomial ℕ) :
    packPoly B N (P + Q) = packPoly B N P + packPoly B N Q := by
  unfold packPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_add, add_mul]

lemma packPoly_mul_trunc {B N : ℕ} {P Q : Polynomial ℕ} :
    (packPoly B N P * packPoly B N Q) % 2 ^ ((N + 1) * B) =
    packPoly B N (P * Q) % 2 ^ ((N + 1) * B) := by
  unfold packPoly
  rw [Finset.sum_mul_sum]
  let S := (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))
  let Slo := S.filter (fun ij => ij.1 + ij.2 ≤ N)
  let Shi := S.filter (fun ij => ¬ ij.1 + ij.2 ≤ N)
  have hprod_eq : (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        P.coeff i * 2 ^ (i * B) * (Q.coeff j * 2 ^ (j * B))) =
      (∑ ij ∈ Slo, P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B)) +
      (∑ ij ∈ Shi, P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B)) := by
    rw [← Finset.sum_product']
    have hrew : (∑ ij ∈ S, P.coeff ij.1 * 2 ^ (ij.1 * B) * (Q.coeff ij.2 * 2 ^ (ij.2 * B))) =
        ∑ ij ∈ S, P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B) := by
      refine Finset.sum_congr rfl fun ij _ => ?_
      have hpow : 2 ^ (ij.1 * B) * 2 ^ (ij.2 * B) = 2 ^ ((ij.1 + ij.2) * B) := by
        rw [← pow_add, add_mul]
      calc P.coeff ij.1 * 2 ^ (ij.1 * B) * (Q.coeff ij.2 * 2 ^ (ij.2 * B))
          = P.coeff ij.1 * Q.coeff ij.2 * (2 ^ (ij.1 * B) * 2 ^ (ij.2 * B)) := by ring
        _ = P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B) := by rw [hpow]
    rw [hrew]
    exact (Finset.sum_filter_add_sum_filter_not S (fun ij => ij.1 + ij.2 ≤ N) _).symm
  have hdvd_hi : 2 ^ ((N + 1) * B) ∣ ∑ ij ∈ Shi, P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B) := by
    refine Finset.dvd_sum fun ij hij => ?_
    have hge : N + 1 ≤ ij.1 + ij.2 := by
      have := (Finset.mem_filter.mp hij).2; omega
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right B hge)) _
  have hlo_eq : (∑ ij ∈ Slo, P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B)) =
      ∑ k ∈ Finset.range (N + 1), (P * Q).coeff k * 2 ^ (k * B) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Slo) (t := Finset.range (N + 1))
      (g := fun ij => ij.1 + ij.2)
      (f := fun ij => P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B))
      (fun ij hij => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hij).2))
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j),
        Finset.sum_mul]
    have hcongr : (∑ ij ∈ Slo.filter (fun ij => ij.1 + ij.2 = k),
          P.coeff ij.1 * Q.coeff ij.2 * 2 ^ ((ij.1 + ij.2) * B)) =
        ∑ ij ∈ Slo.filter (fun ij => ij.1 + ij.2 = k),
          P.coeff ij.1 * Q.coeff ij.2 * 2 ^ (k * B) :=
      Finset.sum_congr rfl fun ij hij => by rw [(Finset.mem_filter.mp hij).2]
    rw [hcongr]
    refine Finset.sum_nbij (fun ij => ij.1) ?_ ?_ ?_ ?_
    · intro ij hij
      have hsum := (Finset.mem_filter.mp hij).2
      exact Finset.mem_range.mpr (by omega)
    · intro ij₁ hij₁ ij₂ hij₂ hEq
      have h1 := (Finset.mem_filter.mp hij₁).2
      have h2 := (Finset.mem_filter.mp hij₂).2
      dsimp only at hEq
      exact Prod.ext hEq (by omega)
    · intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine ⟨(i, k - i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         by omega⟩, by omega⟩, rfl⟩
    · intro ij hij
      have hsum := (Finset.mem_filter.mp hij).2
      have : ij.2 = k - ij.1 := by omega
      rw [this]
  rw [hprod_eq, hlo_eq]
  rcases hdvd_hi with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left]

lemma packPoly_eq_mod_iff {B N : ℕ} {P Q : Polynomial ℕ}
    (hP : ∀ k ≤ N, P.coeff k < 2 ^ B) (hQ : ∀ k ≤ N, Q.coeff k < 2 ^ B) :
    packPoly B N P % 2 ^ ((N + 1) * B) = packPoly B N Q % 2 ^ ((N + 1) * B) ↔
    ∀ k ≤ N, P.coeff k = Q.coeff k := by
  rw [Nat.mod_eq_of_lt (packPoly_lt hP), Nat.mod_eq_of_lt (packPoly_lt hQ)]
  constructor
  · intro hEq k hk
    have := congrArg (fun x => (x / 2 ^ (k * B)) % 2 ^ B) hEq
    rwa [packPoly_coeff_extract hP hk, packPoly_coeff_extract hQ hk] at this
  · intro h
    unfold packPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Precomputed squaring table `[cur^(2^(k-1)), ..., cur^2, cur]`. -/
def sqTable : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, cur, acc => sqTable k (cur * cur) (cur :: acc)

lemma sqTable_eq (k : ℕ) (cur : ℕ) (acc : List ℕ) :
    sqTable k cur acc = (List.range k).reverse.map (fun i => cur ^ (2 ^ i)) ++ acc := by
  induction k generalizing cur acc with
  | zero => simp [sqTable]
  | succ k ih =>
    unfold sqTable
    rw [ih (cur * cur) (cur :: acc)]
    have hrange : (List.range (k + 1)).reverse = ((List.range k).reverse.map (· + 1)) ++ [0] := by
      have : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := List.range_succ_eq_map
      rw [this, List.reverse_cons, List.map_reverse]
    rw [hrange, List.map_append, List.map_map, List.append_assoc]
    simp only [List.map_singleton, pow_zero, pow_one, List.singleton_append]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]
    rw [pow_succ', pow_mul, sq]

/-- Check that every slot in a 4-slot-leaf binary tree is strictly `< lim`. -/
def checkBoundTree (lim : ℕ) : List ℕ → ℕ → Bool
  | [], x =>
    let c0 := x % base400; let x1 := x / base400
    let c1 := x1 % base400; let x2 := x1 / base400
    let c2 := x2 % base400; let c3 := x2 / base400
    c0 < lim && c1 < lim && c2 < lim && c3 < lim
  | sh :: shs, x =>
    if x == 0 then true
    else checkBoundTree lim shs (x % sh) && checkBoundTree lim shs (x / sh)

/-- Table `[base400^(4*2^10), ..., base400^4]` covering `4 * 2^11 = 8192` slots. -/
def tab400_4_11 : List ℕ :=
  let b2 := base400 * base400
  sqTable 11 (b2 * b2) []

def tab8_4_11 : List ℕ :=
  sqTable 11 (256 * 256 * 256 * 256) []

lemma checkBoundTree_spec (lim : ℕ) (hlim : 0 < lim) :
    ∀ (k : ℕ) (x : ℕ),
      checkBoundTree lim ((List.range k).reverse.map (fun i => (2 ^ (4 * 400)) ^ (2 ^ i))) x = true →
      ∀ j < 4 * 2 ^ k, (x / 2 ^ (j * 400)) % 2 ^ 400 < lim
  | 0, x, h, j, hj => by
    simp only [List.range_zero, List.reverse_nil, List.map_nil] at h
    unfold checkBoundTree at h
    rw [base400_eq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hj4 : j < 4 := by simpa using hj
    have h2 : x / 2 ^ 400 / 2 ^ 400 = x / 2 ^ (2 * 400) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have h3 : x / 2 ^ 400 / 2 ^ 400 / 2 ^ 400 = x / 2 ^ (3 * 400) := by
      rw [h2, Nat.div_div_eq_div_mul, ← pow_add]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simp only [zero_mul, pow_zero, Nat.div_one]; exact h.1.1.1
    · simp only [one_mul]; exact h.1.1.2
    · rw [← h2]; exact h.1.2
    · rw [← h3]
      exact lt_of_le_of_lt (Nat.mod_le _ _) h.2
  | k + 1, x, h, j, hj => by
    have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [hrev, List.map_cons] at h
    unfold checkBoundTree at h
    split_ifs at h with hx0
    · have : x = 0 := beq_iff_eq.mp hx0
      subst this; rw [Nat.zero_div, Nat.zero_mod]; exact hlim
    · simp only [Bool.and_eq_true] at h
      set sh := (2 ^ (4 * 400)) ^ (2 ^ k)
      have hsh_eq : sh = 2 ^ (4 * 2 ^ k * 400) := by
        dsimp only [sh]; rw [← pow_mul]; congr 1; ring
      by_cases hlt : j < 4 * 2 ^ k
      · have ih := checkBoundTree_spec lim hlim k (x % sh) h.1 j hlt
        rw [hsh_eq, mod_pow2_div_mod hlt] at ih
        exact ih
      · have hge : 4 * 2 ^ k ≤ j := by omega
        have hj' : j - 4 * 2 ^ k < 4 * 2 ^ k := by
          have : 4 * 2 ^ (k + 1) = 4 * 2 ^ k + 4 * 2 ^ k := by rw [pow_succ]; ring
          omega
        have ih := checkBoundTree_spec lim hlim k (x / sh) h.2 (j - 4 * 2 ^ k) hj'
        have hdiv : x / sh / 2 ^ ((j - 4 * 2 ^ k) * 400) = x / 2 ^ (j * 400) := by
          rw [Nat.div_div_eq_div_mul, hsh_eq, ← pow_add]
          refine congrArg (x / ·) (congrArg (2 ^ ·) ?_)
          have : 4 * 2 ^ k + (j - 4 * 2 ^ k) = j := by omega
          calc 4 * 2 ^ k * 400 + (j - 4 * 2 ^ k) * 400 = (4 * 2 ^ k + (j - 4 * 2 ^ k)) * 400 := by ring
            _ = j * 400 := by rw [this]
        rwa [hdiv] at ih

lemma checkBoundTree_400 {lim x : ℕ} (hlim : 0 < lim)
    (h : checkBoundTree lim tab400_4_11 x = true) :
    ∀ j ≤ 5200, (x / 2 ^ (j * 400)) % 2 ^ 400 < lim := by
  have htab : tab400_4_11 = (List.range 11).reverse.map (fun i => (2 ^ (4 * 400)) ^ (2 ^ i)) := by
    unfold tab400_4_11
    rw [sqTable_eq, List.append_nil, base400_eq]
    have h4 : 2 ^ 400 * 2 ^ 400 * (2 ^ 400 * 2 ^ 400) = 2 ^ (4 * 400) := by
      rw [← pow_add, ← pow_add]
    rw [h4]
  rw [htab] at h
  intro j hj
  exact checkBoundTree_spec lim hlim 11 x h j (by omega)

/-- 4-slot-leaf repack / stretch via precomputed squaring tables. -/
def mapSlots4 (b1 b2 : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, x =>
    if x == 0 then 0
    else
      let c0 := x % b1; let x1 := x / b1
      let c1 := x1 % b1; let x2 := x1 / b1
      let c2 := x2 % b1; let c3 := x2 / b1
      c0 + b2 * (c1 + b2 * (c2 + b2 * c3))
  | sh1 :: s1s, sh2 :: s2s, x =>
    if x == 0 then 0
    else mapSlots4 b1 b2 s1s s2s (x % sh1) + mapSlots4 b1 b2 s1s s2s (x / sh1) * sh2
  | _, _, x => x

lemma mapSlots4_spec (b1 b2 : ℕ) (hb1 : 0 < b1) :
    ∀ (k : ℕ) (x : ℕ), x < b1 ^ (4 * 2 ^ k) →
      mapSlots4 b1 b2
        ((List.range k).reverse.map (fun i => (b1 ^ 4) ^ (2 ^ i)))
        ((List.range k).reverse.map (fun i => (b2 ^ 4) ^ (2 ^ i))) x =
      ∑ j ∈ Finset.range (4 * 2 ^ k), ((x / b1 ^ j) % b1) * b2 ^ j
  | 0, x, hx => by
    simp only [List.range_zero, List.reverse_nil, List.map_nil, pow_zero, mul_one] at hx ⊢
    unfold mapSlots4
    split_ifs with hx0
    · have : x = 0 := beq_iff_eq.mp hx0
      subst this; simp
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.div_one, mul_one, pow_one]
      have hd2 : x / b1 / b1 = x / b1 ^ 2 := by rw [Nat.div_div_eq_div_mul, sq]
      have hd3 : x / b1 ^ 2 / b1 = x / b1 ^ 3 := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hc3 : x / b1 ^ 3 < b1 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hb1)]
        rwa [pow_succ'] at hx
      rw [hd2, hd3, Nat.mod_eq_of_lt hc3]
      ring
  | k + 1, x, hx => by
    have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [hrev, List.map_cons, List.map_cons]
    unfold mapSlots4
    split_ifs with hx0
    · have : x = 0 := beq_iff_eq.mp hx0
      subst this; simp
    · set m := 4 * 2 ^ k
      have hm2 : 4 * 2 ^ (k + 1) = m + m := by dsimp only [m]; rw [pow_succ]; ring
      have hsh1 : (b1 ^ 4) ^ (2 ^ k) = b1 ^ m := by dsimp only [m]; rw [← pow_mul]
      have hsh2 : (b2 ^ 4) ^ (2 ^ k) = b2 ^ m := by dsimp only [m]; rw [← pow_mul]
      have hlt_lo : x % ((b1 ^ 4) ^ (2 ^ k)) < b1 ^ m := by
        rw [hsh1]; exact Nat.mod_lt x (Nat.pow_pos hb1)
      have hlt_hi : x / ((b1 ^ 4) ^ (2 ^ k)) < b1 ^ m := by
        rw [hsh1, Nat.div_lt_iff_lt_mul (Nat.pow_pos hb1), ← pow_add, ← hm2]; exact hx
      rw [mapSlots4_spec b1 b2 hb1 k _ hlt_lo, mapSlots4_spec b1 b2 hb1 k _ hlt_hi,
          hm2, Finset.sum_range_add, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        rw [hsh1, mod_pow_div_mod hb1 hjm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsh1, hsh2, Nat.div_div_eq_div_mul, ← pow_add, mul_assoc, ← pow_add]
        congr 2; ring

def log2Ceil : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2Ceil fuel ((n + 1) / 2)

lemma le_two_pow_log2Ceil : ∀ fuel n, n ≤ 2 ^ fuel → n ≤ 2 ^ log2Ceil fuel n
  | 0, n, hn => by simp [log2Ceil] at hn ⊢; exact hn
  | fuel + 1, n, hn => by
    unfold log2Ceil
    split_ifs with h1
    · simpa using h1
    · have hhalf : (n + 1) / 2 ≤ 2 ^ fuel := by
        rw [pow_succ] at hn; omega
      have ih := le_two_pow_log2Ceil fuel ((n + 1) / 2) hhalf
      rw [pow_add, pow_one]
      omega

/-- Stretch packed polynomial `P(X)` to `P(X^s) mod X^{5201}` at slot width `B = 400`. -/
def stretch (s x : ℕ) : ℕ :=
  let len := N5200 / s + 1
  let blocks := (len + 3) / 4
  let d := log2Ceil 12 blocks
  let tr := x % pow2Fast 4 (len * B400)
  let b1 := base400
  let b2 := pow2Fast 4 (s * B400)
  let b1_4 := let t := b1 * b1; t * t
  let b2_4 := let t := b2 * b2; t * t
  mapSlots4 b1 b2 (sqTable d b1_4 []) (sqTable d b2_4 []) tr

/-- Polynomial substitution `P(X^s)` (avoiding `Polynomial.expand` API specifics). -/
noncomputable def stretchPoly {R : Type*} [Semiring R] (s : ℕ) (P : Polynomial R) : Polynomial R :=
  P.comp (Polynomial.X ^ s)

lemma stretchPoly_coeff {R : Type*} [Semiring R] {s : ℕ} (hs : 1 ≤ s) (P : Polynomial R) (m : ℕ) :
    (stretchPoly s P).coeff m = if s ∣ m then P.coeff (m / s) else 0 := by
  unfold stretchPoly
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hdvd : s ∣ m
    · simp only [hdvd, ↓reduceIte]
      rcases hdvd with ⟨q, rfl⟩
      have hdiv : s * q / s = q := Nat.mul_div_cancel_left q (by omega)
      rw [hdiv]
      by_cases hnq : n = q
      · subst hnq; simp
      · have hne : s * n ≠ s * q := fun h => hnq (Nat.eq_of_mul_eq_mul_left (by omega) h)
        simp [hnq, hne]
    · simp only [hdvd, ↓reduceIte]
      have hne : s * n ≠ m := fun h => hdvd ⟨n, h.symm⟩
      simp [hne]

lemma stretchPoly_mul {R : Type*} [CommSemiring R] (s : ℕ) (P Q : Polynomial R) :
    stretchPoly s (P * Q) = stretchPoly s P * stretchPoly s Q := Polynomial.mul_comp P Q _

lemma stretchPoly_add {R : Type*} [Semiring R] (s : ℕ) (P Q : Polynomial R) :
    stretchPoly s (P + Q) = stretchPoly s P + stretchPoly s Q := Polynomial.add_comp

lemma stretchPoly_sub {R : Type*} [Ring R] (s : ℕ) (P Q : Polynomial R) :
    stretchPoly s (P - Q) = stretchPoly s P - stretchPoly s Q := Polynomial.sub_comp

lemma stretchPoly_one {R : Type*} [Semiring R] (s : ℕ) :
    stretchPoly s (1 : Polynomial R) = 1 := Polynomial.one_comp

lemma stretchPoly_X_pow {R : Type*} [CommSemiring R] (s k : ℕ) :
    stretchPoly s ((Polynomial.X : Polynomial R) ^ k) = Polynomial.X ^ (s * k) := by
  induction k with
  | zero => simp [stretchPoly_one]
  | succ k ih =>
    rw [pow_succ, stretchPoly_mul, ih]
    have hX : stretchPoly s (Polynomial.X : Polynomial R) = Polynomial.X ^ s := Polynomial.X_comp
    rw [hX, ← pow_add, mul_add, mul_one]

lemma stretchPoly_prod {R ι : Type*} [CommSemiring R] (s : ℕ) (S : Finset ι) (f : ι → Polynomial R) :
    stretchPoly s (∏ i ∈ S, f i) = ∏ i ∈ S, stretchPoly s (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [stretchPoly_one]
  | insert a t ha ih => rw [Finset.prod_insert ha, stretchPoly_mul, ih, Finset.prod_insert ha]

lemma stretch_eq_packPoly {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ 5200) {P : Polynomial ℕ}
    (hP : ∀ k ≤ 5200, P.coeff k < 2 ^ 400) :
    stretch s (packPoly 400 5200 P) = packPoly 400 5200 (stretchPoly s P) := by
  unfold stretch
  dsimp only
  set len := N5200 / s + 1
  set blocks := (len + 3) / 4
  set d := log2Ceil 12 blocks
  have hlen_le : len ≤ 5201 := by dsimp only [len, N5200]; have := Nat.div_le_self 5200 s; omega
  have hblocks_le : blocks ≤ 2 ^ 12 := by dsimp only [blocks]; omega
  have hlen_le_4 : len ≤ 4 * 2 ^ d := by
    have h1 := le_two_pow_log2Ceil 12 blocks hblocks_le
    dsimp only [blocks, d] at h1 ⊢; omega
  have htr_pow : pow2Fast 4 (len * B400) = 2 ^ (len * 400) := pow2Fast4_eq (by dsimp only [B400]; omega)
  have hb2_pow : pow2Fast 4 (s * B400) = 2 ^ (s * 400) := pow2Fast4_eq (by dsimp only [B400]; omega)
  rw [htr_pow, hb2_pow, base400_eq, sqTable_eq, sqTable_eq, List.append_nil, List.append_nil]
  have hb1_4 : 2 ^ 400 * 2 ^ 400 * (2 ^ 400 * 2 ^ 400) = (2 ^ 400) ^ 4 := by
    generalize (2 ^ 400 : ℕ) = B; ring
  have hb2_4 : 2 ^ (s * 400) * 2 ^ (s * 400) * (2 ^ (s * 400) * 2 ^ (s * 400)) = (2 ^ (s * 400)) ^ 4 := by
    generalize (2 ^ (s * 400) : ℕ) = B; ring
  rw [hb1_4, hb2_4]
  have htr_lt : packPoly 400 5200 P % 2 ^ (len * 400) < (2 ^ 400) ^ (4 * 2 ^ d) := by
    calc packPoly 400 5200 P % 2 ^ (len * 400) < 2 ^ (len * 400) := Nat.mod_lt _ (Nat.two_pow_pos _)
      _ ≤ 2 ^ (4 * 2 ^ d * 400) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right 400 hlen_le_4)
      _ = (2 ^ 400) ^ (4 * 2 ^ d) := by rw [← pow_mul, mul_comm]
  rw [mapSlots4_spec (2 ^ 400) (2 ^ (s * 400)) (Nat.two_pow_pos _) d _ htr_lt]
  have htr_slot : ∀ j < 4 * 2 ^ d,
      ((packPoly 400 5200 P % 2 ^ (len * 400)) / (2 ^ 400) ^ j) % 2 ^ 400 =
      if j < len then P.coeff j else 0 := by
    intro j _
    by_cases hjl : j < len
    · simp only [hjl, ↓reduceIte]
      have hpow_j : (2 ^ 400) ^ j = 2 ^ (j * 400) := by rw [← pow_mul, mul_comm]
      rw [hpow_j, mod_pow2_div_mod hjl, packPoly_coeff_extract hP (by omega)]
    · simp only [hjl, ↓reduceIte]
      have hlt : packPoly 400 5200 P % 2 ^ (len * 400) < (2 ^ 400) ^ j := by
        calc packPoly 400 5200 P % 2 ^ (len * 400) < 2 ^ (len * 400) := Nat.mod_lt _ (Nat.two_pow_pos _)
          _ ≤ 2 ^ (j * 400) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right 400 (by omega))
          _ = (2 ^ 400) ^ j := by rw [← pow_mul, mul_comm]
      rw [Nat.div_eq_of_lt hlt]; simp
  have hsum1 : (∑ j ∈ Finset.range (4 * 2 ^ d),
        ((packPoly 400 5200 P % 2 ^ (len * 400)) / (2 ^ 400) ^ j) % 2 ^ 400 * (2 ^ (s * 400)) ^ j) =
      ∑ j ∈ Finset.range len, P.coeff j * 2 ^ (s * j * 400) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [htr_slot j (Finset.mem_range.mp hj)])]
    rw [← Finset.sum_subset (Finset.range_mono hlen_le_4)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range.mp hj, ↓reduceIte]
      rw [← pow_mul]
      exact congrArg (P.coeff j * ·) (congrArg (2 ^ ·) (by ring))
    · intro j _ hj; simp [Finset.mem_range.not.mp hj]
  rw [hsum1]
  unfold packPoly
  have hrhs_eq : (∑ k ∈ Finset.range (5200 + 1), (stretchPoly s P).coeff k * 2 ^ (k * 400)) =
      ∑ k ∈ (Finset.range (5200 + 1)).filter (s ∣ ·), P.coeff (k / s) * 2 ^ (k * 400) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by rw [stretchPoly_coeff hs1]; split_ifs <;> simp
  rw [hrhs_eq]
  refine Finset.sum_nbij (fun j => s * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjl : j < len := Finset.mem_range.mp hj
    have hsj : s * j ≤ 5200 := by
      have : j ≤ 5200 / s := by dsimp only [len, N5200] at hjl; omega
      exact le_trans (Nat.mul_le_mul_left s this) (Nat.mul_div_le 5200 s)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right s j⟩
  · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkR, ⟨j, rfl⟩⟩
    have hj_lt : j < len := by
      have hk5200 : s * j ≤ 5200 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkR)
      have : j ≤ 5200 / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
      dsimp only [len, N5200]; omega
    exact ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩
  · intro j _
    rw [Nat.mul_div_cancel_left j (by omega)]

/-! ### Part 2: Exact Generating Functions `polyQ`, `polyH`, `polyG1` -/

noncomputable def polyQ (S : Finset ℕ) : Polynomial ℕ :=
  ∏ k ∈ S, (1 + Polynomial.X ^ k)

lemma polyQ_coeff_eq_card_subsets (S : Finset ℕ) (m : ℕ) :
    (polyQ S).coeff m = #(S.powerset.filter fun T => ∑ x ∈ T, x = m) := by
  classical
  induction S using Finset.induction generalizing m with
  | empty =>
    simp only [polyQ, Finset.prod_empty, Polynomial.coeff_one, Finset.powerset_empty,
      Finset.filter_singleton, Finset.sum_empty]
    by_cases h : m = 0
    · subst h; simp
    · simp [h, Ne.symm h]
  | @insert a t ha ih =>
    rw [polyQ, Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_mul']
    have hsplit : (insert a t).powerset.filter (fun T => ∑ x ∈ T, x = m) =
        (t.powerset.filter fun T => ∑ x ∈ T, x = m) ∪
        (if a ≤ m then (t.powerset.filter fun T => ∑ x ∈ T, x = m - a).image (insert a) else ∅) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union]
      constructor
      · rintro ⟨hTsub, hTsum⟩
        by_cases haT : a ∈ T
        · right
          have ha_le : a ≤ m := by rw [← hTsum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) haT
          simp only [ha_le, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨T.erase a, ⟨fun x hx => ?_, ?_⟩, Finset.insert_erase haT⟩
          · have h1 := hTsub (Finset.mem_of_mem_erase hx)
            rcases Finset.mem_insert.mp h1 with rfl | hxt
            · exact absurd rfl (Finset.ne_of_mem_erase hx)
            · exact hxt
          · have hsum := Finset.add_sum_erase T id haT
            dsimp only [id] at hsum; omega
        · left
          refine ⟨fun x hx => ?_, hTsum⟩
          rcases Finset.mem_insert.mp (hTsub hx) with rfl | hxt
          · exact absurd hx haT
          · exact hxt
      · rintro (⟨hTsub, hTsum⟩ | hR)
        · exact ⟨Finset.Subset.trans hTsub (Finset.subset_insert a t), hTsum⟩
        · split_ifs at hR with ha_le
          · rcases Finset.mem_image.mp hR with ⟨U, hU, rfl⟩
            rcases Finset.mem_filter.mp hU with ⟨hUp, hUsum⟩
            have hUt : U ⊆ t := Finset.mem_powerset.mp hUp
            have haU : a ∉ U := fun h => ha (hUt h)
            refine ⟨Finset.insert_subset_insert a hUt, ?_⟩
            rw [Finset.sum_insert haU, hUsum]; omega
          · simp at hR
    have hdisj : Disjoint (t.powerset.filter fun T => ∑ x ∈ T, x = m)
        (if a ≤ m then (t.powerset.filter fun T => ∑ x ∈ T, x = m - a).image (insert a) else ∅) := by
      split_ifs with ha_le
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
        have hTt : insert a U ⊆ t := Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1
        exact ha (hTt (Finset.mem_insert_self a U))
      · exact Finset.disjoint_empty_right _
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    change (polyQ t).coeff m + (if a ≤ m then (polyQ t).coeff (m - a) else 0) = _
    rw [ih m]
    congr 1
    split_ifs with ha_le
    · rw [Finset.card_image_of_injOn]
      · exact ih (m - a)
      · intro U₁ hU₁ U₂ hU₂ hEq
        have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
        have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
        have := congrArg (fun s => s.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rfl

lemma polyQ_Icc_coeff_eq_q {N m : ℕ} (hm : m ≤ N) :
    (polyQ (Finset.Icc 1 N)).coeff m = q m := by
  rw [polyQ_coeff_eq_card_subsets, q_eq_distincts]
  refine Finset.card_bij (fun T hT =>
      ({ parts := T.val
         parts_pos := by
           intro x hx
           have hx' : x ∈ T := hx
           exact (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hx')).1
         parts_sum := by
           have hs := (Finset.mem_filter.mp hT).2
           calc T.val.sum = (T.val.map id).sum := by rw [Multiset.map_id]
             _ = ∑ x ∈ T, x := rfl
             _ = m := hs } : Nat.Partition m))
    ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.nodup⟩
  · intro T₁ _ T₂ _ hEq
    have := congrArg Nat.Partition.parts hEq
    exact Finset.val_injective this
  · intro p hp
    have hpnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    refine ⟨p.parts.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩, ?_⟩
    · have hxp : x ∈ p.parts := Multiset.mem_toFinset.mp hx
      have hle : x ≤ m := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hxp
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hxp, le_trans hle hm⟩
    · have hval : p.parts.toFinset.val = p.parts := Multiset.dedup_eq_self.mpr hpnd
      calc ∑ x ∈ p.parts.toFinset, x = p.parts.toFinset.val.sum := by simp only [Finset.sum, Multiset.map_id']
        _ = p.parts.sum := by rw [hval]
        _ = m := p.parts_sum
    · apply Nat.Partition.ext
      exact Multiset.dedup_eq_self.mpr hpnd

noncomputable def AN5200 : Finset ℕ := (Finset.Icc 1 5200).filter inA

noncomputable def polyH (S : Finset ℕ) : Polynomial ℕ :=
  ∏ a ∈ S, (1 + Polynomial.X ^ a + Polynomial.X ^ (2 * a))

noncomputable def polyG1 (S : Finset ℕ) : Polynomial ℕ :=
  ∑ a ∈ S, Polynomial.X ^ (3 * a) * ∏ b ∈ S.erase a, (1 + Polynomial.X ^ b + Polynomial.X ^ (2 * b))

/-- Disjoint pairs `{a, 2*a}` for `a ∈ S ⊆ A`. -/
noncomputable def pairSet (S : Finset ℕ) : Finset ℕ := S ∪ S.image (2 * ·)

open Classical in
noncomputable def C0S (S : Finset ℕ) (m : ℕ) : Finset (Finset ℕ) :=
  (pairSet S).powerset.filter fun T => (∑ x ∈ T, x = m) ∧ ∀ a ∈ S, ¬ (a ∈ T ∧ 2 * a ∈ T)

open Classical in
noncomputable def C1S (S : Finset ℕ) (m : ℕ) : Finset (Finset ℕ) :=
  (pairSet S).powerset.filter fun T => (∑ x ∈ T, x = m) ∧ ∃! a, a ∈ S ∧ a ∈ T ∧ 2 * a ∈ T

lemma pairSet_disj_of_inA {S : Finset ℕ} (hS : ∀ a ∈ S, inA a) {a : ℕ} (ha : inA a) (haS : a ∉ S) :
    a ∉ pairSet S ∧ 2 * a ∉ pairSet S := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact haS h1
    · rcases Finset.mem_image.mp h2 with ⟨b, hb, hEq⟩
      exact not_inA_two_mul (hS b hb) (hEq ▸ ha)
  · intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact not_inA_two_mul ha (hS (2 * a) h1)
    · rcases Finset.mem_image.mp h2 with ⟨b, hb, hEq⟩
      have hba : b = a := by omega
      exact haS (hba ▸ hb)

lemma polyH_coeff_eq_card_C0S : ∀ (S : Finset ℕ), (∀ a ∈ S, inA a) → ∀ m, (polyH S).coeff m = #(C0S S m) := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ m
    simp only [polyH, Finset.prod_empty, Polynomial.coeff_one, C0S, pairSet, Finset.image_empty,
      Finset.union_empty, Finset.powerset_empty, Finset.filter_singleton, Finset.sum_empty]
    by_cases h : m = 0
    · subst h; simp
    · simp [h, Ne.symm h]
  | @insert a t ha ih =>
    intro hS m
    have haA : inA a := hS a (Finset.mem_insert_self a t)
    have htA : ∀ b ∈ t, inA b := fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have ⟨ha_not, h2a_not⟩ := pairSet_disj_of_inA htA haA ha
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero haA.1
    rw [polyH, Finset.prod_insert ha, add_mul, add_mul, one_mul,
        Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    let A0 := C0S t m
    let A1 := if a ≤ m then (C0S t (m - a)).image (insert a) else ∅
    let A2 := if 2 * a ≤ m then (C0S t (m - 2 * a)).image (insert (2 * a)) else ∅
    have hunion : C0S (insert a t) m = A0 ∪ A1 ∪ A2 := by
      ext T
      simp only [C0S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union]
      constructor
      · rintro ⟨hTsub, hTsum, hTno⟩
        have hpa : pairSet (insert a t) = insert a (insert (2 * a) (pairSet t)) := by
          ext x; simp only [pairSet, Finset.mem_union, Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ((rfl | hxt) | ⟨b, (rfl | hbt), rfl⟩)
            · left; rfl
            · right; right; left; exact hxt
            · right; left; rfl
            · right; right; right; exact ⟨b, hbt, rfl⟩
          · rintro (rfl | rfl | (hxt | ⟨b, hbt, rfl⟩))
            · left; left; rfl
            · right; exact ⟨a, Or.inl rfl, rfl⟩
            · left; right; exact hxt
            · right; exact ⟨b, Or.inr hbt, rfl⟩
        rw [hpa] at hTsub
        have hno_a : ¬ (a ∈ T ∧ 2 * a ∈ T) := hTno a (Finset.mem_insert_self a t)
        by_cases h1 : a ∈ T
        · have h2 : 2 * a ∉ T := fun h => hno_a ⟨h1, h⟩
          left; right
          have ha_le : a ≤ m := by rw [← hTsum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1
          simp only [A1, ha_le, ↓reduceIte, Finset.mem_image, C0S, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨T.erase a, ⟨fun x hx => ?_, ?_, fun b hb hboth =>
            hTno b (Finset.mem_insert_of_mem hb) ⟨Finset.mem_of_mem_erase hboth.1, Finset.mem_of_mem_erase hboth.2⟩⟩,
            Finset.insert_erase h1⟩
          · have h1' := hTsub (Finset.mem_of_mem_erase hx)
            rcases Finset.mem_insert.mp h1' with rfl | h1''
            · exact absurd rfl (Finset.ne_of_mem_erase hx)
            · rcases Finset.mem_insert.mp h1'' with rfl | hpt
              · exact absurd (Finset.mem_of_mem_erase hx) h2
              · exact hpt
          · have hs := Finset.add_sum_erase T id h1; dsimp only [id] at hs; omega
        · by_cases h2 : 2 * a ∈ T
          · right
            have h2a_le : 2 * a ≤ m := by rw [← hTsum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h2
            simp only [A2, h2a_le, ↓reduceIte, Finset.mem_image, C0S, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨T.erase (2 * a), ⟨fun x hx => ?_, ?_, fun b hb hboth =>
              hTno b (Finset.mem_insert_of_mem hb) ⟨Finset.mem_of_mem_erase hboth.1, Finset.mem_of_mem_erase hboth.2⟩⟩,
              Finset.insert_erase h2⟩
            · have h1' := hTsub (Finset.mem_of_mem_erase hx)
              rcases Finset.mem_insert.mp h1' with rfl | h1''
              · exact absurd (Finset.mem_of_mem_erase hx) h1
              · rcases Finset.mem_insert.mp h1'' with rfl | hpt
                · exact absurd rfl (Finset.ne_of_mem_erase hx)
                · exact hpt
            · have hs := Finset.add_sum_erase T id h2; dsimp only [id] at hs; omega
          · left; left
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, hTsum, fun b hb => hTno b (Finset.mem_insert_of_mem hb)⟩
            rcases Finset.mem_insert.mp (hTsub hx) with rfl | h1''
            · exact absurd hx h1
            · rcases Finset.mem_insert.mp h1'' with rfl | hpt
              · exact absurd hx h2
              · exact hpt
      · rintro ((h0 | h1) | h2)
        · rcases Finset.mem_filter.mp h0 with ⟨hTp, hTsum, hTno⟩
          have hTt : T ⊆ pairSet t := Finset.mem_powerset.mp hTp
          refine ⟨Finset.Subset.trans hTt (Finset.union_subset_union (Finset.subset_insert _ _)
            (Finset.image_subset_image (Finset.subset_insert _ _))), hTsum, fun b hb hboth => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbt
          · exact ha_not (hTt hboth.1)
          · exact hTno b hbt hboth
        · dsimp only [A1] at h1
          split_ifs at h1 with ha_le
          · rcases Finset.mem_image.mp h1 with ⟨U, hU, rfl⟩
            rcases Finset.mem_filter.mp hU with ⟨hUp, hUsum, hUno⟩
            have hUt : U ⊆ pairSet t := Finset.mem_powerset.mp hUp
            have haU : a ∉ U := fun h => ha_not (hUt h)
            have h2aU : 2 * a ∉ U := fun h => h2a_not (hUt h)
            refine ⟨Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self a t))
              (Finset.Subset.trans hUt (Finset.union_subset_union (Finset.subset_insert _ _)
                (Finset.image_subset_image (Finset.subset_insert _ _)))),
              by rw [Finset.sum_insert haU, hUsum]; omega, fun b hb hboth => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbt
            · rcases Finset.mem_insert.mp hboth.2 with hEq | hmem
              · omega
              · exact h2aU hmem
            · have hb1 : b ∈ U := by
                rcases Finset.mem_insert.mp hboth.1 with rfl | hm
                · exact absurd hbt ha
                · exact hm
              have hb2 : 2 * b ∈ U := by
                rcases Finset.mem_insert.mp hboth.2 with hEq | hm
                · exact absurd (hEq ▸ haA) (not_inA_two_mul (htA b hbt))
                · exact hm
              exact hUno b hbt ⟨hb1, hb2⟩
          · simp at h1
        · dsimp only [A2] at h2
          split_ifs at h2 with h2a_le
          · rcases Finset.mem_image.mp h2 with ⟨U, hU, rfl⟩
            rcases Finset.mem_filter.mp hU with ⟨hUp, hUsum, hUno⟩
            have hUt : U ⊆ pairSet t := Finset.mem_powerset.mp hUp
            have haU : a ∉ U := fun h => ha_not (hUt h)
            have h2aU : 2 * a ∉ U := fun h => h2a_not (hUt h)
            refine ⟨Finset.insert_subset (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨a, Finset.mem_insert_self a t, rfl⟩))
              (Finset.Subset.trans hUt (Finset.union_subset_union (Finset.subset_insert _ _)
                (Finset.image_subset_image (Finset.subset_insert _ _)))),
              by rw [Finset.sum_insert h2aU, hUsum]; omega, fun b hb hboth => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbt
            · rcases Finset.mem_insert.mp hboth.1 with hEq | hmem
              · omega
              · exact haU hmem
            · have hb1 : b ∈ U := by
                rcases Finset.mem_insert.mp hboth.1 with hEq | hm
                · exact absurd (hEq ▸ htA b hbt) (not_inA_two_mul haA)
                · exact hm
              have hb2 : 2 * b ∈ U := by
                rcases Finset.mem_insert.mp hboth.2 with hEq | hm
                · have : b = a := by omega
                  exact absurd (this ▸ hbt) ha
                · exact hm
              exact hUno b hbt ⟨hb1, hb2⟩
          · simp at h2
    have hd01 : Disjoint A0 A1 := by
      dsimp only [A0, A1]; split_ifs
      · rw [Finset.disjoint_left]; intro T h0 h1
        rcases Finset.mem_image.mp h1 with ⟨U, _, rfl⟩
        exact ha_not (Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1 (Finset.mem_insert_self a U))
      · exact Finset.disjoint_empty_right _
    have hd02 : Disjoint A0 A2 := by
      dsimp only [A0, A2]; split_ifs
      · rw [Finset.disjoint_left]; intro T h0 h2
        rcases Finset.mem_image.mp h2 with ⟨U, _, rfl⟩
        exact h2a_not (Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1 (Finset.mem_insert_self (2 * a) U))
      · exact Finset.disjoint_empty_right _
    have hd12 : Disjoint A1 A2 := by
      dsimp only [A1, A2]; split_ifs
      · rw [Finset.disjoint_left]; intro T h1 h2
        rcases Finset.mem_image.mp h1 with ⟨U₁, hU₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨U₂, hU₂, hEq⟩
        have h2a_in : 2 * a ∈ insert a U₁ := hEq ▸ Finset.mem_insert_self (2 * a) U₂
        rcases Finset.mem_insert.mp h2a_in with hEq2 | hmem
        · omega
        · exact h2a_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 hmem)
      all_goals simp
    change (polyH t).coeff m + (if a ≤ m then (polyH t).coeff (m - a) else 0) +
        (if 2 * a ≤ m then (polyH t).coeff (m - 2 * a) else 0) = _
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01, ih htA m]
    congr 1; congr 1
    · dsimp only [A1]; split_ifs with ha_le
      · rw [Finset.card_image_of_injOn, ih htA (m - a)]
        intro U₁ hU₁ U₂ hU₂ hEq
        have h1 : a ∉ U₁ := fun h => ha_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
        have h2 : a ∉ U₂ := fun h => ha_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
        have := congrArg (fun s => s.erase a) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · simp
    · dsimp only [A2]; split_ifs with h2a_le
      · rw [Finset.card_image_of_injOn, ih htA (m - 2 * a)]
        intro U₁ hU₁ U₂ hU₂ hEq
        have h1 : 2 * a ∉ U₁ := fun h => h2a_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
        have h2 : 2 * a ∉ U₂ := fun h => h2a_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
        have := congrArg (fun s => s.erase (2 * a)) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · simp

lemma polyG1_coeff_eq_card_C1S {S : Finset ℕ} (hS : ∀ a ∈ S, inA a) (m : ℕ) :
    (polyG1 S).coeff m = #(C1S S m) := by
  classical
  unfold polyG1
  rw [coeff_finset_sum]
  let F : ℕ → Finset (Finset ℕ) := fun a =>
    if 3 * a ≤ m then (C0S (S.erase a) (m - 3 * a)).image (fun U => insert a (insert (2 * a) U)) else ∅
  have hterm : ∀ a ∈ S,
      (Polynomial.X ^ (3 * a) * ∏ b ∈ S.erase a, (1 + Polynomial.X ^ b + Polynomial.X ^ (2 * b))).coeff m =
      #(F a) := by
    intro a haS
    have haA : inA a := hS a haS
    have herA : ∀ b ∈ S.erase a, inA b := fun b hb => hS b (Finset.mem_of_mem_erase hb)
    have ⟨ha_not, h2a_not⟩ := pairSet_disj_of_inA herA haA (Finset.notMem_erase a S)
    rw [Polynomial.coeff_X_pow_mul']
    change (if 3 * a ≤ m then (polyH (S.erase a)).coeff (m - 3 * a) else 0) = #(F a)
    dsimp only [F]
    split_ifs with h3a
    · rw [polyH_coeff_eq_card_C0S _ herA, Finset.card_image_of_injOn]
      intro U₁ hU₁ U₂ hU₂ hEq
      have h1a : a ∉ U₁ := fun h => ha_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
      have h1b : 2 * a ∉ U₁ := fun h => h2a_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
      have h2a : a ∉ U₂ := fun h => ha_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
      have h2b : 2 * a ∉ U₂ := fun h => h2a_not (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
      have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero haA.1
      have hne : a ≠ 2 * a := by omega
      have := congrArg (fun s => (s.erase a).erase (2 * a)) hEq
      have h1a' : a ∉ insert (2 * a) U₁ := by simp [hne, h1a]
      have h2a' : a ∉ insert (2 * a) U₂ := by simp [hne, h2a]
      simpa [Finset.erase_insert h1a', Finset.erase_insert h2a',
             Finset.erase_insert h1b, Finset.erase_insert h2b] using this
    · simp
  rw [Finset.sum_congr rfl hterm]
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) F := by
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint (F a₁) (F a₂)
    dsimp only [F]
    split_ifs
    · rw [Finset.disjoint_left]
      intro T h1 h2
      rcases Finset.mem_image.mp h1 with ⟨U₁, hU₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨U₂, hU₂, hEq⟩
      have ha2_in : a₂ ∈ insert a₁ (insert (2 * a₁) U₁) := hEq ▸ Finset.mem_insert_self a₂ _
      have h2a2_in : 2 * a₂ ∈ insert a₁ (insert (2 * a₁) U₁) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self (2 * a₂) U₂)
      have ha2_U1 : a₂ ∈ U₁ := by
        rcases Finset.mem_insert.mp ha2_in with hEq1 | hm1
        · exact absurd hEq1.symm hne
        · rcases Finset.mem_insert.mp hm1 with hEq2 | hm2
          · exact absurd (hEq2 ▸ hS a₂ ha₂) (not_inA_two_mul (hS a₁ ha₁))
          · exact hm2
      have h2a2_U1 : 2 * a₂ ∈ U₁ := by
        rcases Finset.mem_insert.mp h2a2_in with hEq1 | hm1
        · exact absurd (hEq1 ▸ hS a₁ ha₁) (not_inA_two_mul (hS a₂ ha₂))
        · rcases Finset.mem_insert.mp hm1 with hEq2 | hm2
          · exact absurd (by omega : a₁ = a₂) hne
          · exact hm2
      exact (Finset.mem_filter.mp hU₁).2.2 a₂ (Finset.mem_erase.mpr ⟨hne.symm, ha₂⟩) ⟨ha2_U1, h2a2_U1⟩
    all_goals simp
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext T
  simp only [Finset.mem_biUnion, C1S, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨a, haS, hTF⟩
    dsimp only [F] at hTF
    split_ifs at hTF with h3a
    · rcases Finset.mem_image.mp hTF with ⟨U, hU, rfl⟩
      rcases Finset.mem_filter.mp hU with ⟨hUp, hUsum, hUno⟩
      have hUt : U ⊆ pairSet (S.erase a) := Finset.mem_powerset.mp hUp
      have haA : inA a := hS a haS
      have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero haA.1
      have ⟨ha_not, h2a_not⟩ := pairSet_disj_of_inA (fun b hb => hS b (Finset.mem_of_mem_erase hb)) haA (Finset.notMem_erase a S)
      have haU : a ∉ U := fun h => ha_not (hUt h)
      have h2aU : 2 * a ∉ U := fun h => h2a_not (hUt h)
      have hne : a ≠ 2 * a := by omega
      have hsub : insert a (insert (2 * a) U) ⊆ pairSet S := by
        refine Finset.insert_subset (Finset.mem_union_left _ haS)
          (Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haS, rfl⟩)) ?_)
        exact Finset.Subset.trans hUt (Finset.union_subset_union (Finset.erase_subset _ _)
          (Finset.image_subset_image (Finset.erase_subset _ _)))
      have hsum : ∑ x ∈ insert a (insert (2 * a) U), x = m := by
        rw [Finset.sum_insert (by simp [hne, haU]), Finset.sum_insert h2aU, hUsum]; omega
      refine ⟨hsub, hsum, a, ⟨haS, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
      rintro b ⟨hbS, hb1, hb2⟩
      by_contra hba
      have hb1' : b ∈ U := by
        rcases Finset.mem_insert.mp hb1 with rfl | hm1
        · exact absurd rfl hba
        · rcases Finset.mem_insert.mp hm1 with hEq | hm2
          · exact absurd (hEq ▸ hS b hbS) (not_inA_two_mul haA)
          · exact hm2
      have hb2' : 2 * b ∈ U := by
        rcases Finset.mem_insert.mp hb2 with hEq | hm1
        · exact absurd (hEq ▸ haA) (not_inA_two_mul (hS b hbS))
        · rcases Finset.mem_insert.mp hm1 with hEq | hm2
          · exact absurd (by omega : b = a) hba
          · exact hm2
      exact hUno b (Finset.mem_erase.mpr ⟨hba, hbS⟩) ⟨hb1', hb2'⟩
    · simp at hTF
  · rintro ⟨hTsub, hTsum, a, ⟨haS, ha1, ha2⟩, huniq⟩
    have haA : inA a := hS a haS
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero haA.1
    have hne : a ≠ 2 * a := by omega
    have h3a : 3 * a ≤ m := by
      have hpair : ({a, 2 * a} : Finset ℕ) ⊆ T := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hs := Finset.sum_le_sum_of_subset (f := id) hpair
      dsimp only [id] at hs
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hTsum] at hs; omega
    refine ⟨a, haS, ?_⟩
    dsimp only [F]; simp only [h3a, ↓reduceIte, Finset.mem_image, C0S, Finset.mem_filter, Finset.mem_powerset]
    let U := (T.erase a).erase (2 * a)
    refine ⟨U, ⟨fun x hx => ?_, ?_, fun b hb hboth => ?_⟩, ?_⟩
    · have hxT : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hxne1 : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hxne2 : x ≠ 2 * a := Finset.ne_of_mem_erase hx
      rcases Finset.mem_union.mp (hTsub hxT) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne1, h1⟩)
      · rcases Finset.mem_image.mp h2 with ⟨b, hbS, rfl⟩
        have hba : b ≠ a := fun h => hxne2 (by rw [h])
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hbS⟩, rfl⟩)
    · have hs1 := Finset.add_sum_erase T id ha1
      have ha2' : 2 * a ∈ T.erase a := Finset.mem_erase.mpr ⟨hne.symm, ha2⟩
      have hs2 := Finset.add_sum_erase (T.erase a) id ha2'
      dsimp only [id] at hs1 hs2; dsimp only [U]; omega
    · have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hb1 : b ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hboth.1)
      have hb2 : 2 * b ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hboth.2)
      exact hba (huniq b ⟨hbS, hb1, hb2⟩)
    · dsimp only [U]
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, ha2⟩), Finset.insert_erase ha1]

lemma polyH_add_polyG1_coeff_eq_G_le1 {m : ℕ} (hm : m ≤ 5200) :
    (polyH AN5200 + polyG1 AN5200).coeff m = #(G_le1 m) := by
  classical
  have hAN : ∀ a ∈ AN5200, inA a := fun a ha => (Finset.mem_filter.mp ha).2
  rw [Polynomial.coeff_add, polyH_coeff_eq_card_C0S AN5200 hAN m, polyG1_coeff_eq_card_C1S hAN m]
  have hdisj : Disjoint (C0S AN5200 m) (C1S AN5200 m) := by
    rw [Finset.disjoint_left]
    intro T h0 h1
    rcases (Finset.mem_filter.mp h1).2.2 with ⟨a, ⟨haAN, ha1, ha2⟩, _⟩
    exact (Finset.mem_filter.mp h0).2.2 a haAN ⟨ha1, ha2⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  let toPart : (T : Finset ℕ) → T ∈ C0S AN5200 m ∪ C1S AN5200 m → Nat.Partition m := fun T hT =>
    { parts := T.val
      parts_pos := by
        intro x hx
        have hTp : T ⊆ pairSet AN5200 := by
          rcases Finset.mem_union.mp hT with h0 | h1
          · exact Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1
          · exact Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
        rcases Finset.mem_union.mp (hTp hx) with h1 | h2
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1; omega
      parts_sum := by
        have hsum : ∑ x ∈ T, x = m := by
          rcases Finset.mem_union.mp hT with h0 | h1
          · exact (Finset.mem_filter.mp h0).2.1
          · exact (Finset.mem_filter.mp h1).2.1
        calc T.val.sum = (T.val.map id).sum := by rw [Multiset.map_id]
          _ = ∑ x ∈ T, x := rfl
          _ = m := hsum }
  refine Finset.card_bij toPart ?_ ?_ ?_
  · intro T hT
    rw [G_le1, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.nodup⟩, ?_⟩
    rcases Finset.mem_union.mp hT with h0 | h1
    · have hTsum := (Finset.mem_filter.mp h0).2.1
      have hTno := (Finset.mem_filter.mp h0).2.2
      have hemp : badPairs (toPart T hT) = ∅ := by
        ext a; simp only [badPairs, toPart, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨haT, haA, h2aT⟩
        have haT' : a ∈ T := Multiset.mem_toFinset.mp haT
        have h2aT' : 2 * a ∈ T := h2aT
        have ha_le : a ≤ m := by rw [← hTsum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) haT'
        have haAN : a ∈ AN5200 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero haA.1, le_trans ha_le hm⟩, haA⟩
        exact hTno a haAN ⟨haT', h2aT'⟩
      rw [hemp]; simp
    · have hTsum := (Finset.mem_filter.mp h1).2.1
      rcases (Finset.mem_filter.mp h1).2.2 with ⟨a₀, _, huniq⟩
      have hsub : badPairs (toPart T hT) ⊆ {a₀} := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haT, haA, h2aT⟩
        have haT' : a ∈ T := Multiset.mem_toFinset.mp haT
        have h2aT' : 2 * a ∈ T := h2aT
        have ha_le : a ≤ m := by rw [← hTsum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) haT'
        have haAN : a ∈ AN5200 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero haA.1, le_trans ha_le hm⟩, haA⟩
        exact Finset.mem_singleton.mpr (huniq a ⟨haAN, haT', h2aT'⟩)
      exact le_trans (Finset.card_le_card hsub) (by simp)
  · intro T₁ _ T₂ _ hEq
    exact Finset.val_injective (congrArg Nat.Partition.parts hEq)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpD, hbp⟩
    have hpnd : p.parts.Nodup := (Finset.mem_filter.mp hpD).2
    let T := p.parts.toFinset
    have hTval : T.val = p.parts := Multiset.dedup_eq_self.mpr hpnd
    have hTsum : ∑ x ∈ T, x = m := by
      calc ∑ x ∈ T, x = (T.val.map id).sum := rfl
        _ = T.val.sum := by rw [Multiset.map_id]
        _ = p.parts.sum := by rw [hTval]
        _ = m := p.parts_sum
    have hTsub : T ⊆ pairSet AN5200 := by
      intro x hx
      have hxp : x ∈ p.parts := Multiset.mem_toFinset.mp hx
      have hx_pos := p.parts_pos hxp
      have hx_le : x ≤ m := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hxp
      rcases eq_inA_or_two_mul_inA hx_pos with hxA | ⟨hev, hhalfA⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx_pos, le_trans hx_le hm⟩, hxA⟩)
      · have h2eq : 2 * (x / 2) = x := by rcases hev with ⟨k, rfl⟩; omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨x / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hhalfA⟩, h2eq⟩)
    refine ⟨T, ?_, Nat.Partition.ext hTval⟩
    by_cases h0 : ∀ a ∈ AN5200, ¬ (a ∈ T ∧ 2 * a ∈ T)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTsum, h0⟩)
    · push Not at h0
      rcases h0 with ⟨a₀, ha₀AN, ha₀1, ha₀2⟩
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hTsub, hTsum, a₀, ⟨ha₀AN, ha₀1, ha₀2⟩, ?_⟩)
      rintro b ⟨hbAN, hb1, hb2⟩
      have ha₀bp : a₀ ∈ badPairs p := Finset.mem_filter.mpr
        ⟨ha₀1, (Finset.mem_filter.mp ha₀AN).2, Multiset.mem_toFinset.mp ha₀2⟩
      have hbbp : b ∈ badPairs p := Finset.mem_filter.mpr
        ⟨hb1, (Finset.mem_filter.mp hbAN).2, Multiset.mem_toFinset.mp hb2⟩
      exact Finset.card_le_one.mp hbp b hbbp a₀ ha₀bp

/-! ### Part 3: Pentagonal Polynomial Identities in `Polynomial ℤ` -/

lemma poly_eq_of_unit_mul {N : ℕ} {P Q U : Polynomial ℤ}
    (hU0 : U.coeff 0 = 1) (h : ∀ k ≤ N, (P * U).coeff k = (Q * U).coeff k) :
    ∀ k ≤ N, P.coeff k = Q.coeff k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    have hdiff : ((P - Q) * U).coeff k = 0 := by
      rw [sub_mul, Polynomial.coeff_sub, h k hkN, sub_self]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P - Q).coeff i * U.coeff j),
        Finset.sum_range_succ, Nat.sub_self, hU0, mul_one] at hdiff
    have hprev : (∑ i ∈ Finset.range k, (P - Q).coeff i * U.coeff (k - i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [Polynomial.coeff_sub, ih i hik (by omega), sub_self, zero_mul]
    rw [hprev, zero_add, Polynomial.coeff_sub] at hdiff
    linarith

lemma poly_mul_congr_mod {N : ℕ} {P₁ P₂ Q₁ Q₂ : Polynomial ℤ}
    (hP : ∀ k ≤ N, P₁.coeff k = P₂.coeff k) (hQ : ∀ k ≤ N, Q₁.coeff k = Q₂.coeff k) :
    ∀ k ≤ N, (P₁ * Q₁).coeff k = (P₂ * Q₂).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P₁.coeff i * Q₁.coeff j),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P₂.coeff i * Q₂.coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [hP i (by omega), hQ (k - i) (by omega)]

/-- Truncated pentagonal polynomials `E_pos(s)` and `E_neg(s)` in `Polynomial ℕ`. -/
noncomputable def E_pos (s : ℕ) (M : ℕ) : Polynomial ℕ :=
  1 + ∑ j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 0),
    ((if s * (j * (3 * j - 1) / 2) ≤ 5200 then Polynomial.X ^ (s * (j * (3 * j - 1) / 2)) else 0) +
     (if s * (j * (3 * j + 1) / 2) ≤ 5200 then Polynomial.X ^ (s * (j * (3 * j + 1) / 2)) else 0))

noncomputable def E_neg (s : ℕ) (M : ℕ) : Polynomial ℕ :=
  ∑ j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 1),
    ((if s * (j * (3 * j - 1) / 2) ≤ 5200 then Polynomial.X ^ (s * (j * (3 * j - 1) / 2)) else 0) +
     (if s * (j * (3 * j + 1) / 2) ≤ 5200 then Polynomial.X ^ (s * (j * (3 * j + 1) / 2)) else 0))

lemma coeff_E_pos_le (s M k : ℕ) : (E_pos s M).coeff k ≤ 1 + 2 * M := by
  unfold E_pos
  rw [Polynomial.coeff_add, Polynomial.coeff_one, coeff_finset_sum]
  have h1 : (if k = 0 then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (∑ j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 0),
      ((if s * (j * (3 * j - 1) / 2) ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (s * (j * (3 * j - 1) / 2)) else 0) +
       (if s * (j * (3 * j + 1) / 2) ≤ 5200 then Polynomial.X ^ (s * (j * (3 * j + 1) / 2)) else 0)).coeff k) ≤ 2 * M := by
    calc _ ≤ ∑ _j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 0), 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Polynomial.coeff_add]
          have hite : ∀ e : ℕ, (if e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ e else 0).coeff k ≤ 1 := fun e => by
            split_ifs
            · rw [Polynomial.coeff_X_pow]; split_ifs <;> omega
            · simp
          exact Nat.add_le_add (hite _) (hite _)
      _ = #((Finset.Icc 1 M).filter (fun j => j % 2 = 0)) * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #(Finset.Icc 1 M) * 2 := Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
      _ = M * 2 := by simp
      _ = 2 * M := mul_comm _ _
  omega

lemma coeff_E_neg_le (s M k : ℕ) : (E_neg s M).coeff k ≤ 2 * M := by
  unfold E_neg
  rw [coeff_finset_sum]
  calc _ ≤ ∑ _j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 1), 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Polynomial.coeff_add]
        have hite : ∀ e : ℕ, (if e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ e else 0).coeff k ≤ 1 := fun e => by
          split_ifs
          · rw [Polynomial.coeff_X_pow]; split_ifs <;> omega
          · simp
        exact Nat.add_le_add (hite _) (hite _)
    _ = #((Finset.Icc 1 M).filter (fun j => j % 2 = 1)) * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ #(Finset.Icc 1 M) * 2 := Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
    _ = M * 2 := by simp
    _ = 2 * M := mul_comm _ _

lemma sum_E_pos_le (s M : ℕ) : (∑ k ∈ Finset.range 5201, (E_pos s M).coeff k) ≤ 1 + 2 * M := by
  unfold E_pos
  simp_rw [Polynomial.coeff_add, Polynomial.coeff_one, coeff_finset_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h1 : (∑ k ∈ Finset.range 5201, if k = 0 then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp
  rw [h1]
  have h2 : (∑ j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 0),
      ∑ k ∈ Finset.range 5201,
        ((if s * (j * (3 * j - 1) / 2) ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (s * (j * (3 * j - 1) / 2)) else 0) +
         (if s * (j * (3 * j + 1) / 2) ≤ 5200 then Polynomial.X ^ (s * (j * (3 * j + 1) / 2)) else 0)).coeff k) ≤ 2 * M := by
    calc _ ≤ ∑ _j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 0), 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp_rw [Polynomial.coeff_add]
          rw [Finset.sum_add_distrib]
          have hterm : ∀ e : ℕ, (∑ k ∈ Finset.range 5201,
              (if e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ e else 0).coeff k) ≤ 1 := by
            intro e
            split_ifs with he
            · simp_rw [Polynomial.coeff_X_pow]
              rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
            · simp
          exact Nat.add_le_add (hterm _) (hterm _)
      _ = #((Finset.Icc 1 M).filter (fun j => j % 2 = 0)) * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #(Finset.Icc 1 M) * 2 := Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
      _ = 2 * M := by simp [mul_comm]
  omega

lemma sum_E_neg_le (s M : ℕ) : (∑ k ∈ Finset.range 5201, (E_neg s M).coeff k) ≤ 2 * M := by
  unfold E_neg
  simp_rw [coeff_finset_sum]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _j ∈ (Finset.Icc 1 M).filter (fun j => j % 2 = 1), 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp_rw [Polynomial.coeff_add]
        rw [Finset.sum_add_distrib]
        have hterm : ∀ e : ℕ, (∑ k ∈ Finset.range 5201,
            (if e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ e else 0).coeff k) ≤ 1 := by
          intro e
          split_ifs with he
          · simp_rw [Polynomial.coeff_X_pow]
            rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
          · simp
        exact Nat.add_le_add (hterm _) (hterm _)
    _ = #((Finset.Icc 1 M).filter (fun j => j % 2 = 1)) * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ #(Finset.Icc 1 M) * 2 := Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
    _ = 2 * M := by simp [mul_comm]

lemma pentagonal_nat (j : ℕ) :
    pentagonal (j : ℤ) = j * (3 * j - 1) / 2 ∧
    pentagonal (-(j : ℤ)) = j * (3 * j + 1) / 2 := by
  constructor
  · rw [pentagonal_def]
    cases j with
    | zero => simp
    | succ j' =>
      have hsub : ((3 * (j' + 1) - 1 : ℕ) : ℤ) = 3 * ((j' + 1 : ℕ) : ℤ) - 1 := by omega
      have h1 : ((j' + 1 : ℕ) : ℤ) * (3 * ((j' + 1 : ℕ) : ℤ) - 1) =
          (((j' + 1) * (3 * (j' + 1) - 1) : ℕ) : ℤ) := by rw [Nat.cast_mul, hsub]
      rw [h1, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← Int.natCast_ediv, Int.toNat_natCast]
  · rw [pentagonal_def]
    have h1 : -(j : ℤ) * (3 * -(j : ℤ) - 1) = ((j * (3 * j + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h1, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← Int.natCast_ediv, Int.toNat_natCast]

/-- Abstract helper so Lean never unfolds `Finset.range 5200` or `Finset.Icc 1 60`. -/
private lemma prod_one_sub_coeff_eq_pentagonal {N m : ℕ} (hm : m ≤ N) :
    (∏ k ∈ Finset.Icc 1 N, (1 - (Polynomial.X : Polynomial ℤ) ^ k)).coeff m =
    (PowerSeries.pentagonalSeries ℤ).coeff m := by
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ m
  rcases Filter.eventually_atTop.mp hev with ⟨s₀, hs₀⟩
  let s := s₀ ∪ Finset.range N
  have hs_ge : s₀ ≤ s := Finset.subset_union_left
  have hprod_ps := hs₀ s hs_ge
  have hdrop : (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))).coeff m =
      (∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))).coeff m := by
    have hs_split : s = Finset.range N ∪ (s \ Finset.range N) := by
      ext i; simp only [s, Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hs_split, Finset.prod_union Finset.disjoint_sdiff]
    have hmul_hi : ∀ t : Finset ℕ, (∀ i ∈ t, N ≤ i) →
        ∀ (F : PowerSeries ℤ), (F * ∏ i ∈ t, (1 - PowerSeries.X ^ (i + 1))).coeff m = F.coeff m := by
      classical
      intro t
      induction t using Finset.induction with
      | empty => intro _ F; simp
      | @insert a u hau ih =>
        intro ht F
        have ha : N ≤ a := ht a (Finset.mem_insert_self a u)
        rw [Finset.prod_insert hau, ← mul_assoc, ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))]
        rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
        have hlt : ¬ a + 1 ≤ m := by omega
        simp [hlt]
    exact hmul_hi (s \ Finset.range N) (fun i hi => by
      have := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_range] at this; omega) _
  have hpoly_to_ps : (∏ k ∈ Finset.Icc 1 N, (1 - (Polynomial.X : Polynomial ℤ) ^ k)).coeff m =
      (∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))).coeff m := by
    have hcoe : ((∏ k ∈ Finset.Icc 1 N, (1 - (Polynomial.X : Polynomial ℤ) ^ k) : Polynomial ℤ) : PowerSeries ℤ) =
        ∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) := by
      change Polynomial.coeToPowerSeries.ringHom (∏ k ∈ Finset.Icc 1 N, (1 - (Polynomial.X : Polynomial ℤ) ^ k)) = _
      rw [map_prod Polynomial.coeToPowerSeries.ringHom]
      refine Finset.prod_nbij (fun k => k - 1)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h => by
          dsimp only at h
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by simp⟩)
        (fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have : k - 1 + 1 = k := by omega
          rw [this]; simp [Polynomial.coeToPowerSeries.ringHom_apply])
    rw [← hcoe, Polynomial.coeff_coe]
  rw [hpoly_to_ps, ← hdrop, hprod_ps]

private lemma E_sub_coeff_eval (M m : ℕ) (hm : m ≤ 5200) :
    (((E_pos 1 M).coeff m : ℕ) : ℤ) - (((E_neg 1 M).coeff m : ℕ) : ℤ) =
    (if m = 0 then (1 : ℤ) else 0) +
    ∑ j ∈ Finset.Icc 1 M,
      ((-1 : ℤ) ^ j) * ((if j * (3 * j - 1) / 2 = m then 1 else 0) +
                        (if j * (3 * j + 1) / 2 = m then 1 else 0)) := by
  unfold E_pos E_neg
  simp only [one_mul, Polynomial.coeff_add, Polynomial.coeff_one, coeff_finset_sum,
    Nat.cast_add, Nat.cast_sum]
  have hite0 : (((if m = 0 then (1 : ℕ) else 0) : ℕ) : ℤ) = if m = 0 then 1 else 0 := by
    split_ifs <;> rfl
  rw [hite0, add_sub_assoc]
  congr 1
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun j => j % 2 = 0)
    (fun j => ((-1 : ℤ) ^ j) * ((if j * (3 * j - 1) / 2 = m then 1 else 0) +
                                (if j * (3 * j + 1) / 2 = m then 1 else 0)))).symm
  rw [hpart, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have hcoeff_ite : ∀ e : ℕ,
      (((if e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ e else 0).coeff m : ℕ) : ℤ) =
      if e = m then 1 else 0 := by
    intro e
    split_ifs with h1 h2
    · simp [Polynomial.coeff_X_pow, h2]
    · simp [Polynomial.coeff_X_pow, Ne.symm h2]
    · omega
    · simp
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hev : j % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hneg1 : (-1 : ℤ) ^ j = 1 := Even.neg_one_pow ⟨j / 2, by omega⟩
    rw [hneg1, one_mul, hcoeff_ite, hcoeff_ite]
  · have hfilt : (Finset.Icc 1 M).filter (fun j => ¬ j % 2 = 0) =
        (Finset.Icc 1 M).filter (fun j => j % 2 = 1) := by
      ext j; simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hodd : j % 2 = 1 := (Finset.mem_filter.mp hj).2
    have hneg1 : (-1 : ℤ) ^ j = -1 := Odd.neg_one_pow ⟨j / 2, by omega⟩
    rw [hneg1, hcoeff_ite, hcoeff_ite]; ring

/-- From Mathlib's Pentagonal Number Theorem for `PowerSeries ℤ`:
`∏_{k=1}^{5200} (1 - X^k)` agrees with `E_pos 1 60 - E_neg 1 60` on all degrees `≤ 5200`. -/
lemma prod_one_sub_coeff_eq_E1 {m : ℕ} (hm : m ≤ 5200) :
    (∏ k ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ k)).coeff m =
    ((E_pos 1 60).map (Nat.castRingHom ℤ) - (E_neg 1 60).map (Nat.castRingHom ℤ)).coeff m := by
  have hnegPow : ∀ j : ℕ, ((j : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ j := fun j => by
    induction j with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, ih, pow_succ]; ring
  have hp0 : pentagonal 0 = 0 := by simpa using (pentagonal_nat 0).1
  rw [prod_one_sub_coeff_eq_pentagonal hm]
  rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map]
  change _ = (((E_pos 1 60).coeff m : ℕ) : ℤ) - (((E_neg 1 60).coeff m : ℕ) : ℤ)
  rw [E_sub_coeff_eval 60 m hm]
  by_cases hmem : m ∈ Set.range pentagonal
  · rcases hmem with ⟨k, rfl⟩
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    have h0_iff : pentagonal k = 0 ↔ k = 0 := by
      rw [← pentagonal_injective.eq_iff, hp0]
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · set j := (-k).toNat
      have hk_eq : k = -(j : ℤ) := by dsimp only [j]; omega
      have hj1 : 1 ≤ j := by dsimp only [j]; omega
      have hj60 : j ≤ 60 := by
        by_contra hgt
        have hlt : pentagonal (-(61 : ℤ)) ≤ pentagonal (-(j : ℤ)) :=
          pentagonal_strictAntiOn.antitoneOn (show -(j : ℤ) ≤ 0 by omega) (show -(61 : ℤ) ≤ 0 by omega) (by omega)
        have h61_val : pentagonal (-(61 : ℤ)) = 5612 := (pentagonal_nat 61).2
        rw [← hk_eq] at hlt; omega
      have hp_eq : pentagonal k = j * (3 * j + 1) / 2 := by rw [hk_eq]; exact (pentagonal_nat j).2
      have hne0 : pentagonal k ≠ 0 := fun h => by have := h0_iff.mp h; omega
      simp only [hne0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single j]
      · have hne1 : j * (3 * j - 1) / 2 ≠ pentagonal k := by
          rw [← (pentagonal_nat j).1]
          intro h; have := pentagonal_injective h; omega
        simp only [hne1, ↓reduceIte, zero_add]
        simp only [hp_eq.symm, ↓reduceIte, mul_one, hk_eq, Int.negOnePow_neg]
        exact (hnegPow j).symm
      · intro b hb hbj
        have hne1 : b * (3 * b - 1) / 2 ≠ pentagonal k := by
          rw [← (pentagonal_nat b).1]
          intro h; have := pentagonal_injective h; omega
        have hne2 : b * (3 * b + 1) / 2 ≠ pentagonal k := by
          rw [← (pentagonal_nat b).2]
          intro h; have := pentagonal_injective h; omega
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hj1, hj60⟩) h
    · simp only [hp0, ↓reduceIte]
      have hzero : (∑ j ∈ Finset.Icc 1 60, (-1 : ℤ) ^ j *
          ((if j * (3 * j - 1) / 2 = 0 then 1 else 0) + (if j * (3 * j + 1) / 2 = 0 then 1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have h1 : j * (3 * j - 1) / 2 ≠ 0 := by
          have ha : 2 ≤ 3 * j - 1 := by omega
          have : 2 ≤ j * (3 * j - 1) := by nlinarith
          omega
        have h2 : j * (3 * j + 1) / 2 ≠ 0 := by
          have : 2 ≤ j * (3 * j + 1) := by nlinarith
          omega
        simp [h1, h2]
      rw [hzero, add_zero]; rfl
    · set j := k.toNat
      have hk_eq : k = (j : ℤ) := by dsimp only [j]; omega
      have hj1 : 1 ≤ j := by dsimp only [j]; omega
      have hj60 : j ≤ 60 := by
        by_contra hgt
        have h61 : (61 : ℤ) ≤ j := by omega
        have hlt : pentagonal (61 : ℤ) ≤ pentagonal (j : ℤ) :=
          pentagonal_strictMonoOn.monotoneOn (show (0 : ℤ) ≤ 61 by omega) (show (0 : ℤ) ≤ j by omega) h61
        have h61_val : pentagonal (61 : ℤ) = 5551 := (pentagonal_nat 61).1
        rw [← hk_eq] at hlt; omega
      have hp_eq : pentagonal k = j * (3 * j - 1) / 2 := by rw [hk_eq]; exact (pentagonal_nat j).1
      have hne0 : pentagonal k ≠ 0 := fun h => by have := h0_iff.mp h; omega
      simp only [hne0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single j]
      · have hne2 : j * (3 * j + 1) / 2 ≠ pentagonal k := by
          rw [← (pentagonal_nat j).2]
          intro h; have := pentagonal_injective h; omega
        simp only [hne2, ↓reduceIte, add_zero]
        simp only [hp_eq.symm, ↓reduceIte, mul_one, hk_eq]
        exact (hnegPow j).symm
      · intro b hb hbj
        have hne1 : b * (3 * b - 1) / 2 ≠ pentagonal k := by
          rw [← (pentagonal_nat b).1]
          intro h; have := pentagonal_injective h; omega
        have hne2 : b * (3 * b + 1) / 2 ≠ pentagonal k := by
          rw [← (pentagonal_nat b).2]
          intro h; have := pentagonal_injective h; omega
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hj1, hj60⟩) h
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hmem]
    have hm0 : m ≠ 0 := fun h => hmem ⟨0, by rw [h, hp0]⟩
    simp only [hm0, ↓reduceIte, zero_add]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : j * (3 * j - 1) / 2 ≠ m := fun h => hmem ⟨(j : ℤ), by rw [(pentagonal_nat j).1, h]⟩
    have h2 : j * (3 * j + 1) / 2 ≠ m := fun h => hmem ⟨-(j : ℤ), by rw [(pentagonal_nat j).2, h]⟩
    simp [h1, h2]

private lemma stretch2_E_pos_eq (M₁ M₂ k : ℕ) (hM : M₂ ≤ M₁) (hk : k ≤ 5200)
    (hbig : ∀ j, M₂ < j → 5200 < 2 * (j * (3 * j - 1) / 2) ∧ 5200 < 2 * (j * (3 * j + 1) / 2)) :
    (stretchPoly 2 (E_pos 1 M₁)).coeff k = (E_pos 2 M₂).coeff k := by
  unfold E_pos
  rw [stretchPoly_add, stretchPoly_one]
  have hsp_sum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℕ),
      stretchPoly 2 (∑ j ∈ S, f j) = ∑ j ∈ S, stretchPoly 2 (f j) := by
    intro S f
    classical
    induction S using Finset.induction with
    | empty => simp [stretchPoly]
    | insert a t ha ih => rw [Finset.sum_insert ha, stretchPoly_add, ih, Finset.sum_insert ha]
  rw [hsp_sum, Polynomial.coeff_add, Polynomial.coeff_add, coeff_finset_sum, coeff_finset_sum]
  congr 1
  rw [← Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hM))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [stretchPoly_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have hstep : ∀ e : ℕ,
        (stretchPoly 2 (if 1 * e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (1 * e) else 0)).coeff k =
        (if 2 * e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (2 * e) else 0).coeff k := by
      intro e
      simp only [one_mul]
      by_cases h2e : 2 * e ≤ 5200
      · have he : e ≤ 5200 := by omega
        simp only [he, h2e, ↓reduceIte, stretchPoly_X_pow]
      · simp only [h2e, ↓reduceIte, Polynomial.coeff_zero]
        split_ifs with he
        · rw [stretchPoly_X_pow, Polynomial.coeff_X_pow]; simp only [show ¬ k = 2 * e by omega, ↓reduceIte]
        · simp [stretchPoly]
    rw [hstep, hstep]
  · intro j hj hnot
    have hj_gt : M₂ < j := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have h2 := (Finset.mem_filter.mp hj).2
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, h2⟩)
    obtain ⟨hbig1, hbig2⟩ := hbig j hj_gt
    rw [stretchPoly_add, Polynomial.coeff_add]
    have hz : ∀ e : ℕ, 5200 < 2 * e →
        (stretchPoly 2 (if 1 * e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (1 * e) else 0)).coeff k = 0 := by
      intro e he
      split_ifs
      · rw [one_mul, stretchPoly_X_pow, Polynomial.coeff_X_pow]; simp only [show ¬ k = 2 * e by omega, ↓reduceIte]
      · simp [stretchPoly]
    rw [hz _ hbig1, hz _ hbig2, add_zero]

private lemma stretch2_E_neg_eq (M₁ M₂ k : ℕ) (hM : M₂ ≤ M₁) (hk : k ≤ 5200)
    (hbig : ∀ j, M₂ < j → 5200 < 2 * (j * (3 * j - 1) / 2) ∧ 5200 < 2 * (j * (3 * j + 1) / 2)) :
    (stretchPoly 2 (E_neg 1 M₁)).coeff k = (E_neg 2 M₂).coeff k := by
  unfold E_neg
  have hsp_sum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℕ),
      stretchPoly 2 (∑ j ∈ S, f j) = ∑ j ∈ S, stretchPoly 2 (f j) := by
    intro S f
    classical
    induction S using Finset.induction with
    | empty => simp [stretchPoly]
    | insert a t ha ih => rw [Finset.sum_insert ha, stretchPoly_add, ih, Finset.sum_insert ha]
  rw [hsp_sum, coeff_finset_sum, coeff_finset_sum]
  rw [← Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hM))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [stretchPoly_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have hstep : ∀ e : ℕ,
        (stretchPoly 2 (if 1 * e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (1 * e) else 0)).coeff k =
        (if 2 * e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (2 * e) else 0).coeff k := by
      intro e
      simp only [one_mul]
      by_cases h2e : 2 * e ≤ 5200
      · have he : e ≤ 5200 := by omega
        simp only [he, h2e, ↓reduceIte, stretchPoly_X_pow]
      · simp only [h2e, ↓reduceIte, Polynomial.coeff_zero]
        split_ifs with he
        · rw [stretchPoly_X_pow, Polynomial.coeff_X_pow]; simp only [show ¬ k = 2 * e by omega, ↓reduceIte]
        · simp [stretchPoly]
    rw [hstep, hstep]
  · intro j hj hnot
    have hj_gt : M₂ < j := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have h2 := (Finset.mem_filter.mp hj).2
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, h2⟩)
    obtain ⟨hbig1, hbig2⟩ := hbig j hj_gt
    rw [stretchPoly_add, Polynomial.coeff_add]
    have hz : ∀ e : ℕ, 5200 < 2 * e →
        (stretchPoly 2 (if 1 * e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ (1 * e) else 0)).coeff k = 0 := by
      intro e he
      split_ifs
      · rw [one_mul, stretchPoly_X_pow, Polynomial.coeff_X_pow]; simp only [show ¬ k = 2 * e by omega, ↓reduceIte]
      · simp [stretchPoly]
    rw [hz _ hbig1, hz _ hbig2, add_zero]

lemma prod_one_sub_two_coeff_eq_E2 {m : ℕ} (hm : m ≤ 5200) :
    (∏ k ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * k))).coeff m =
    ((E_pos 2 43).map (Nat.castRingHom ℤ) - (E_neg 2 43).map (Nat.castRingHom ℤ)).coeff m := by
  have hstr : (∏ k ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * k))) =
      stretchPoly 2 (∏ k ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ k)) := by
    rw [stretchPoly_prod]
    refine Finset.prod_congr rfl fun k _ => by rw [stretchPoly_sub, stretchPoly_one, stretchPoly_X_pow]
  rw [hstr, stretchPoly_coeff (by omega : 1 ≤ 2)]
  have hbig : ∀ j, 43 < j → 5200 < 2 * (j * (3 * j - 1) / 2) ∧ 5200 < 2 * (j * (3 * j + 1) / 2) := fun j hj => by
    constructor
    · have ha : 131 ≤ 3 * j - 1 := by omega
      have : 5764 ≤ j * (3 * j - 1) := by nlinarith
      omega
    · have : 5852 ≤ j * (3 * j + 1) := by nlinarith
      omega
  have hE2_eq : ∀ (k : ℕ), k ≤ 5200 →
      (stretchPoly 2 ((E_pos 1 60).map (Nat.castRingHom ℤ) - (E_neg 1 60).map (Nat.castRingHom ℤ))).coeff k =
      ((E_pos 2 43).map (Nat.castRingHom ℤ) - (E_neg 2 43).map (Nat.castRingHom ℤ)).coeff k := by
    intro k hk
    have hmap_str : ∀ P : Polynomial ℕ,
        stretchPoly 2 (P.map (Nat.castRingHom ℤ)) = (stretchPoly 2 P).map (Nat.castRingHom ℤ) := by
      intro P; unfold stretchPoly
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [stretchPoly_sub, hmap_str, hmap_str, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    change (((stretchPoly 2 (E_pos 1 60)).coeff k : ℕ) : ℤ) - (((stretchPoly 2 (E_neg 1 60)).coeff k : ℕ) : ℤ) =
        (((E_pos 2 43).coeff k : ℕ) : ℤ) - (((E_neg 2 43).coeff k : ℕ) : ℤ)
    rw [stretch2_E_pos_eq 60 43 k (by omega) hk hbig, stretch2_E_neg_eq 60 43 k (by omega) hk hbig]
  rw [← hE2_eq m hm, stretchPoly_coeff (by omega : 1 ≤ 2)]
  split_ifs with hdvd
  · exact prod_one_sub_coeff_eq_E1 (by omega)
  · rfl

/-! ### Part 4: Computational Certificates (`q400`, `r400`, `h400`, `g1_400`, `g400`) -/

def sumPow2Tree (B s : ℕ) (isEven : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if hi < lo then 0
    else if lo == hi then
      if (lo % 2 == 0) == isEven then
        let p1 := s * (lo * (3 * lo - 1) / 2)
        let p2 := s * (lo * (3 * lo + 1) / 2)
        (if p1 ≤ N5200 then pow2Fast 4 (p1 * B) else 0) +
        (if p2 ≤ N5200 then pow2Fast 4 (p2 * B) else 0)
      else 0
    else
      let mid := (lo + hi) / 2
      sumPow2Tree B s isEven fuel lo mid + sumPow2Tree B s isEven fuel (mid + 1) hi

lemma sumPow2Tree_eq (s : ℕ) (isEven : Bool) :
    ∀ fuel lo hi : ℕ, 1 ≤ fuel → hi - lo < 2 ^ (fuel - 1) →
      sumPow2Tree B400 s isEven fuel lo hi =
      ∑ j ∈ (Finset.Icc lo hi).filter (fun j => (j % 2 == 0) = isEven),
        ((if s * (j * (3 * j - 1) / 2) ≤ 5200 then 2 ^ (s * (j * (3 * j - 1) / 2) * 400) else 0) +
         (if s * (j * (3 * j + 1) / 2) ≤ 5200 then 2 ^ (s * (j * (3 * j + 1) / 2) * 400) else 0))
  | 0, _, _, hf, _ => by omega
  | fuel + 1, lo, hi, _, hlt => by
    unfold sumPow2Tree
    by_cases h1 : hi < lo
    · simp only [h1, ↓reduceIte]
      have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : lo = hi
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, Finset.Icc_self]
        by_cases hp : ((lo % 2 == 0) == isEven) = true
        · have hp' : (lo % 2 == 0) = isEven := beq_iff_eq.mp hp
          rw [hp]
          simp only [↓reduceIte, Finset.filter_singleton, hp', Finset.sum_singleton]
          dsimp only [N5200, B400]
          refine congrArg₂ (fun x y : ℕ => x + y) ?_ ?_
          · by_cases hle : s * (lo * (3 * lo - 1) / 2) ≤ 5200
            · simp only [hle, ↓reduceIte]; exact pow2Fast4_eq (by omega)
            · simp only [hle, ↓reduceIte]
          · by_cases hle : s * (lo * (3 * lo + 1) / 2) ≤ 5200
            · simp only [hle, ↓reduceIte]; exact pow2Fast4_eq (by omega)
            · simp only [hle, ↓reduceIte]
        · have hp' : (lo % 2 == 0) ≠ isEven := fun h => hp (beq_iff_eq.mpr h)
          simp [hp, Finset.filter_singleton, hp']
      · have h2b : (lo == hi) = false := beq_false_of_ne h2
        simp only [h2b, Bool.false_eq_true, ↓reduceIte]
        have hlt_lo : lo < hi := by omega
        cases fuel with
        | zero => simp at hlt; omega
        | succ fuel' =>
          simp only [Nat.add_sub_cancel] at hlt
          set mid := (lo + hi) / 2
          have h1' : mid - lo < 2 ^ fuel' := by rw [pow_succ] at hlt; omega
          have h2' : hi - (mid + 1) < 2 ^ fuel' := by rw [pow_succ] at hlt; omega
          rw [sumPow2Tree_eq s isEven (fuel' + 1) lo mid (by omega) (by simpa using h1'),
              sumPow2Tree_eq s isEven (fuel' + 1) (mid + 1) hi (by omega) (by simpa using h2')]
          have hsplit : Finset.Icc lo hi = Finset.Icc lo mid ∪ Finset.Icc (mid + 1) hi := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc lo mid) (Finset.Icc (mid + 1) hi) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
          rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]

def e1p : ℕ := 1 + sumPow2Tree B400 1 true 7 1 60
def e1n : ℕ := sumPow2Tree B400 1 false 7 1 60
def e2p : ℕ := 1 + sumPow2Tree B400 2 true 7 1 43
def e2n : ℕ := sumPow2Tree B400 2 false 7 1 43

lemma e_pack_eq (s M : ℕ) (hM : M ≤ 60) :
    1 + sumPow2Tree B400 s true 7 1 M = packPoly 400 5200 (E_pos s M) ∧
    sumPow2Tree B400 s false 7 1 M = packPoly 400 5200 (E_neg s M) := by
  have hpack_ite : ∀ e : ℕ,
      packPoly 400 5200 (if e ≤ 5200 then (Polynomial.X : Polynomial ℕ) ^ e else 0) =
      if e ≤ 5200 then 2 ^ (e * 400) else 0 := by
    intro e
    split_ifs with he
    · unfold packPoly
      simp_rw [Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · unfold packPoly; simp
  have hpack_sum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℕ),
      packPoly 400 5200 (∑ j ∈ S, f j) = ∑ j ∈ S, packPoly 400 5200 (f j) := by
    classical
    intro S f
    induction S using Finset.induction with
    | empty => unfold packPoly; simp
    | insert a t ha ih => rw [Finset.sum_insert ha, packPoly_add, ih, Finset.sum_insert ha]
  have hpack_one : packPoly 400 5200 1 = 1 := by
    unfold packPoly
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [Polynomial.coeff_one, hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have h64 : M - 1 < 2 ^ (7 - 1) := by
    have : 2 ^ (7 - 1) = 64 := by norm_num
    omega
  constructor
  · rw [sumPow2Tree_eq s true 7 1 M (by omega) h64]
    unfold E_pos
    rw [packPoly_add, hpack_one, hpack_sum]
    refine congrArg (1 + ·) ?_
    refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, beq_iff_eq]) fun j _ => ?_
    rw [packPoly_add, hpack_ite, hpack_ite]
  · rw [sumPow2Tree_eq s false 7 1 M (by omega) h64]
    unfold E_neg
    rw [hpack_sum]
    have hfilt : (Finset.Icc 1 M).filter (fun j => (j % 2 == 0) = false) =
        (Finset.Icc 1 M).filter (fun j => j % 2 = 1) := by
      ext j
      simp only [Finset.mem_filter, beq_eq_false_iff_ne, ne_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    refine Finset.sum_congr hfilt fun j _ => ?_
    rw [packPoly_add, hpack_ite, hpack_ite]

lemma e1p_eq : e1p = packPoly 400 5200 (E_pos 1 60) := (e_pack_eq 1 60 le_rfl).1
lemma e1n_eq : e1n = packPoly 400 5200 (E_neg 1 60) := (e_pack_eq 1 60 le_rfl).2
lemma e2p_eq : e2p = packPoly 400 5200 (E_pos 2 43) := (e_pack_eq 2 43 (by omega)).1
lemma e2n_eq : e2n = packPoly 400 5200 (E_neg 2 43) := (e_pack_eq 2 43 (by omega)).2

/-- Untrusted Newton-inversion oracle for `P(X) = 1 / E(X) mod X^{5201}` (no proof needed!). -/
def nStep (len ap an x : ℕ) : ℕ :=
  let cap := pow2Fast 4 (len * B400)
  let ap_t := ap % cap
  let an_t := an % cap
  ((2 * x + (x * ((an_t * x) % cap)) % cap) % cap) - ((x * ((ap_t * x) % cap)) % cap)

def p6 : ℕ :=
  ((((((1 + 1 * pow2Fast 4 (1 * B400)) + (2 * pow2Fast 4 (2 * B400) + 3 * pow2Fast 4 (3 * B400))) + ((5 * pow2Fast 4 (4 * B400) + 7 * pow2Fast 4 (5 * B400)) + (11 * pow2Fast 4 (6 * B400) + 15 * pow2Fast 4 (7 * B400)))) + (((22 * pow2Fast 4 (8 * B400) + 30 * pow2Fast 4 (9 * B400)) + (42 * pow2Fast 4 (10 * B400) + 56 * pow2Fast 4 (11 * B400))) + ((77 * pow2Fast 4 (12 * B400) + 101 * pow2Fast 4 (13 * B400)) + (135 * pow2Fast 4 (14 * B400) + 176 * pow2Fast 4 (15 * B400))))) + ((((231 * pow2Fast 4 (16 * B400) + 297 * pow2Fast 4 (17 * B400)) + (385 * pow2Fast 4 (18 * B400) + 490 * pow2Fast 4 (19 * B400))) + ((627 * pow2Fast 4 (20 * B400) + 792 * pow2Fast 4 (21 * B400)) + (1002 * pow2Fast 4 (22 * B400) + 1255 * pow2Fast 4 (23 * B400)))) + (((1575 * pow2Fast 4 (24 * B400) + 1958 * pow2Fast 4 (25 * B400)) + (2436 * pow2Fast 4 (26 * B400) + 3010 * pow2Fast 4 (27 * B400))) + ((3718 * pow2Fast 4 (28 * B400) + 4565 * pow2Fast 4 (29 * B400)) + (5604 * pow2Fast 4 (30 * B400) + 6842 * pow2Fast 4 (31 * B400)))))) + (((((8349 * pow2Fast 4 (32 * B400) + 10143 * pow2Fast 4 (33 * B400)) + (12310 * pow2Fast 4 (34 * B400) + 14883 * pow2Fast 4 (35 * B400))) + ((17977 * pow2Fast 4 (36 * B400) + 21637 * pow2Fast 4 (37 * B400)) + (26015 * pow2Fast 4 (38 * B400) + 31185 * pow2Fast 4 (39 * B400)))) + (((37338 * pow2Fast 4 (40 * B400) + 44583 * pow2Fast 4 (41 * B400)) + (53174 * pow2Fast 4 (42 * B400) + 63261 * pow2Fast 4 (43 * B400))) + ((75175 * pow2Fast 4 (44 * B400) + 89134 * pow2Fast 4 (45 * B400)) + (105558 * pow2Fast 4 (46 * B400) + 124754 * pow2Fast 4 (47 * B400))))) + ((((147273 * pow2Fast 4 (48 * B400) + 173525 * pow2Fast 4 (49 * B400)) + (204226 * pow2Fast 4 (50 * B400) + 239943 * pow2Fast 4 (51 * B400))) + ((281589 * pow2Fast 4 (52 * B400) + 329931 * pow2Fast 4 (53 * B400)) + (386155 * pow2Fast 4 (54 * B400) + 451276 * pow2Fast 4 (55 * B400)))) + (((526823 * pow2Fast 4 (56 * B400) + 614154 * pow2Fast 4 (57 * B400)) + (715220 * pow2Fast 4 (58 * B400) + 831820 * pow2Fast 4 (59 * B400))) + ((966467 * pow2Fast 4 (60 * B400) + 1121505 * pow2Fast 4 (61 * B400)) + (1300156 * pow2Fast 4 (62 * B400) + 1505499 * pow2Fast 4 (63 * B400)))))))

def p7  : ℕ := nStep 128  e1p e1n p6
def p8  : ℕ := nStep 256  e1p e1n p7
def p9  : ℕ := nStep 512  e1p e1n p8
def p10 : ℕ := nStep 1024 e1p e1n p9
def p11 : ℕ := nStep 2048 e1p e1n p10
def p12 : ℕ := nStep 4096 e1p e1n p11
def p13 : ℕ := nStep 5201 e1p e1n p12

def q400 : ℕ := (p13 * e2p) % cap400 - (p13 * e2n) % cap400

def rA1 : ℕ := (q400 * stretch 4 q400) % cap400
def rA2 : ℕ := (stretch 16 q400 * stretch 64 q400) % cap400
def rB1 : ℕ := (stretch 256 q400 * stretch 1024 q400) % cap400
def rA  : ℕ := (rA1 * rA2) % cap400
def rB  : ℕ := (rB1 * stretch 4096 q400) % cap400
def r400 : ℕ := (rA * rB) % cap400
def r3_400 : ℕ := stretch 3 r400

def divQStep (s acc : ℕ) : ℕ :=
  let ep := 1 + sumPow2Tree B400 s true 7 1 35
  let en := sumPow2Tree B400 s false 7 1 35
  let tmp := if 2 * s ≤ N5200 then (acc * stretch (2 * s) p13) % cap400 else acc
  (tmp * ep) % cap400 - (tmp * en) % cap400

def h12  : ℕ := divQStep 12 (divQStep 3 r400)
def h34  : ℕ := divQStep 192 (divQStep 48 h12)
def h400 : ℕ := divQStep 3072 (divQStep 768 h34)

def vp2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if k % 2 == 0 then 1 + vp2Aux fuel (k / 2) else 0

def inABool (k : ℕ) : Bool := k != 0 && vp2Aux 14 k % 2 == 0

lemma vp2Aux_eq_factorization : ∀ fuel k : ℕ, 0 < k → k < 2 ^ fuel →
    vp2Aux fuel k = k.factorization 2
  | 0, k, hk0, hlt => by simp at hlt; omega
  | fuel + 1, k, hk0, hlt => by
    unfold vp2Aux
    split_ifs with hev
    · have hdvd : 2 ∣ k := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hev)
      have hk_eq : k = 2 * (k / 2) := (Nat.mul_div_cancel' hdvd).symm
      have hk2_pos : 0 < k / 2 := by omega
      have hk2_lt : k / 2 < 2 ^ fuel := by rw [pow_succ'] at hlt; omega
      rw [vp2Aux_eq_factorization fuel (k / 2) hk2_pos hk2_lt]
      conv_rhs => rw [hk_eq]
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two]
    · have hndvd : ¬ 2 ∣ k := fun h => hev (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm

lemma inABool_iff {k : ℕ} (hk : k ≤ 5200) : inABool k = true ↔ inA k := by
  unfold inABool inA
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨hk0, hv⟩
    have hpos : 0 < k := by omega
    rw [vp2Aux_eq_factorization 14 k hpos (by omega)] at hv
    exact ⟨by omega, Nat.even_iff.mpr hv⟩
  · rintro ⟨hk1, hev⟩
    have hpos : 0 < k := by omega
    refine ⟨by omega, ?_⟩
    rw [vp2Aux_eq_factorization 14 k hpos (by omega)]
    exact Nat.even_iff.mp hev

def geomSum8 (a M : ℕ) : ℕ :=
  if M == 0 then 0
  else if M == 1 then pow2Fast 4 (3 * a * 8)
  else
    let r := pow2Fast 4 (3 * a * 8)
    let rHi := pow2Fast 4 (3 * (M + 1) * a * 8)
    (rHi - r) / (r - 1)

def sg1Pos8Tree : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if hi < lo then 0
    else if lo == hi then
      if inABool lo then geomSum8 lo (N5200 / (3 * lo)) else 0
    else
      let mid := (lo + hi) / 2
      sg1Pos8Tree fuel lo mid + sg1Pos8Tree fuel (mid + 1) hi

def sg1Neg8Tree : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if hi < lo then 0
    else if lo == hi then
      if inABool lo && 4 * lo ≤ N5200 then
        let Mneg := (N5200 - lo) / (3 * lo)
        pow2Fast 4 (lo * 8) * geomSum8 lo Mneg
      else 0
    else
      let mid := (lo + hi) / 2
      sg1Neg8Tree fuel lo mid + sg1Neg8Tree fuel (mid + 1) hi

def sg1p : ℕ := mapSlots4 256 base400 tab8_4_11 tab400_4_11 (sg1Pos8Tree 12 1 1733)
def sg1n : ℕ := mapSlots4 256 base400 tab8_4_11 tab400_4_11 (sg1Neg8Tree 12 1 1300)
def g1_400 : ℕ := (h400 * sg1p) % cap400 - (h400 * sg1n) % cap400
def g400 : ℕ := h400 + g1_400

def lim100 : ℕ := pow2Fast 4 100
def lim150 : ℕ := pow2Fast 4 150
def lim180 : ℕ := pow2Fast 4 180
def lim210 : ℕ := pow2Fast 4 210
def lim215 : ℕ := pow2Fast 4 215

lemma lim100_eq : lim100 = 2 ^ 100 := pow2Fast4_eq (by norm_num)
lemma lim150_eq : lim150 = 2 ^ 150 := pow2Fast4_eq (by norm_num)
lemma lim180_eq : lim180 = 2 ^ 180 := pow2Fast4_eq (by norm_num)
lemma lim210_eq : lim210 = 2 ^ 210 := pow2Fast4_eq (by norm_num)
lemma lim215_eq : lim215 = 2 ^ 215 := pow2Fast4_eq (by norm_num)

/-! ### Part 5: Pure-Kernel `by decide` Certificates (Zero `native_decide`, Zero `set_option`) -/

private theorem cert_Q :
    ((((q400 * e1p + e2n) % cap400 == (q400 * e1n + e2p) % cap400) &&
    checkBoundTree lim180 tab400_4_11 q400 &&
    (q400 < cap400)) &&
    ((q400 % base400 == 1) && ((q400 / base400) % base400 == 1))) = true := by decide

private theorem cert_R :
    ((p13 > 0) && (q400 > 0) && (rA1 > 0) && (rA2 > 0) && (rB1 > 0) && (rA > 0) && (rB > 0) &&
    (r400 > 0) && (r3_400 > 0) &&
    checkBoundTree lim210 tab400_4_11 rA1 &&
    checkBoundTree lim100 tab400_4_11 rA2 &&
    checkBoundTree lim100 tab400_4_11 rB1 &&
    checkBoundTree lim215 tab400_4_11 rA &&
    checkBoundTree lim100 tab400_4_11 rB &&
    checkBoundTree lim215 tab400_4_11 r400 &&
    checkBoundTree lim150 tab400_4_11 r3_400) = true := by decide

private theorem cert_H :
    ((p13 > 0) && (q400 > 0) && (r400 > 0) && (h12 > 0) && (h34 > 0) && (h400 > 0) &&
    ((h400 * r3_400) % cap400 == r400) &&
    checkBoundTree lim180 tab400_4_11 h400 &&
    (h400 < cap400)) = true := by decide

private theorem cert_G :
    ((p13 > 0) && (q400 > 0) && (r400 > 0) && (h12 > 0) && (h34 > 0) && (h400 > 0) &&
    (sg1p > 0) && (sg1n > 0) && (g1_400 > 0) &&
    ((g1_400 + (h400 * sg1n) % cap400) % cap400 == (h400 * sg1p) % cap400) &&
    checkBoundTree lim180 tab400_4_11 g1_400 &&
    (g1_400 < cap400)) = true := by decide

/-! ### Part 6: Soundness Proofs (`q400_spec`, `r400_spec`, `h400_spec`, `g400_spec`) -/

lemma q400_spec : ∀ k ≤ 5200, (q400 / 2 ^ (k * 400)) % 2 ^ 400 = q k := by
  have hcert := cert_Q
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  have hq_bd : ∀ k ≤ 5200, (q400 / 2 ^ (k * 400)) % 2 ^ 400 < 2 ^ 180 := by
    have h := checkBoundTree_400 (by rw [lim180_eq]; exact Nat.two_pow_pos 180) hcert.1.1.2
    rw [lim180_eq] at h; exact h
  let Qp := unpackPoly 400 5200 q400
  have hQp_pack : packPoly 400 5200 Qp = q400 := by
    have hq_lt_cap : q400 < 2 ^ ((5200 + 1) * 400) := by rw [← cap400_eq]; exact hcert.1.2
    rw [packPoly_unpackPoly, Nat.mod_eq_of_lt hq_lt_cap]
  have hQp_bd : ∀ k ≤ 5200, Qp.coeff k < 2 ^ 180 := fun k hk => by
    simp only [Qp, unpackPoly_coeff, hk, ↓reduceIte]; exact hq_bd k hk
  -- LHS and RHS polynomial coeff bounds (< 2^400):
  have hLHS_bd : ∀ k ≤ 5200, (Qp * E_pos 1 60 + E_neg 2 43).coeff k < 2 ^ 400 := by
    intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Qp.coeff i * (E_pos 1 60).coeff j)]
    have hmul : (∑ i ∈ Finset.range (k + 1), Qp.coeff i * (E_pos 1 60).coeff (k - i)) ≤
        2 ^ 180 * ∑ j ∈ Finset.range 5201, (E_pos 1 60).coeff j := by
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ 180 * (E_pos 1 60).coeff (k - i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi5200 : i ≤ 5200 := by have := Finset.mem_range.mp hi; omega
            exact Nat.mul_le_mul_right _ (hQp_bd i hi5200).le
        _ = 2 ^ 180 * ∑ i ∈ Finset.range (k + 1), (E_pos 1 60).coeff (k - i) := by rw [Finset.mul_sum]
        _ = 2 ^ 180 * ∑ j ∈ Finset.range (k + 1), (E_pos 1 60).coeff j := by
            refine congrArg (2 ^ 180 * ·) ?_
            have hr := Finset.sum_range_reflect (fun j => (E_pos 1 60).coeff j) (k + 1)
            simp only [Nat.add_sub_cancel] at hr
            exact hr
        _ ≤ 2 ^ 180 * ∑ j ∈ Finset.range 5201, (E_pos 1 60).coeff j :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    have h1 := le_trans hmul (Nat.mul_le_mul_left _ (sum_E_pos_le 1 60))
    have h2 := coeff_E_neg_le 2 43 k
    have hnum : 2 ^ 180 * (1 + 2 * 60) + 2 * 43 < 2 ^ 400 := by
      have h1_le : 1 ≤ 2 ^ 180 := Nat.one_le_two_pow
      have h86 : 2 * 43 < 2 ^ 180 * 135 := by
        calc 2 * 43 < 1 * 135 := by decide
          _ ≤ 2 ^ 180 * 135 := Nat.mul_le_mul_right 135 h1_le
      calc 2 ^ 180 * (1 + 2 * 60) + 2 * 43 < 2 ^ 180 * 121 + 2 ^ 180 * 135 :=
            Nat.add_lt_add_left h86 _
        _ = 2 ^ 180 * 2 ^ 8 := by rw [← mul_add, show 121 + 135 = 2 ^ 8 by rfl]
        _ = 2 ^ 188 := by rw [← pow_add]
        _ < 2 ^ 400 := pow2_lt_pow2 (by decide)
    exact lt_of_le_of_lt (Nat.add_le_add h1 h2) hnum
  have hRHS_bd : ∀ k ≤ 5200, (Qp * E_neg 1 60 + E_pos 2 43).coeff k < 2 ^ 400 := by
    intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Qp.coeff i * (E_neg 1 60).coeff j)]
    have hmul : (∑ i ∈ Finset.range (k + 1), Qp.coeff i * (E_neg 1 60).coeff (k - i)) ≤
        2 ^ 180 * ∑ j ∈ Finset.range 5201, (E_neg 1 60).coeff j := by
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ 180 * (E_neg 1 60).coeff (k - i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi5200 : i ≤ 5200 := by have := Finset.mem_range.mp hi; omega
            exact Nat.mul_le_mul_right _ (hQp_bd i hi5200).le
        _ = 2 ^ 180 * ∑ i ∈ Finset.range (k + 1), (E_neg 1 60).coeff (k - i) := by rw [Finset.mul_sum]
        _ = 2 ^ 180 * ∑ j ∈ Finset.range (k + 1), (E_neg 1 60).coeff j := by
            refine congrArg (2 ^ 180 * ·) ?_
            have hr := Finset.sum_range_reflect (fun j => (E_neg 1 60).coeff j) (k + 1)
            simp only [Nat.add_sub_cancel] at hr
            exact hr
        _ ≤ 2 ^ 180 * ∑ j ∈ Finset.range 5201, (E_neg 1 60).coeff j :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    have h1 := le_trans hmul (Nat.mul_le_mul_left _ (sum_E_neg_le 1 60))
    have h2 := coeff_E_pos_le 2 43 k
    have hnum : 2 ^ 180 * (2 * 60) + (1 + 2 * 43) < 2 ^ 400 := by
      have h1_le : 1 ≤ 2 ^ 180 := Nat.one_le_two_pow
      have h87 : 1 + 2 * 43 < 2 ^ 180 * 136 := by
        calc 1 + 2 * 43 < 1 * 136 := by decide
          _ ≤ 2 ^ 180 * 136 := Nat.mul_le_mul_right 136 h1_le
      calc 2 ^ 180 * (2 * 60) + (1 + 2 * 43) < 2 ^ 180 * 120 + 2 ^ 180 * 136 :=
            Nat.add_lt_add_left h87 _
        _ = 2 ^ 180 * 2 ^ 8 := by rw [← mul_add, show 120 + 136 = 2 ^ 8 by rfl]
        _ = 2 ^ 188 := by rw [← pow_add]
        _ < 2 ^ 400 := pow2_lt_pow2 (by decide)
    exact lt_of_le_of_lt (Nat.add_le_add h1 h2) hnum
  have hcoeff_nat : ∀ k ≤ 5200,
      (Qp * E_pos 1 60 + E_neg 2 43).coeff k = (Qp * E_neg 1 60 + E_pos 2 43).coeff k := by
    have hmod_eq : (q400 * e1p + e2n) % 2 ^ ((5200 + 1) * 400) = (q400 * e1n + e2p) % 2 ^ ((5200 + 1) * 400) := by
      rw [← cap400_eq]; exact hcert.1.1.1
    have hpack_eq : packPoly 400 5200 (Qp * E_pos 1 60 + E_neg 2 43) % 2 ^ ((5200 + 1) * 400) =
        packPoly 400 5200 (Qp * E_neg 1 60 + E_pos 2 43) % 2 ^ ((5200 + 1) * 400) := by
      rw [packPoly_add, packPoly_add, Nat.add_mod, ← packPoly_mul_trunc, hQp_pack, ← e1p_eq, ← e2n_eq,
          ← Nat.add_mod, hmod_eq, Nat.add_mod, e1n_eq, e2p_eq, ← hQp_pack, packPoly_mul_trunc, ← Nat.add_mod]
    exact (packPoly_eq_mod_iff hLHS_bd hRHS_bd).mp hpack_eq
  -- Lift to Polynomial ℤ and apply poly_eq_of_unit_mul against E1!
  let castZ := Nat.castRingHom ℤ
  let E1Z : Polynomial ℤ := (E_pos 1 60).map castZ - (E_neg 1 60).map castZ
  let E2Z : Polynomial ℤ := (E_pos 2 43).map castZ - (E_neg 2 43).map castZ
  have hE1Z_0 : E1Z.coeff 0 = 1 := by
    have h := (prod_one_sub_coeff_eq_E1 (m := 0) (by omega)).symm
    dsimp only [E1Z, castZ]
    rw [h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    simp [zero_pow (by omega : k ≠ 0)]
  have hQpZ_eq : ∀ k ≤ 5200, (Qp.map castZ * E1Z).coeff k = E2Z.coeff k := by
    intro k hk
    have hnat : ((Qp * E_pos 1 60 + E_neg 2 43).coeff k : ℤ) =
        ((Qp * E_neg 1 60 + E_pos 2 43).coeff k : ℤ) := by exact_mod_cast hcoeff_nat k hk
    have hL : ((Qp * E_pos 1 60 + E_neg 2 43).coeff k : ℤ) =
        (Qp.map castZ * (E_pos 1 60).map castZ + (E_neg 2 43).map castZ).coeff k := by
      rw [← Polynomial.map_mul, ← Polynomial.map_add, Polynomial.coeff_map]; rfl
    have hR : ((Qp * E_neg 1 60 + E_pos 2 43).coeff k : ℤ) =
        (Qp.map castZ * (E_neg 1 60).map castZ + (E_pos 2 43).map castZ).coeff k := by
      rw [← Polynomial.map_mul, ← Polynomial.map_add, Polynomial.coeff_map]; rfl
    rw [hL, hR, Polynomial.coeff_add, Polynomial.coeff_add] at hnat
    dsimp only [E1Z, E2Z]
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_sub]
    linarith
  let polyQZ : Polynomial ℤ := (polyQ (Finset.Icc 1 5200)).map castZ
  have hpolyQZ_eq : ∀ k ≤ 5200, (polyQZ * E1Z).coeff k = E2Z.coeff k := by
    intro k hk
    have h1 := poly_mul_congr_mod (N := 5200) (P₁ := polyQZ) (P₂ := polyQZ) (fun j _ => rfl)
      (fun j hj => (prod_one_sub_coeff_eq_E1 hj).symm) k hk
    rw [h1]
    have hprod : polyQZ * (∏ j ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ j)) =
        ∏ j ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j)) := by
      dsimp only [polyQZ, polyQ]
      rw [Polynomial.map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
      rw [two_mul, pow_add]; ring
    rw [hprod]
    exact prod_one_sub_two_coeff_eq_E2 hk
  have hEqZ := poly_eq_of_unit_mul hE1Z_0 (P := Qp.map castZ) (Q := polyQZ)
    (fun k hk => by rw [hQpZ_eq k hk, hpolyQZ_eq k hk])
  intro k hk
  have hZk := hEqZ k hk
  dsimp only [polyQZ] at hZk
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at hZk
  have hNk : Qp.coeff k = (polyQ (Finset.Icc 1 5200)).coeff k := Nat.cast_injective hZk
  rw [polyQ_Icc_coeff_eq_q hk] at hNk
  simp only [Qp, unpackPoly_coeff, hk, ↓reduceIte] at hNk
  exact hNk

lemma q400_eq_packPoly : q400 = packPoly 400 5200 (polyQ (Finset.Icc 1 5200)) := by
  have hcert := cert_Q
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  have hq_lt_cap : q400 < 2 ^ ((5200 + 1) * 400) := by rw [← cap400_eq]; exact hcert.1.2
  have hpack := packPoly_unpackPoly 400 5200 q400
  rw [Nat.mod_eq_of_lt hq_lt_cap] at hpack
  rw [← hpack]
  unfold packPoly
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk5200 : k ≤ 5200 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [unpackPoly_coeff, hk5200, ↓reduceIte, q400_spec k hk5200, polyQ_Icc_coeff_eq_q hk5200]

lemma coeff_mul_le_of_bounds {N M₁ M₂ : ℕ} {P₁ P₂ : Polynomial ℕ}
    (h1 : ∀ k ≤ N, P₁.coeff k < M₁) (h2 : ∀ k ≤ N, P₂.coeff k < M₂) {k : ℕ} (hk : k ≤ N) :
    (P₁ * P₂).coeff k ≤ (N + 1) * M₁ * M₂ := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P₁.coeff i * P₂.coeff j)]
  calc ∑ i ∈ Finset.range (k + 1), P₁.coeff i * P₂.coeff (k - i)
      ≤ ∑ _i ∈ Finset.range (k + 1), M₁ * M₂ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := Finset.mem_range.mp hi
        exact Nat.mul_le_mul (h1 i (by omega)).le (h2 (k - i) (by omega)).le
    _ = (k + 1) * (M₁ * M₂) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (N + 1) * M₁ * M₂ := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

/-- Product polynomial `R_poly = ∏_{m=0}^6 Q(X^{4^m})` in `Polynomial ℕ`. -/
noncomputable def polyR_N : Polynomial ℕ :=
  let Q := polyQ (Finset.Icc 1 5200)
  ((Q * stretchPoly 4 Q) * (stretchPoly 16 Q * stretchPoly 64 Q)) *
  ((stretchPoly 256 Q * stretchPoly 1024 Q) * stretchPoly 4096 Q)

lemma polyR_step_pack {x y : ℕ} {P Q : Polynomial ℕ} {M₁ M₂ : ℕ}
    (hx : x = packPoly 400 5200 P) (hy : y = packPoly 400 5200 Q)
    (h1 : ∀ k ≤ 5200, P.coeff k < M₁) (h2 : ∀ k ≤ 5200, Q.coeff k < M₂)
    (hM : 5201 * M₁ * M₂ < 2 ^ 400) :
    (x * y) % cap400 = packPoly 400 5200 (P * Q) ∧
    ∀ k ≤ 5200, ((x * y) % cap400 / 2 ^ (k * 400)) % 2 ^ 400 = (P * Q).coeff k := by
  have hPQ : ∀ k ≤ 5200, (P * Q).coeff k < 2 ^ 400 := fun k hk =>
    lt_of_le_of_lt (coeff_mul_le_of_bounds h1 h2 hk) hM
  have heq : (x * y) % cap400 = packPoly 400 5200 (P * Q) := by
    rw [hx, hy, cap400_eq, packPoly_mul_trunc, Nat.mod_eq_of_lt (packPoly_lt hPQ)]
  exact ⟨heq, fun k hk => by rw [heq, packPoly_coeff_extract hPQ hk]⟩

lemma r400_and_r3_spec :
    r400 = packPoly 400 5200 polyR_N ∧
    r3_400 = packPoly 400 5200 (stretchPoly 3 polyR_N) ∧
    (∀ k ≤ 5200, polyR_N.coeff k < 2 ^ 215) ∧
    (∀ k ≤ 5200, (stretchPoly 3 polyR_N).coeff k < 2 ^ 150) := by
  have hQcert := cert_Q
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hQcert
  have hRcert := cert_R
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRcert
  let Q := polyQ (Finset.Icc 1 5200)
  have hQ_bd : ∀ k ≤ 5200, Q.coeff k < 2 ^ 180 := by
    have h1 := checkBoundTree_400 (by rw [lim180_eq]; exact Nat.two_pow_pos 180) hQcert.1.1.2
    rw [lim180_eq] at h1
    intro k hk
    have := h1 k hk
    rwa [q400_spec k hk, ← polyQ_Icc_coeff_eq_q hk] at this
  have hQ_400 : ∀ k ≤ 5200, Q.coeff k < 2 ^ 400 := fun k hk =>
    lt_trans (hQ_bd k hk) (pow2_lt_pow2 (by omega))
  have hstr_bd : ∀ s : ℕ, 1 ≤ s → ∀ k ≤ 5200, (stretchPoly s Q).coeff k < 2 ^ 180 := by
    intro s hs k hk
    rw [stretchPoly_coeff hs]
    split_ifs
    · exact hQ_bd (k / s) (le_trans (Nat.div_le_self k s) hk)
    · exact Nat.two_pow_pos 180
  have hq4  : stretch 4 q400 = packPoly 400 5200 (stretchPoly 4 Q) := by
    rw [q400_eq_packPoly]; exact stretch_eq_packPoly (by omega) (by omega) hQ_400
  have hq16 : stretch 16 q400 = packPoly 400 5200 (stretchPoly 16 Q) := by
    rw [q400_eq_packPoly]; exact stretch_eq_packPoly (by omega) (by omega) hQ_400
  have hq64 : stretch 64 q400 = packPoly 400 5200 (stretchPoly 64 Q) := by
    rw [q400_eq_packPoly]; exact stretch_eq_packPoly (by omega) (by omega) hQ_400
  have hq256 : stretch 256 q400 = packPoly 400 5200 (stretchPoly 256 Q) := by
    rw [q400_eq_packPoly]; exact stretch_eq_packPoly (by omega) (by omega) hQ_400
  have hq1024 : stretch 1024 q400 = packPoly 400 5200 (stretchPoly 1024 Q) := by
    rw [q400_eq_packPoly]; exact stretch_eq_packPoly (by omega) (by omega) hQ_400
  have hq4096 : stretch 4096 q400 = packPoly 400 5200 (stretchPoly 4096 Q) := by
    rw [q400_eq_packPoly]; exact stretch_eq_packPoly (by omega) (by omega) hQ_400
  have hrA1 := polyR_step_pack q400_eq_packPoly hq4 hQ_bd (hstr_bd 4 (by omega)) (mul_pow2_lt_400 (by omega))
  have hrA2 := polyR_step_pack hq16 hq64 (hstr_bd 16 (by omega)) (hstr_bd 64 (by omega)) (mul_pow2_lt_400 (by omega))
  have hrB1 := polyR_step_pack hq256 hq1024 (hstr_bd 256 (by omega)) (hstr_bd 1024 (by omega)) (mul_pow2_lt_400 (by omega))
  have hA1_bd : ∀ k ≤ 5200, (Q * stretchPoly 4 Q).coeff k < 2 ^ 210 := by
    have h := checkBoundTree_400 (by rw [lim210_eq]; exact Nat.two_pow_pos 210) hRcert.1.1.1.1.1.1.2
    rw [lim210_eq] at h; intro k hk; rw [← hrA1.2 k hk]; exact h k hk
  have hA2_bd : ∀ k ≤ 5200, (stretchPoly 16 Q * stretchPoly 64 Q).coeff k < 2 ^ 100 := by
    have h := checkBoundTree_400 (by rw [lim100_eq]; exact Nat.two_pow_pos 100) hRcert.1.1.1.1.1.2
    rw [lim100_eq] at h; intro k hk; rw [← hrA2.2 k hk]; exact h k hk
  have hB1_bd : ∀ k ≤ 5200, (stretchPoly 256 Q * stretchPoly 1024 Q).coeff k < 2 ^ 100 := by
    have h := checkBoundTree_400 (by rw [lim100_eq]; exact Nat.two_pow_pos 100) hRcert.1.1.1.1.2
    rw [lim100_eq] at h; intro k hk; rw [← hrB1.2 k hk]; exact h k hk
  have hrA := polyR_step_pack hrA1.1 hrA2.1 hA1_bd hA2_bd (mul_pow2_lt_400 (by omega))
  have hrB := polyR_step_pack hrB1.1 hq4096 hB1_bd (hstr_bd 4096 (by omega)) (mul_pow2_lt_400 (by omega))
  have hA_bd : ∀ k ≤ 5200, ((Q * stretchPoly 4 Q) * (stretchPoly 16 Q * stretchPoly 64 Q)).coeff k < 2 ^ 215 := by
    have h := checkBoundTree_400 (by rw [lim215_eq]; exact Nat.two_pow_pos 215) hRcert.1.1.1.2
    rw [lim215_eq] at h; intro k hk; rw [← hrA.2 k hk]; exact h k hk
  have hB_bd : ∀ k ≤ 5200, ((stretchPoly 256 Q * stretchPoly 1024 Q) * stretchPoly 4096 Q).coeff k < 2 ^ 100 := by
    have h := checkBoundTree_400 (by rw [lim100_eq]; exact Nat.two_pow_pos 100) hRcert.1.1.2
    rw [lim100_eq] at h; intro k hk; rw [← hrB.2 k hk]; exact h k hk
  have hr400 := polyR_step_pack hrA.1 hrB.1 hA_bd hB_bd (mul_pow2_lt_400 (by omega))
  have hR_bd : ∀ k ≤ 5200, polyR_N.coeff k < 2 ^ 215 := by
    have h := checkBoundTree_400 (by rw [lim215_eq]; exact Nat.two_pow_pos 215) hRcert.1.2
    rw [lim215_eq] at h; intro k hk; unfold polyR_N; dsimp only; rw [← hr400.2 k hk]; exact h k hk
  have hR_400 : ∀ k ≤ 5200, polyR_N.coeff k < 2 ^ 400 := fun k hk => lt_trans (hR_bd k hk) (pow2_lt_pow2 (by omega))
  have hr3_eq : r3_400 = packPoly 400 5200 (stretchPoly 3 polyR_N) := by
    unfold r3_400
    rw [show r400 = packPoly 400 5200 polyR_N from hr400.1]
    exact stretch_eq_packPoly (by omega) (by omega) hR_400
  have hR3_bd : ∀ k ≤ 5200, (stretchPoly 3 polyR_N).coeff k < 2 ^ 150 := by
    have h := checkBoundTree_400 (by rw [lim150_eq]; exact Nat.two_pow_pos 150) hRcert.2
    rw [lim150_eq] at h
    have hR3_400 : ∀ k ≤ 5200, (stretchPoly 3 polyR_N).coeff k < 2 ^ 400 := fun k hk => by
      rw [stretchPoly_coeff (by omega : 1 ≤ 3)]
      split_ifs
      · exact hR_400 (k / 3) (le_trans (Nat.div_le_self k 3) hk)
      · exact Nat.two_pow_pos 400
    intro k hk
    have := h k hk
    rwa [hr3_eq, packPoly_coeff_extract hR3_400 hk] at this
  exact ⟨hr400.1, hr3_eq, hR_bd, hR3_bd⟩

/-- Algebraic identity: `polyH * R(X^3) ≡ R(X) (mod X^{5201})` in `Polynomial ℤ`. -/
lemma polyH_mul_R3_equiv_R :
    let castZ := Nat.castRingHom ℤ
    ∀ k ≤ 5200,
      ((polyH AN5200).map castZ * (stretchPoly 3 polyR_N).map castZ).coeff k =
      (polyR_N.map castZ).coeff k := by
  intro castZ
  let QZ : Polynomial ℤ := (polyQ (Finset.Icc 1 5200)).map castZ
  let odds5200 : Finset ℕ := (Finset.Icc 1 5200).filter Odd
  -- Step 1: QZ * ∏_{j odd ≤ 5200} (1 - X^j) ≡ 1 (mod X^{5201})
  have hQ_odd : ∀ k ≤ 5200,
      (QZ * ∏ j ∈ odds5200, (1 - (Polynomial.X : Polynomial ℤ) ^ j)).coeff k =
      (1 : Polynomial ℤ).coeff k := by
    let U : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 2600, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j))
    have hU0 : U.coeff 0 = 1 := by
      dsimp only [U]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_eq_one fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simp [zero_pow (by omega : 2 * j ≠ 0)]
    refine poly_eq_of_unit_mul hU0 fun k hk => ?_
    rw [one_mul, mul_assoc]
    have hpart : (∏ j ∈ odds5200, (1 - (Polynomial.X : Polynomial ℤ) ^ j)) * U =
        ∏ j ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ j) := by
      have hU_ev : U = ∏ j ∈ (Finset.Icc 1 5200).filter (fun j => ¬ Odd j),
          (1 - (Polynomial.X : Polynomial ℤ) ^ j) := by
        refine Finset.prod_nbij (fun j => 2 * j) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Nat.not_odd_iff_even.mpr ⟨j, by omega⟩⟩
        · intro j₁ _ j₂ _ h; dsimp only at h; omega
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxI, hnotOdd⟩
          rcases Finset.mem_Icc.mp hxI with ⟨h1, h2⟩
          have hev : Even x := Nat.not_odd_iff_even.mp hnotOdd
          rcases hev with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      rw [hU_ev]
      exact Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 5200) Odd _
    rw [hpart]
    have hprod : QZ * (∏ j ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ j)) =
        ∏ j ∈ Finset.Icc 1 5200, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j)) := by
      dsimp only [QZ, polyQ]
      rw [Polynomial.map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
      rw [two_mul, pow_add]; ring
    rw [hprod]
    have hsplit : Finset.Icc 1 5200 = Finset.Icc 1 2600 ∪ Finset.Icc 2601 5200 := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 2600) (Finset.Icc 2601 5200) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hdrop : ∀ (S : Finset ℕ), (∀ j ∈ S, 5200 < 2 * j) →
        ∀ (F : Polynomial ℤ), (F * ∏ j ∈ S, (1 - Polynomial.X ^ (2 * j))).coeff k = F.coeff k := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => intro _ F; simp
      | @insert a t hat ih =>
        intro hS F
        have ha : 5200 < 2 * a := hS a (Finset.mem_insert_self a t)
        rw [Finset.prod_insert hat, ← mul_assoc, ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))]
        rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
        have hlt : ¬ 2 * a ≤ k := by omega
        simp [hlt]
    exact hdrop (Finset.Icc 2601 5200) (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega) U
  -- Step 2: Stretch by s = 4^m (m = 0..6): QZ(X^s) * ∏_{j odd, s*j ≤ 5200} (1 - X^{s*j}) ≡ 1 (mod X^{5201})
  have hQ_str : ∀ s : ℕ, 1 ≤ s → ∀ k ≤ 5200,
      (stretchPoly s QZ * ∏ j ∈ odds5200.filter (fun j => s * j ≤ 5200),
        (1 - (Polynomial.X : Polynomial ℤ) ^ (s * j))).coeff k = (1 : Polynomial ℤ).coeff k := by
    intro s hs k hk
    have hfull : (stretchPoly s QZ * ∏ j ∈ odds5200, (1 - (Polynomial.X : Polynomial ℤ) ^ (s * j))).coeff k =
        (1 : Polynomial ℤ).coeff k := by
      have hrew : stretchPoly s QZ * ∏ j ∈ odds5200, (1 - (Polynomial.X : Polynomial ℤ) ^ (s * j)) =
          stretchPoly s (QZ * ∏ j ∈ odds5200, (1 - (Polynomial.X : Polynomial ℤ) ^ j)) := by
        rw [stretchPoly_mul, stretchPoly_prod]
        congr 1; refine Finset.prod_congr rfl fun j _ => by
          rw [stretchPoly_sub, stretchPoly_one, stretchPoly_X_pow]
      rw [hrew, stretchPoly_coeff hs]
      split_ifs with hdvd
      · rw [hQ_odd (k / s) (le_trans (Nat.div_le_self k s) hk), Polynomial.coeff_one, Polynomial.coeff_one]
        rcases hdvd with ⟨q, rfl⟩
        have hq : s * q / s = q := Nat.mul_div_cancel_left q (by omega)
        rw [hq]
        by_cases hq0 : q = 0
        · simp [hq0]
        · have : s * q ≠ 0 := Nat.mul_ne_zero (by omega) hq0
          simp [hq0, this]
      · have hk0 : k ≠ 0 := fun h => hdvd (h ▸ dvd_zero s)
        simp [Polynomial.coeff_one, hk0]
    rw [← hfull]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not odds5200 (fun j => s * j ≤ 5200)
      (fun j => (1 - (Polynomial.X : Polynomial ℤ) ^ (s * j)))).symm
    rw [hsplit, ← mul_assoc]
    have hdrop : ∀ (S : Finset ℕ), (∀ j ∈ S, 5200 < s * j) →
        ∀ (F : Polynomial ℤ), (F * ∏ j ∈ S, (1 - Polynomial.X ^ (s * j))).coeff k = F.coeff k := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => intro _ F; simp
      | @insert a t hat ih =>
        intro hS F
        have ha : 5200 < s * a := hS a (Finset.mem_insert_self a t)
        rw [Finset.prod_insert hat, ← mul_assoc, ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))]
        rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
        have hlt : ¬ s * a ≤ k := by omega
        simp [hlt]
    exact (hdrop _ (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega) _).symm
  -- Step 3: Multiply over s ∈ {1, 4, 16, 64, 256, 1024, 4096} to get R_Z * ∏_{a ∈ AN5200} (1 - X^a) ≡ 1!
  let F_s (s : ℕ) : Polynomial ℤ :=
    ∏ j ∈ odds5200.filter (fun j => s * j ≤ 5200), (1 - (Polynomial.X : Polynomial ℤ) ^ (s * j))
  have hmap_str : ∀ s (P : Polynomial ℕ),
      (stretchPoly s P).map castZ = stretchPoly s (P.map castZ) := by
    intro s P; unfold stretchPoly
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hRZ_eq : polyR_N.map castZ =
      ((QZ * stretchPoly 4 QZ) * (stretchPoly 16 QZ * stretchPoly 64 QZ)) *
      ((stretchPoly 256 QZ * stretchPoly 1024 QZ) * stretchPoly 4096 QZ) := by
    unfold polyR_N
    simp only [Polynomial.map_mul, hmap_str, QZ]
  have hprod_mul1 : ∀ {A₁ A₂ B₁ B₂ : Polynomial ℤ},
      (∀ k ≤ 5200, (A₁ * B₁).coeff k = (1 : Polynomial ℤ).coeff k) →
      (∀ k ≤ 5200, (A₂ * B₂).coeff k = (1 : Polynomial ℤ).coeff k) →
      ∀ k ≤ 5200, ((A₁ * A₂) * (B₁ * B₂)).coeff k = (1 : Polynomial ℤ).coeff k := by
    intro A₁ A₂ B₁ B₂ h1 h2 k hk
    have hrew : (A₁ * A₂) * (B₁ * B₂) = (A₁ * B₁) * (A₂ * B₂) := by ring
    rw [hrew, poly_mul_congr_mod h1 h2 k hk, one_mul]
  have hstr1 : ∀ k ≤ 5200, (QZ * F_s 1).coeff k = (1 : Polynomial ℤ).coeff k := by
    intro k hk
    have h := hQ_str 1 (by omega) k hk
    have hq1 : stretchPoly 1 QZ = QZ := by unfold stretchPoly; simp
    simpa [hq1, F_s] using h
  have hF_all : ∀ k ≤ 5200,
      (polyR_N.map castZ * (((F_s 1 * F_s 4) * (F_s 16 * F_s 64)) * ((F_s 256 * F_s 1024) * F_s 4096))).coeff k =
      (1 : Polynomial ℤ).coeff k := by
    rw [hRZ_eq]
    exact hprod_mul1
      (hprod_mul1 (hprod_mul1 hstr1 (hQ_str 4 (by omega)))
                  (hprod_mul1 (hQ_str 16 (by omega)) (hQ_str 64 (by omega))))
      (hprod_mul1 (hprod_mul1 (hQ_str 256 (by omega)) (hQ_str 1024 (by omega)))
                  (hQ_str 4096 (by omega)))
  -- Identify the product of F_s(4^m) with ∏_{a ∈ AN5200} (1 - X^a)!
  have hF_eq_AN : (((F_s 1 * F_s 4) * (F_s 16 * F_s 64)) * ((F_s 256 * F_s 1024) * F_s 4096)) =
      ∏ a ∈ AN5200, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := by
    let B (m : ℕ) : Finset ℕ := (odds5200.filter (fun j => 4 ^ m * j ≤ 5200)).image (fun j => 4 ^ m * j)
    have hF_B : ∀ m : ℕ, F_s (4 ^ m) = ∏ a ∈ B m, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := fun m => by
      dsimp only [F_s, B]
      rw [Finset.prod_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
    have h1 : F_s 1 = ∏ a ∈ B 0, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := hF_B 0
    have h4 : F_s 4 = ∏ a ∈ B 1, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := hF_B 1
    have h16 : F_s 16 = ∏ a ∈ B 2, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := hF_B 2
    have h64 : F_s 64 = ∏ a ∈ B 3, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := hF_B 3
    have h256 : F_s 256 = ∏ a ∈ B 4, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := hF_B 4
    have h1024 : F_s 1024 = ∏ a ∈ B 5, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := hF_B 5
    have h4096 : F_s 4096 = ∏ a ∈ B 6, (1 - (Polynomial.X : Polynomial ℤ) ^ a) := hF_B 6
    have hdisj : Set.PairwiseDisjoint (Finset.range 7 : Set ℕ) B := by
      intro m₁ _ m₂ _ hne
      change Disjoint (B m₁) (B m₂)
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨j₂, hj₂, hEq⟩
      have ho1 : Odd j₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
      have ho2 : Odd j₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2
      have hodd_not2 : ∀ j : ℕ, Odd j → ¬ 2 ∣ j := fun j ho h2 =>
        (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
      have hv : ∀ m j, Odd j → (4 ^ m * j).factorization 2 = 2 * m := by
        intro m j ho
        have hj0 : j ≠ 0 := by rcases ho with ⟨k, rfl⟩; omega
        rw [Nat.factorization_mul (by positivity) hj0, Finsupp.add_apply,
            show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (hodd_not2 j ho),
            add_zero]
      have h1 := hv m₁ j₁ ho1
      have h2 := hv m₂ j₂ ho2
      rw [← hEq] at h1; omega
    have hunion : (Finset.range 7).biUnion B = AN5200 := by
      have hodd_not2 : ∀ j : ℕ, Odd j → ¬ 2 ∣ j := fun j ho h2 =>
        (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_image, Finset.mem_filter,
        odds5200, AN5200, Finset.mem_Icc]
      constructor
      · rintro ⟨m, _, j, ⟨⟨⟨hj1, _⟩, hodd⟩, hle⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos (by positivity) hj1, hle⟩, Nat.ne_of_gt (Nat.mul_pos (by positivity) hj1), ?_⟩
        have hj0 : j ≠ 0 := by omega
        rw [Nat.factorization_mul (by positivity) hj0, Finsupp.add_apply,
            show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (hodd_not2 j hodd),
            add_zero]
        exact ⟨m, by ring⟩
      · rintro ⟨⟨ha1, ha5200⟩, _, hev⟩
        rcases hev with ⟨m, hm⟩
        have hv2 : a.factorization 2 = 2 * m := by omega
        have hdvd : 4 ^ m ∣ a := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← hv2]
          exact Nat.ordProj_dvd a 2
        rcases hdvd with ⟨j, rfl⟩
        have hj1 : 1 ≤ j := by
          by_contra hj0
          rcases (by omega : j = 0) with rfl
          simp at ha1
        have hm7 : m < 7 := by
          by_contra hge
          have h47 : 4 ^ 7 ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          have : 4 ^ 7 ≤ 4 ^ m * j := le_trans h47 (Nat.le_mul_of_pos_right _ hj1)
          have : (4 ^ 7 : ℕ) = 16384 := by norm_num
          omega
        have hodd : Odd j := by
          rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
          intro h2j
          have h2pos : 1 ≤ j.factorization 2 :=
            Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega) |>.mp h2j
          have hfac := Nat.factorization_mul (a := 4 ^ m) (b := j) (by positivity) (by omega)
          have := congrArg (fun f => f 2) hfac
          simp only [Finsupp.add_apply, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at this
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul] at hv2
          omega
        have hj5200 : j ≤ 5200 := le_trans (Nat.le_mul_of_pos_left j (by positivity : 0 < 4 ^ m)) ha5200
        exact ⟨m, hm7, j, ⟨⟨⟨hj1, hj5200⟩, hodd⟩, ha5200⟩, rfl⟩
    rw [← hunion, Finset.prod_biUnion hdisj]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ← h1, ← h4, ← h16, ← h64,
      ← h256, ← h1024, ← h4096]
    ring
  rw [hF_eq_AN] at hF_all
  -- Step 4: Stretch hF_all by 3 -> R(X^3) * ∏_{a ∈ AN5200} (1 - X^{3a}) ≡ 1 (mod X^{5201})
  let FA : Polynomial ℤ := ∏ a ∈ AN5200, (1 - (Polynomial.X : Polynomial ℤ) ^ a)
  let FA3 : Polynomial ℤ := ∏ a ∈ AN5200, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * a))
  have hF3_all : ∀ k ≤ 5200, ((stretchPoly 3 polyR_N).map castZ * FA3).coeff k = (1 : Polynomial ℤ).coeff k := by
    intro k hk
    have hrew : (stretchPoly 3 polyR_N).map castZ * FA3 = stretchPoly 3 (polyR_N.map castZ * FA) := by
      rw [hmap_str, stretchPoly_mul]
      congr 1
      dsimp only [FA, FA3]
      rw [stretchPoly_prod]
      refine Finset.prod_congr rfl fun a _ => by rw [stretchPoly_sub, stretchPoly_one, stretchPoly_X_pow]
    rw [hrew, stretchPoly_coeff (by omega : 1 ≤ 3)]
    split_ifs with hdvd
    · rw [hF_all (k / 3) (le_trans (Nat.div_le_self k 3) hk), Polynomial.coeff_one, Polynomial.coeff_one]
      rcases hdvd with ⟨q, rfl⟩
      have hq : 3 * q / 3 = q := Nat.mul_div_cancel_left q (by omega)
      rw [hq]
      by_cases hq0 : q = 0
      · simp [hq0]
      · have : 3 * q ≠ 0 := Nat.mul_ne_zero (by omega) hq0
        simp [hq0, this]
    · have hk0 : k ≠ 0 := fun h => hdvd (h ▸ dvd_zero 3)
      simp [Polynomial.coeff_one, hk0]
  -- Step 5: polyH * FA = FA3 => (polyH * R3) * (FA * FA3)... wait: just
  -- polyH * R3 ≡ (polyH * R3) * (R * FA) = R * ((polyH * FA) * R3) = R * (FA3 * R3) ≡ R (mod X^{5201})!
  have hH_FA : (polyH AN5200).map castZ * FA = FA3 := by
    dsimp only [polyH, FA, FA3]
    rw [Polynomial.map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
    have h2 : (Polynomial.X : Polynomial ℤ) ^ (2 * a) = (Polynomial.X ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3 : (Polynomial.X : Polynomial ℤ) ^ (3 * a) = (Polynomial.X ^ a) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [h2, h3]; ring
  intro k hk
  calc ((polyH AN5200).map castZ * (stretchPoly 3 polyR_N).map castZ).coeff k
      = (((polyH AN5200).map castZ * (stretchPoly 3 polyR_N).map castZ) * 1).coeff k := by rw [mul_one]
    _ = (((polyH AN5200).map castZ * (stretchPoly 3 polyR_N).map castZ) *
          (polyR_N.map castZ * FA)).coeff k :=
        (poly_mul_congr_mod (fun _ _ => rfl) hF_all k hk).symm
    _ = (polyR_N.map castZ * ((stretchPoly 3 polyR_N).map castZ *
          ((polyH AN5200).map castZ * FA))).coeff k := by congr 1; ring
    _ = (polyR_N.map castZ * ((stretchPoly 3 polyR_N).map castZ * FA3)).coeff k := by rw [hH_FA]
    _ = (polyR_N.map castZ * 1).coeff k := poly_mul_congr_mod (fun _ _ => rfl) hF3_all k hk
    _ = (polyR_N.map castZ).coeff k := by rw [mul_one]

lemma h400_spec : ∀ k ≤ 5200, (h400 / 2 ^ (k * 400)) % 2 ^ 400 = (polyH AN5200).coeff k := by
  have hHcert := cert_H
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHcert
  obtain ⟨hr400_eq, hr3_eq, hR_bd, hR3_bd⟩ := r400_and_r3_spec
  have hH_bd : ∀ k ≤ 5200, (h400 / 2 ^ (k * 400)) % 2 ^ 400 < 2 ^ 180 := by
    have h := checkBoundTree_400 (by rw [lim180_eq]; exact Nat.two_pow_pos 180) hHcert.1.2
    rw [lim180_eq] at h; exact h
  let Hp := unpackPoly 400 5200 h400
  have hHp_pack : packPoly 400 5200 Hp = h400 := by
    have hH_lt_cap : h400 < 2 ^ ((5200 + 1) * 400) := by rw [← cap400_eq]; exact hHcert.2
    rw [packPoly_unpackPoly, Nat.mod_eq_of_lt hH_lt_cap]
  have hHp_bd : ∀ k ≤ 5200, Hp.coeff k < 2 ^ 180 := fun k hk => by
    simp only [Hp, unpackPoly_coeff, hk, ↓reduceIte]; exact hH_bd k hk
  have hmul_bd : ∀ k ≤ 5200, (Hp * stretchPoly 3 polyR_N).coeff k < 2 ^ 400 := fun k hk =>
    lt_of_le_of_lt (coeff_mul_le_of_bounds hHp_bd hR3_bd hk) (mul_pow2_lt_400 (by omega))
  have hR_400 : ∀ k ≤ 5200, polyR_N.coeff k < 2 ^ 400 := fun k hk => lt_trans (hR_bd k hk) (pow2_lt_pow2 (by omega))
  have hnat_eq : ∀ k ≤ 5200, (Hp * stretchPoly 3 polyR_N).coeff k = polyR_N.coeff k := by
    have hpack_eq : packPoly 400 5200 (Hp * stretchPoly 3 polyR_N) % 2 ^ ((5200 + 1) * 400) =
        packPoly 400 5200 polyR_N % 2 ^ ((5200 + 1) * 400) := by
      rw [← packPoly_mul_trunc, hHp_pack, ← hr3_eq, ← cap400_eq, hHcert.1.1.2, hr400_eq,
          cap400_eq, Nat.mod_eq_of_lt (packPoly_lt hR_400)]
    exact (packPoly_eq_mod_iff hmul_bd hR_400).mp hpack_eq
  let castZ := Nat.castRingHom ℤ
  have hR3_0 : ((stretchPoly 3 polyR_N).map castZ).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, stretchPoly_coeff (by omega : 1 ≤ 3)]
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
    have hQ0 : (polyQ (Finset.Icc 1 5200)).coeff 0 = 1 := by
      rw [polyQ_Icc_coeff_eq_q (by omega), q_eq_distincts]
      have : Nat.Partition.distincts 0 = {Nat.Partition.indiscrete 0} := by
        ext p; simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro _; apply Nat.Partition.ext
          have := p.parts_sum
          exact Multiset.eq_zero_of_forall_notMem fun x hx => by
            have := p.parts_pos hx; have := Multiset.le_sum_of_mem hx; omega
        · rintro rfl; simp [Nat.Partition.indiscrete]
      rw [this, Finset.card_singleton]
    have hstr0 : ∀ s : ℕ, 1 ≤ s → (stretchPoly s (polyQ (Finset.Icc 1 5200))).coeff 0 = 1 := fun s hs => by
      rw [stretchPoly_coeff hs]; simp [hQ0]
    unfold polyR_N
    simp [Polynomial.mul_coeff_zero, hQ0, hstr0]
  have hEqZ := poly_eq_of_unit_mul hR3_0 (P := Hp.map castZ) (Q := (polyH AN5200).map castZ) (fun k hk => by
    rw [← Polynomial.map_mul, Polynomial.coeff_map, polyH_mul_R3_equiv_R k hk, Polynomial.coeff_map, hnat_eq k hk])
  intro k hk
  have hZk := hEqZ k hk
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at hZk
  have hNk : Hp.coeff k = (polyH AN5200).coeff k := Nat.cast_injective hZk
  simp only [Hp, unpackPoly_coeff, hk, ↓reduceIte] at hNk
  exact hNk

lemma h400_eq_packPoly : h400 = packPoly 400 5200 (polyH AN5200) := by
  have hHcert := cert_H
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHcert
  have hH_lt_cap : h400 < 2 ^ ((5200 + 1) * 400) := by rw [← cap400_eq]; exact hHcert.2
  have hpack := packPoly_unpackPoly 400 5200 h400
  rw [Nat.mod_eq_of_lt hH_lt_cap] at hpack
  rw [← hpack]
  unfold packPoly
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk5200 : k ≤ 5200 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [unpackPoly_coeff, hk5200, ↓reduceIte, h400_spec k hk5200]

/-! ### Part 7: `SG1` Telescoping Identity & `g400_spec` -/

noncomputable def SG1_pos : Polynomial ℕ :=
  ∑ a ∈ AN5200.filter (fun a => a ≤ 1733),
    ∑ m ∈ Finset.Icc 1 (5200 / (3 * a)), Polynomial.X ^ (3 * m * a)

noncomputable def SG1_neg : Polynomial ℕ :=
  ∑ a ∈ AN5200.filter (fun a => a ≤ 1300),
    ∑ m ∈ Finset.Icc 1 ((5200 - a) / (3 * a)), Polynomial.X ^ ((3 * m + 1) * a)

lemma card_divisors_le_144 {k : ℕ} (hk1 : 1 ≤ k) (hk5200 : k ≤ 5200) :
    #((Finset.Icc 1 k).filter (· ∣ k)) ≤ 144 := by
  have hsub : (Finset.Icc 1 k).filter (· ∣ k) ⊆ Finset.Icc 1 72 ∪ (Finset.Icc 1 72).image (k / ·) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, hdvd⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
    by_cases h72 : a ≤ 72
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨ha1, h72⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k / a, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      · by_contra hgt
        have : 73 * 73 ≤ a * (k / a) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hdvd] at this; omega
      · exact Nat.div_div_self hdvd (by omega)
  calc #((Finset.Icc 1 k).filter (· ∣ k))
      ≤ #(Finset.Icc 1 72 ∪ (Finset.Icc 1 72).image (k / ·)) := Finset.card_le_card hsub
    _ ≤ #(Finset.Icc 1 72) + #((Finset.Icc 1 72).image (k / ·)) := Finset.card_union_le _ _
    _ ≤ 72 + 72 := Nat.add_le_add (by simp) (le_trans Finset.card_image_le (by simp))
    _ = 144 := by norm_num

lemma SG1_pos_coeff_lt_256 (k : ℕ) (hk : k ≤ 5200) : SG1_pos.coeff k < 256 := by
  unfold SG1_pos
  simp_rw [coeff_finset_sum, Polynomial.coeff_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    have hz : ∀ a ∈ AN5200.filter (fun a => a ≤ 1733),
        (∑ m ∈ Finset.Icc 1 (5200 / (3 * a)), if 0 = 3 * m * a then (1 : ℕ) else 0) = 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have : 0 < 3 * m * a := by positivity
      simp [Nat.ne_of_lt this]
    rw [Finset.sum_eq_zero hz]; omega
  · have hinner : ∀ a ∈ AN5200.filter (fun a => a ≤ 1733),
        (∑ m ∈ Finset.Icc 1 (5200 / (3 * a)), if k = 3 * m * a then (1 : ℕ) else 0) ≤
        if a ∣ k then 1 else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      split_ifs with hdvd
      · rw [← Finset.card_filter]
        refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        have : m₁ * (3 * a) = m₂ * (3 * a) := by linarith
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      · refine le_of_eq (Finset.sum_eq_zero fun m _ => ?_)
        have hne : k ≠ 3 * m * a := fun h => hdvd ⟨3 * m, by linarith⟩
        simp [hne]
    calc _ ≤ ∑ a ∈ AN5200.filter (fun a => a ≤ 1733), if a ∣ k then 1 else 0 := Finset.sum_le_sum hinner
      _ = #((AN5200.filter (fun a => a ≤ 1733)).filter (· ∣ k)) := by rw [← Finset.sum_filter]; simp
      _ ≤ #((Finset.Icc 1 k).filter (· ∣ k)) := Finset.card_le_card fun a ha => by
          rcases Finset.mem_filter.mp ha with ⟨ha1, hdvd⟩
          have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_of_dvd (by omega) hdvd⟩, hdvd⟩
      _ ≤ 144 := card_divisors_le_144 (by omega) hk
      _ < 256 := by omega

lemma SG1_neg_coeff_lt_256 (k : ℕ) (hk : k ≤ 5200) : SG1_neg.coeff k < 256 := by
  unfold SG1_neg
  simp_rw [coeff_finset_sum, Polynomial.coeff_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    have hz : ∀ a ∈ AN5200.filter (fun a => a ≤ 1300),
        (∑ m ∈ Finset.Icc 1 ((5200 - a) / (3 * a)), if 0 = (3 * m + 1) * a then (1 : ℕ) else 0) = 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      refine Finset.sum_eq_zero fun m hm => ?_
      have : 0 < (3 * m + 1) * a := by positivity
      simp [Nat.ne_of_lt this]
    rw [Finset.sum_eq_zero hz]; omega
  · have hinner : ∀ a ∈ AN5200.filter (fun a => a ≤ 1300),
        (∑ m ∈ Finset.Icc 1 ((5200 - a) / (3 * a)), if k = (3 * m + 1) * a then (1 : ℕ) else 0) ≤
        if a ∣ k then 1 else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      split_ifs with hdvd
      · rw [← Finset.card_filter]
        refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        have : (3 * m₁ + 1) * a = (3 * m₂ + 1) * a := by linarith
        have := Nat.eq_of_mul_eq_mul_right (by omega) this
        omega
      · refine le_of_eq (Finset.sum_eq_zero fun m _ => ?_)
        have hne : k ≠ (3 * m + 1) * a := fun h => hdvd ⟨3 * m + 1, by linarith⟩
        simp [hne]
    calc _ ≤ ∑ a ∈ AN5200.filter (fun a => a ≤ 1300), if a ∣ k then 1 else 0 := Finset.sum_le_sum hinner
      _ = #((AN5200.filter (fun a => a ≤ 1300)).filter (· ∣ k)) := by rw [← Finset.sum_filter]; simp
      _ ≤ #((Finset.Icc 1 k).filter (· ∣ k)) := Finset.card_le_card fun a ha => by
          rcases Finset.mem_filter.mp ha with ⟨ha1, hdvd⟩
          have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_of_dvd (by omega) hdvd⟩, hdvd⟩
      _ ≤ 144 := card_divisors_le_144 (by omega) hk
      _ < 256 := by omega

lemma geomSum8_eq {a M : ℕ} (ha1 : 1 ≤ a) (hM : 3 * (M + 1) * a ≤ 10400) :
    geomSum8 a M = ∑ m ∈ Finset.Icc 1 M, 2 ^ (3 * m * a * 8) := by
  have h3a_le : 3 * a ≤ 10400 := by
    have : 3 * a = 3 * 1 * a := by ring
    exact le_trans (this ▸ Nat.mul_le_mul_right a (Nat.mul_le_mul_left 3 (by omega : 1 ≤ M + 1))) hM
  unfold geomSum8
  split_ifs with h0 h1
  · have : M = 0 := beq_iff_eq.mp h0; subst this; simp
  · have : M = 1 := beq_iff_eq.mp h1; subst this
    rw [Finset.Icc_self, Finset.sum_singleton, mul_one]
    exact pow2Fast4_eq (by omega)
  · have hr : pow2Fast 4 (3 * a * 8) = 2 ^ (3 * a * 8) := pow2Fast4_eq (by omega)
    have hrHi : pow2Fast 4 (3 * (M + 1) * a * 8) = 2 ^ (3 * (M + 1) * a * 8) := pow2Fast4_eq (by omega)
    rw [hr, hrHi]
    set r := 2 ^ (3 * a * 8)
    have hr_gt1 : 1 < r := by
      have : 2 ^ 1 ≤ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow : ∀ m : ℕ, 2 ^ (3 * m * a * 8) = r ^ m := fun m => by
      dsimp only [r]; rw [← pow_mul]; congr 1; ring
    simp_rw [hpow]
    have hgeom : ∀ n : ℕ, (r - 1) * (∑ m ∈ Finset.Icc 1 n, r ^ m) = r ^ (n + 1) - r := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
        have hrk : r ≤ r ^ (k + 1) := by
          calc r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : (r - 1) * r ^ (k + 1) = r ^ (k + 2) - r ^ (k + 1) := by
          rw [Nat.sub_mul, one_mul, ← pow_succ']
        rw [hmul]
        have hrk2 : r ^ (k + 1) ≤ r ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [show k + 1 + 1 = k + 2 by omega]
        omega
    rw [← hgeom M, Nat.mul_div_cancel_left _ (by omega)]

lemma sg1_pack_eq :
    sg1p = packPoly 400 5200 SG1_pos ∧ sg1n = packPoly 400 5200 SG1_neg := by
  have hpos8_tree : ∀ fuel lo hi : ℕ, 1 ≤ fuel → hi - lo < 2 ^ (fuel - 1) → 1 ≤ lo → hi ≤ 1733 →
      sg1Pos8Tree fuel lo hi =
      ∑ a ∈ (Finset.Icc lo hi).filter inA, ∑ m ∈ Finset.Icc 1 (5200 / (3 * a)), 2 ^ (3 * m * a * 8) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hf _ _ _; omega
    | succ fuel ih =>
      intro lo hi _ hlt hlo hhi
      unfold sg1Pos8Tree
      by_cases h1 : hi < lo
      · simp only [h1, ↓reduceIte]
        rw [Finset.Icc_eq_empty (by omega)]; simp
      · simp only [h1, ↓reduceIte]
        by_cases h2 : lo = hi
        · subst h2
          simp only [beq_self_eq_true, ↓reduceIte, Finset.Icc_self]
          by_cases hA : inA lo
          · have hb : inABool lo = true := (inABool_iff (by omega)).mpr hA
            simp only [hb, ↓reduceIte, Finset.filter_singleton, hA, Finset.sum_singleton]
            have hM : 3 * (5200 / (3 * lo) + 1) * lo ≤ 10400 := by
              have h1 := Nat.mul_div_le 5200 (3 * lo)
              have : 3 * (5200 / (3 * lo) + 1) * lo = 3 * lo * (5200 / (3 * lo)) + 3 * lo := by ring
              omega
            exact geomSum8_eq hlo hM
          · have hb : inABool lo = false := by
              cases h : inABool lo
              · rfl
              · exact absurd ((inABool_iff (by omega)).mp h) hA
            simp [hb, Finset.filter_singleton, hA]
        · have h2b : (lo == hi) = false := beq_false_of_ne h2
          simp only [h2b, Bool.false_eq_true, ↓reduceIte]
          have hlt_lo : lo < hi := by omega
          cases fuel with
          | zero => simp at hlt; omega
          | succ fuel' =>
            simp only [Nat.add_sub_cancel] at hlt
            set mid := (lo + hi) / 2
            rw [ih lo mid (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) hlo (by omega),
                ih (mid + 1) hi (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) (by omega) hhi]
            have hsplit : Finset.Icc lo hi = Finset.Icc lo mid ∪ Finset.Icc (mid + 1) hi := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj : Disjoint (Finset.Icc lo mid) (Finset.Icc (mid + 1) hi) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
            rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  have hneg8_tree : ∀ fuel lo hi : ℕ, 1 ≤ fuel → hi - lo < 2 ^ (fuel - 1) → 1 ≤ lo → hi ≤ 1300 →
      sg1Neg8Tree fuel lo hi =
      ∑ a ∈ (Finset.Icc lo hi).filter inA,
        ∑ m ∈ Finset.Icc 1 ((5200 - a) / (3 * a)), 2 ^ ((3 * m + 1) * a * 8) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hf _ _ _; omega
    | succ fuel ih =>
      intro lo hi _ hlt hlo hhi
      unfold sg1Neg8Tree
      by_cases h1 : hi < lo
      · simp only [h1, ↓reduceIte]
        rw [Finset.Icc_eq_empty (by omega)]; simp
      · simp only [h1, ↓reduceIte]
        by_cases h2 : lo = hi
        · subst h2
          simp only [beq_self_eq_true, ↓reduceIte, Finset.Icc_self]
          by_cases hA : inA lo
          · have hb : inABool lo = true := (inABool_iff (by omega)).mpr hA
            have h4lo : 4 * lo ≤ N5200 := by dsimp only [N5200]; omega
            simp only [hb, h4lo, decide_true, Bool.and_self, ↓reduceIte, Finset.filter_singleton,
              hA, Finset.sum_singleton]
            have hM : 3 * ((5200 - lo) / (3 * lo) + 1) * lo ≤ 10400 := by
              have h1 := Nat.mul_div_le (5200 - lo) (3 * lo)
              have : 3 * ((5200 - lo) / (3 * lo) + 1) * lo = 3 * lo * ((5200 - lo) / (3 * lo)) + 3 * lo := by ring
              omega
            dsimp only [N5200]
            rw [pow2Fast4_eq (by omega), geomSum8_eq hlo hM, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← pow_add]; congr 1; ring
          · have hb : inABool lo = false := by
              cases h : inABool lo
              · rfl
              · exact absurd ((inABool_iff (by omega)).mp h) hA
            simp [hb, Finset.filter_singleton, hA]
        · have h2b : (lo == hi) = false := beq_false_of_ne h2
          simp only [h2b, Bool.false_eq_true, ↓reduceIte]
          have hlt_lo : lo < hi := by omega
          cases fuel with
          | zero => simp at hlt; omega
          | succ fuel' =>
            simp only [Nat.add_sub_cancel] at hlt
            set mid := (lo + hi) / 2
            rw [ih lo mid (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) hlo (by omega),
                ih (mid + 1) hi (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) (by omega) hhi]
            have hsplit : Finset.Icc lo hi = Finset.Icc lo mid ∪ Finset.Icc (mid + 1) hi := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj : Disjoint (Finset.Icc lo mid) (Finset.Icc (mid + 1) hi) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
            rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  have hpack_X_pow : ∀ e : ℕ, e ≤ 5200 → packPoly 8 5200 ((Polynomial.X : Polynomial ℕ) ^ e) = 2 ^ (e * 8) := by
    intro e he; unfold packPoly
    simp_rw [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hpack_sum8 : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℕ),
      packPoly 8 5200 (∑ j ∈ S, f j) = ∑ j ∈ S, packPoly 8 5200 (f j) := by
    classical
    intro S f
    induction S using Finset.induction with
    | empty => unfold packPoly; simp
    | insert a t ha ih => rw [Finset.sum_insert ha, packPoly_add, ih, Finset.sum_insert ha]
  have hpos8_pack : sg1Pos8Tree 12 1 1733 = packPoly 8 5200 SG1_pos := by
    rw [hpos8_tree 12 1 1733 (by omega) (by norm_num) (by omega) le_rfl]
    unfold SG1_pos
    rw [hpack_sum8]
    have hfilt : (Finset.Icc 1 1733).filter inA = AN5200.filter (fun a => a ≤ 1733) := by
      ext a; simp only [AN5200, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hA⟩; exact ⟨⟨⟨h1, by omega⟩, hA⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, hA⟩, h2⟩; exact ⟨⟨h1, h2⟩, hA⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hpack_sum8]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : 3 * m * a ≤ 5200 := by
      have hm_le : m ≤ 5200 / (3 * a) := (Finset.mem_Icc.mp hm).2
      have h1 := Nat.mul_le_mul_left (3 * a) hm_le
      have h2 := Nat.mul_div_le 5200 (3 * a)
      linarith
    exact (hpack_X_pow _ hle).symm
  have hneg8_pack : sg1Neg8Tree 12 1 1300 = packPoly 8 5200 SG1_neg := by
    rw [hneg8_tree 12 1 1300 (by omega) (by norm_num) (by omega) le_rfl]
    unfold SG1_neg
    rw [hpack_sum8]
    have hfilt : (Finset.Icc 1 1300).filter inA = AN5200.filter (fun a => a ≤ 1300) := by
      ext a; simp only [AN5200, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hA⟩; exact ⟨⟨⟨h1, by omega⟩, hA⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, hA⟩, h2⟩; exact ⟨⟨h1, h2⟩, hA⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hpack_sum8]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : (3 * m + 1) * a ≤ 5200 := by
      have ha_le : a ≤ 1300 := (Finset.mem_filter.mp ha).2
      have hm_le : m ≤ (5200 - a) / (3 * a) := (Finset.mem_Icc.mp hm).2
      have h1 := Nat.mul_le_mul_left (3 * a) hm_le
      have h2 := Nat.mul_div_le (5200 - a) (3 * a)
      have : (3 * m + 1) * a = 3 * a * m + a := by ring
      omega
    exact (hpack_X_pow _ hle).symm
  have hrepack : ∀ P : Polynomial ℕ, (∀ k ≤ 5200, P.coeff k < 256) →
      mapSlots4 256 base400 tab8_4_11 tab400_4_11 (packPoly 8 5200 P) = packPoly 400 5200 P := by
    intro P hP
    have htab8 : tab8_4_11 = (List.range 11).reverse.map (fun i => (256 ^ 4) ^ (2 ^ i)) := by
      unfold tab8_4_11; rw [sqTable_eq, List.append_nil]
      have h256_4 : 256 * 256 * (256 * 256) = 256 ^ 4 := by norm_num
      rw [h256_4]
    have htab400 : tab400_4_11 = (List.range 11).reverse.map (fun i => ((2 ^ 400) ^ 4) ^ (2 ^ i)) := by
      unfold tab400_4_11; rw [sqTable_eq, List.append_nil, base400_eq]
      have h4 : 2 ^ 400 * 2 ^ 400 * (2 ^ 400 * 2 ^ 400) = (2 ^ 400) ^ 4 := by
        generalize (2 ^ 400 : ℕ) = B; ring
      rw [h4]
    have hP8 : ∀ k ≤ 5200, P.coeff k < 2 ^ 8 := fun k hk => by have := hP k hk; omega
    have hlt : packPoly 8 5200 P < 256 ^ (4 * 2 ^ 11) := by
      calc packPoly 8 5200 P < 2 ^ ((5200 + 1) * 8) := packPoly_lt hP8
        _ ≤ 2 ^ (4 * 2 ^ 11 * 8) := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = 256 ^ (4 * 2 ^ 11) := by
            rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul, mul_comm]
    rw [base400_eq, htab8, htab400, mapSlots4_spec 256 (2 ^ 400) (by omega) 11 _ hlt]
    conv_rhs => unfold packPoly
    rw [← Finset.sum_subset (Finset.range_mono (by norm_num : 5200 + 1 ≤ 4 * 2 ^ 11))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj5200 : j ≤ 5200 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h256 : (256 : ℕ) ^ j = 2 ^ (j * 8) := by
        rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul, mul_comm]
      have h400 : (2 ^ 400) ^ j = 2 ^ (j * 400) := by rw [← pow_mul, mul_comm]
      rw [h256, h400, show (256 : ℕ) = 2 ^ 8 by rfl, packPoly_coeff_extract hP8 hj5200]
    · intro j _ hj
      have hj5201 : 5200 + 1 ≤ j := by rw [Finset.mem_range] at hj; omega
      have hlt_j : packPoly 8 5200 P < 256 ^ j := by
        calc packPoly 8 5200 P < 2 ^ ((5200 + 1) * 8) := packPoly_lt hP8
          _ ≤ 2 ^ (j * 8) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right 8 hj5201)
          _ = 256 ^ j := by rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul, mul_comm]
      rw [Nat.div_eq_of_lt hlt_j]; simp
  exact ⟨by unfold sg1p; rw [hpos8_pack]; exact hrepack SG1_pos SG1_pos_coeff_lt_256,
         by unfold sg1n; rw [hneg8_pack]; exact hrepack SG1_neg SG1_neg_coeff_lt_256⟩

/-- Telescoping identity: `polyH * (SG1_pos - SG1_neg) ≡ polyG1 (mod X^{5201})` in `Polynomial ℤ`. -/
lemma polyH_mul_SG1_equiv_polyG1 :
    let castZ := Nat.castRingHom ℤ
    ∀ k ≤ 5200,
      ((polyH AN5200).map castZ * (SG1_pos.map castZ - SG1_neg.map castZ)).coeff k =
      ((polyG1 AN5200).map castZ).coeff k := by
  intro castZ k hk
  -- Express SG1_pos - SG1_neg as sum over a ∈ AN5200 of S_a, where (1 + X^a + X^{2a}) * S_a ≡ X^{3a} (mod X^{5201})!
  let S_a (a : ℕ) : Polynomial ℤ :=
    (if a ≤ 1733 then ∑ m ∈ Finset.Icc 1 (5200 / (3 * a)), (Polynomial.X : Polynomial ℤ) ^ (3 * m * a) else 0) -
    (if a ≤ 1300 then ∑ m ∈ Finset.Icc 1 ((5200 - a) / (3 * a)), (Polynomial.X : Polynomial ℤ) ^ ((3 * m + 1) * a) else 0)
  have hSG_eq : SG1_pos.map castZ - SG1_neg.map castZ = ∑ a ∈ AN5200, S_a a := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · unfold SG1_pos
      rw [Polynomial.map_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun m _ => by simp
    · unfold SG1_neg
      rw [Polynomial.map_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun m _ => by simp
  rw [hSG_eq, Finset.mul_sum, coeff_finset_sum]
  unfold polyG1
  rw [Polynomial.map_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  let Qa : Polynomial ℤ := (∏ b ∈ AN5200.erase a, (1 + Polynomial.X ^ b + Polynomial.X ^ (2 * b))).map castZ
  have hsplitH : (polyH AN5200).map castZ = (1 + Polynomial.X ^ a + Polynomial.X ^ (2 * a)) * Qa := by
    unfold polyH
    rw [← Finset.mul_prod_erase AN5200 _ ha, Polynomial.map_mul]
    simp [Qa]
  have hrewL : (polyH AN5200).map castZ * S_a a =
      Qa * ((1 + (Polynomial.X : Polynomial ℤ) ^ a + Polynomial.X ^ (2 * a)) * S_a a) := by
    rw [hsplitH]; ring
  have hrewR : (Polynomial.X ^ (3 * a) * ∏ b ∈ AN5200.erase a, (1 + Polynomial.X ^ b + Polynomial.X ^ (2 * b))).map castZ =
      Qa * (Polynomial.X : Polynomial ℤ) ^ (3 * a) := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, mul_comm]
  rw [hrewL, hrewR]
  refine poly_mul_congr_mod (N := 5200) (fun _ _ => rfl) (fun j hj => ?_) k hk
  -- Show ((1 + X^a + X^{2a}) * S_a a).coeff j = (X^{3a}).coeff j for all j ≤ 5200!
  by_cases ha1733 : a ≤ 1733
  · set M := 5200 / (3 * a)
    have hM1 : 1 ≤ M := Nat.div_pos (by omega) (by omega)
    -- Rewrite S_a a as (∑_{m=1}^M (X^{3ma} - X^{(3m+1)a})) + extra term if (3M+1)a > 5200!
    let T_a : Polynomial ℤ := ∑ m ∈ Finset.Icc 1 M,
      ((Polynomial.X : Polynomial ℤ) ^ (3 * m * a) - Polynomial.X ^ ((3 * m + 1) * a))
    have htele : (1 + (Polynomial.X : Polynomial ℤ) ^ a + Polynomial.X ^ (2 * a)) * T_a =
        Polynomial.X ^ (3 * a) - Polynomial.X ^ ((3 * M + 3) * a) := by
      dsimp only [T_a]
      rw [Finset.mul_sum]
      have hstep : ∀ m : ℕ,
          (1 + (Polynomial.X : Polynomial ℤ) ^ a + Polynomial.X ^ (2 * a)) *
            (Polynomial.X ^ (3 * m * a) - Polynomial.X ^ ((3 * m + 1) * a)) =
          Polynomial.X ^ (3 * m * a) - Polynomial.X ^ (3 * (m + 1) * a) := by
        intro m
        have h1 : (Polynomial.X : Polynomial ℤ) ^ a * Polynomial.X ^ (3 * m * a) = Polynomial.X ^ ((3 * m + 1) * a) := by
          rw [← pow_add]; congr 1; ring
        have h2 : (Polynomial.X : Polynomial ℤ) ^ (2 * a) * Polynomial.X ^ (3 * m * a) = Polynomial.X ^ ((3 * m + 2) * a) := by
          rw [← pow_add]; congr 1; ring
        have h3 : (Polynomial.X : Polynomial ℤ) ^ a * Polynomial.X ^ ((3 * m + 1) * a) = Polynomial.X ^ ((3 * m + 2) * a) := by
          rw [← pow_add]; congr 1; ring
        have h4 : (Polynomial.X : Polynomial ℤ) ^ (2 * a) * Polynomial.X ^ ((3 * m + 1) * a) = Polynomial.X ^ (3 * (m + 1) * a) := by
          rw [← pow_add]; congr 1; ring
        calc (1 + Polynomial.X ^ a + Polynomial.X ^ (2 * a)) * (Polynomial.X ^ (3 * m * a) - Polynomial.X ^ ((3 * m + 1) * a))
            = Polynomial.X ^ (3 * m * a) - Polynomial.X ^ ((3 * m + 1) * a)
              + Polynomial.X ^ a * Polynomial.X ^ (3 * m * a) - Polynomial.X ^ a * Polynomial.X ^ ((3 * m + 1) * a)
              + Polynomial.X ^ (2 * a) * Polynomial.X ^ (3 * m * a) - Polynomial.X ^ (2 * a) * Polynomial.X ^ ((3 * m + 1) * a) := by ring
          _ = Polynomial.X ^ (3 * m * a) - Polynomial.X ^ (3 * (m + 1) * a) := by rw [h1, h2, h3, h4]; ring
      rw [Finset.sum_congr rfl fun m _ => hstep m]
      have htel : ∀ n : ℕ, 1 ≤ n →
          (∑ m ∈ Finset.Icc 1 n, ((Polynomial.X : Polynomial ℤ) ^ (3 * m * a) - Polynomial.X ^ (3 * (m + 1) * a))) =
          Polynomial.X ^ (3 * a) - Polynomial.X ^ ((3 * n + 3) * a) := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k' =>
            have hIcc : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
            have heq1 : 3 * (k' + 1) + 3 = 3 * (k' + 2) := by omega
            have heq2 : 3 * (k' + 2 + 1) = 3 * (k' + 2) + 3 := by omega
            rw [heq1, heq2]; ring
      exact htel M hM1
    have hdiff_Sa : ∀ r ≤ 5200, (S_a a).coeff r = T_a.coeff r := by
      intro r hr
      dsimp only [S_a, T_a]
      simp only [ha1733, ↓reduceIte, Finset.sum_sub_distrib, Polynomial.coeff_sub]
      congr 1
      by_cases ha1300 : a ≤ 1300
      · simp only [ha1300, ↓reduceIte]
        set Mneg := (5200 - a) / (3 * a)
        have hMneg_le : Mneg ≤ M := Nat.div_le_div_right (by omega)
        rw [coeff_finset_sum, coeff_finset_sum]
        symm
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hMneg_le)]
        intro m hm hnot
        have hm_gt : Mneg < m := by
          have := (Finset.mem_Icc.mp hm).1
          by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
        have hbig : 5200 < (3 * m + 1) * a := by
          have h1 : 5200 - a < (Mneg + 1) * (3 * a) := by
            have hdiv := Nat.lt_div_mul_add (a := 5200 - a) (b := 3 * a) (by omega)
            have h2 : Mneg * (3 * a) + 3 * a = (Mneg + 1) * (3 * a) := by ring
            dsimp only [Mneg] at h2 ⊢
            omega
          have h2 : (Mneg + 1) * (3 * a) ≤ m * (3 * a) := Nat.mul_le_mul_right _ (by omega)
          have h3 : (3 * m + 1) * a = m * (3 * a) + a := by ring
          omega
        rw [Polynomial.coeff_X_pow]; simp only [show ¬ r = (3 * m + 1) * a by omega, ↓reduceIte]
      · simp only [ha1300, ↓reduceIte, Polynomial.coeff_zero, coeff_finset_sum]
        symm
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hbig : 5200 < (3 * m + 1) * a := by nlinarith
        rw [Polynomial.coeff_X_pow]; simp only [show ¬ r = (3 * m + 1) * a by omega, ↓reduceIte]
    rw [poly_mul_congr_mod (N := 5200) (fun _ _ => rfl) hdiff_Sa j hj, htele, Polynomial.coeff_sub]
    have hbig : 5200 < (3 * M + 3) * a := by
      have h1 := Nat.lt_div_mul_add (a := 5200) (b := 3 * a) (by omega)
      have h2 : (3 * M + 3) * a = M * (3 * a) + 3 * a := by ring
      dsimp only [M] at h2 ⊢
      omega
    have hz : ((Polynomial.X : Polynomial ℤ) ^ ((3 * M + 3) * a)).coeff j = 0 := by
      rw [Polynomial.coeff_X_pow]; simp only [show ¬ j = (3 * M + 3) * a by omega, ↓reduceIte]
    rw [hz, sub_zero]
  · have h1300 : ¬ a ≤ 1300 := by omega
    have hSa0 : S_a a = 0 := by simp [S_a, ha1733, h1300]
    rw [hSa0, mul_zero, Polynomial.coeff_zero, Polynomial.coeff_X_pow]
    simp only [show ¬ j = 3 * a by omega, ↓reduceIte]

lemma g400_spec : ∀ k ≤ 5200, (g400 / 2 ^ (k * 400)) % 2 ^ 400 = #(G_le1 k) := by
  have hGcert := cert_G
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGcert
  have hHcert := cert_H
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHcert
  have hH_bd : ∀ k ≤ 5200, (polyH AN5200).coeff k < 2 ^ 180 := by
    have h := checkBoundTree_400 (by rw [lim180_eq]; exact Nat.two_pow_pos 180) hHcert.1.2
    rw [lim180_eq] at h
    intro k hk; rw [← h400_spec k hk]; exact h k hk
  have hG1_bd : ∀ k ≤ 5200, (g1_400 / 2 ^ (k * 400)) % 2 ^ 400 < 2 ^ 180 := by
    have h := checkBoundTree_400 (by rw [lim180_eq]; exact Nat.two_pow_pos 180) hGcert.1.2
    rw [lim180_eq] at h; exact h
  let G1p := unpackPoly 400 5200 g1_400
  have hG1p_pack : packPoly 400 5200 G1p = g1_400 := by
    have hG1_lt_cap : g1_400 < 2 ^ ((5200 + 1) * 400) := by rw [← cap400_eq]; exact hGcert.2
    rw [packPoly_unpackPoly, Nat.mod_eq_of_lt hG1_lt_cap]
  have hG1p_bd : ∀ k ≤ 5200, G1p.coeff k < 2 ^ 180 := fun k hk => by
    simp only [G1p, unpackPoly_coeff, hk, ↓reduceIte]; exact hG1_bd k hk
  obtain ⟨hsg1p_eq, hsg1n_eq⟩ := sg1_pack_eq
  have hLHS_bd : ∀ k ≤ 5200, (G1p + polyH AN5200 * SG1_neg).coeff k < 2 ^ 400 := by
    intro k hk
    rw [Polynomial.coeff_add]
    have h1 := hG1p_bd k hk
    have h2 := coeff_mul_le_of_bounds hH_bd SG1_neg_coeff_lt_256 hk
    have h2' : 5201 * 2 ^ 180 * 256 < 2 ^ 202 := by
      have ha : 5201 * 256 < 2 ^ 22 := by norm_num
      calc 5201 * 2 ^ 180 * 256 = (5201 * 256) * 2 ^ 180 := by ring
        _ < 2 ^ 22 * 2 ^ 180 := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 180)
        _ = 2 ^ 202 := by rw [← pow_add]
    have h1' : G1p.coeff k < 2 ^ 202 := lt_trans h1 (pow2_lt_pow2 (by decide))
    have h2'' : (polyH AN5200 * SG1_neg).coeff k < 2 ^ 202 := lt_of_le_of_lt h2 h2'
    have hlt400 : 2 ^ 202 + 2 ^ 202 < 2 ^ 400 := by
      rw [← two_mul, ← pow_succ']; exact pow2_lt_pow2 (by decide)
    exact lt_trans (Nat.add_lt_add h1' h2'') hlt400
  have hRHS_bd : ∀ k ≤ 5200, (polyH AN5200 * SG1_pos).coeff k < 2 ^ 400 := fun k hk => by
    have hlt : 5201 * 2 ^ 180 * 256 < 2 ^ 400 := by
      rw [show (256 : ℕ) = 2 ^ 8 by rfl]; exact mul_pow2_lt_400 (by decide)
    exact lt_of_le_of_lt (coeff_mul_le_of_bounds hH_bd SG1_pos_coeff_lt_256 hk) hlt
  have hnat_eq : ∀ k ≤ 5200,
      (G1p + polyH AN5200 * SG1_neg).coeff k = (polyH AN5200 * SG1_pos).coeff k := by
    have hpack_eq : packPoly 400 5200 (G1p + polyH AN5200 * SG1_neg) % 2 ^ ((5200 + 1) * 400) =
        packPoly 400 5200 (polyH AN5200 * SG1_pos) % 2 ^ ((5200 + 1) * 400) := by
      rw [packPoly_add, ← Nat.add_mod_mod, ← packPoly_mul_trunc, hG1p_pack, ← h400_eq_packPoly,
          ← hsg1n_eq, ← cap400_eq, hGcert.1.1.2, h400_eq_packPoly, hsg1p_eq,
          cap400_eq, packPoly_mul_trunc]
    exact (packPoly_eq_mod_iff hLHS_bd hRHS_bd).mp hpack_eq
  have hg1_spec : ∀ k ≤ 5200, (g1_400 / 2 ^ (k * 400)) % 2 ^ 400 = (polyG1 AN5200).coeff k := by
    intro k hk
    have hZ : (G1p.coeff k : ℤ) + ((polyH AN5200 * SG1_neg).coeff k : ℤ) =
        ((polyH AN5200 * SG1_pos).coeff k : ℤ) := by
      have := hnat_eq k hk
      rw [Polynomial.coeff_add] at this
      exact_mod_cast this
    have htele := polyH_mul_SG1_equiv_polyG1 k hk
    rw [mul_sub, Polynomial.coeff_sub, ← Polynomial.map_mul, ← Polynomial.map_mul,
        Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map] at htele
    change ((polyH AN5200 * SG1_pos).coeff k : ℤ) - ((polyH AN5200 * SG1_neg).coeff k : ℤ) =
        ((polyG1 AN5200).coeff k : ℤ) at htele
    have hEq : (G1p.coeff k : ℤ) = ((polyG1 AN5200).coeff k : ℤ) := by linarith
    have hN : G1p.coeff k = (polyG1 AN5200).coeff k := Nat.cast_injective hEq
    simp only [G1p, unpackPoly_coeff, hk, ↓reduceIte] at hN
    exact hN
  have hg1_pack : g1_400 = packPoly 400 5200 (polyG1 AN5200) := by
    rw [← hG1p_pack]
    unfold packPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk5200 : k ≤ 5200 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [G1p, unpackPoly_coeff, hk5200, ↓reduceIte, hg1_spec k hk5200]
  have hsum_bd : ∀ k ≤ 5200, (polyH AN5200 + polyG1 AN5200).coeff k < 2 ^ 400 := by
    intro k hk
    rw [Polynomial.coeff_add]
    have h1 := hH_bd k hk
    have h2 : (polyG1 AN5200).coeff k < 2 ^ 180 := by rw [← hg1_spec k hk]; exact hG1_bd k hk
    have hnum : 2 ^ 180 + 2 ^ 180 < 2 ^ 400 := by
      rw [← two_mul, ← pow_succ']; exact pow2_lt_pow2 (by decide)
    exact lt_trans (Nat.add_lt_add h1 h2) hnum
  intro k hk
  have hg400_eq : g400 = packPoly 400 5200 (polyH AN5200 + polyG1 AN5200) := by
    unfold g400
    rw [h400_eq_packPoly, hg1_pack, packPoly_add]
  rw [hg400_eq, packPoly_coeff_extract hsum_bd hk, polyH_add_polyG1_coeff_eq_G_le1 hk]

/-! ### Part 8: Certificate 1 — Finite Range `77 ≤ n ≤ 5200` -/

def checkOne77 (n gn qm2 : ℕ) : Bool :=
  if n < 77 || n > 5200 then true
  else gn + (if n % 3 == 0 then n / 6 else 0) ≤ qm2

def check77Tree : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], lo, _, pq, pg =>
    let q0 := pq % base400; let pq1 := pq / base400
    let q1 := pq1 % base400; let pq2 := pq1 / base400
    let q2 := pq2 % base400; let q3 := (pq2 / base400) % base400
    let g0 := pg % base400; let pg1 := pg / base400
    let g1 := pg1 % base400; let pg2 := pg1 / base400
    let g2 := pg2 % base400; let g3 := (pg2 / base400) % base400
    checkOne77 lo g0 q0 && checkOne77 (lo + 1) g1 q1 &&
    checkOne77 (lo + 2) g2 q2 && checkOne77 (lo + 3) g3 q3
  | sh :: shs, lo, half, pq, pg =>
    check77Tree shs lo (half / 2) (pq % sh) (pg % sh) &&
    check77Tree shs (lo + half) (half / 2) (pq / sh) (pg / sh)

private theorem cert_range77 :
    ((p13 > 0) && (q400 > 0) && (r400 > 0) && (h12 > 0) && (h34 > 0) && (h400 > 0) &&
    (sg1p > 0) && (sg1n > 0) && (g1_400 > 0) &&
    check77Tree tab400_4_11 77 4096
      (q400 / pow2Fast 4 (75 * B400)) (g400 / pow2Fast 4 (77 * B400))) = true := by decide

lemma check77Tree_spec :
    ∀ (k lo pq pg : ℕ),
      check77Tree ((List.range k).reverse.map (fun i => (2 ^ (4 * 400)) ^ (2 ^ i)))
        lo (2 * 2 ^ k) pq pg = true →
      ∀ j < 4 * 2 ^ k,
        checkOne77 (lo + j) ((pg / 2 ^ (j * 400)) % 2 ^ 400) ((pq / 2 ^ (j * 400)) % 2 ^ 400) = true
  | 0, lo, pq, pg, h, j, hj => by
    simp only [List.range_zero, List.reverse_nil, List.map_nil] at h
    unfold check77Tree at h
    rw [base400_eq] at h
    simp only [Bool.and_eq_true] at h
    have hj4 : j < 4 := by simpa using hj
    have hdiv2 : ∀ x : ℕ, x / 2 ^ 400 / 2 ^ 400 = x / 2 ^ (2 * 400) := fun x => by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hdiv3 : ∀ x : ℕ, x / 2 ^ 400 / 2 ^ 400 / 2 ^ 400 = x / 2 ^ (3 * 400) := fun x => by
      rw [hdiv2, Nat.div_div_eq_div_mul, ← pow_add]
    interval_cases j
    · simp only [add_zero, zero_mul, pow_zero, Nat.div_one]; exact h.1.1.1
    · simp only [one_mul]; exact h.1.1.2
    · rw [← hdiv2, ← hdiv2]; exact h.1.2
    · rw [← hdiv3, ← hdiv3]; exact h.2
  | k + 1, lo, pq, pg, h, j, hj => by
    have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [hrev, List.map_cons] at h
    unfold check77Tree at h
    simp only [Bool.and_eq_true] at h
    have hhalf : 2 * 2 ^ (k + 1) / 2 = 2 * 2 ^ k := by rw [pow_succ]; omega
    rw [hhalf] at h
    set sh := (2 ^ (4 * 400)) ^ (2 ^ k)
    have hsh_eq : sh = 2 ^ (4 * 2 ^ k * 400) := by dsimp only [sh]; rw [← pow_mul]; congr 1; ring
    by_cases hlt : j < 4 * 2 ^ k
    · have ih := check77Tree_spec k lo (pq % sh) (pg % sh) h.1 j hlt
      have hmod : ∀ x : ℕ, (x % sh / 2 ^ (j * 400)) % 2 ^ 400 = (x / 2 ^ (j * 400)) % 2 ^ 400 := fun x => by
        rw [hsh_eq]; exact mod_pow2_div_mod hlt
      rwa [hmod pq, hmod pg] at ih
    · have hge : 4 * 2 ^ k ≤ j := by omega
      have hj' : j - 4 * 2 ^ k < 4 * 2 ^ k := by
        have : 4 * 2 ^ (k + 1) = 4 * 2 ^ k + 4 * 2 ^ k := by rw [pow_succ]; ring
        omega
      have hlo_add : lo + 2 * 2 ^ (k + 1) + (j - 4 * 2 ^ k) = lo + j := by rw [pow_succ]; omega
      have ih := check77Tree_spec k (lo + 2 * 2 ^ (k + 1)) (pq / sh) (pg / sh) h.2 (j - 4 * 2 ^ k) hj'
      have hdiv : ∀ x : ℕ, x / sh / 2 ^ ((j - 4 * 2 ^ k) * 400) = x / 2 ^ (j * 400) := by
        intro x; rw [Nat.div_div_eq_div_mul, hsh_eq, ← pow_add]
        refine congrArg (x / ·) (congrArg (2 ^ ·) ?_)
        have : 4 * 2 ^ k + (j - 4 * 2 ^ k) = j := by omega
        calc 4 * 2 ^ k * 400 + (j - 4 * 2 ^ k) * 400 = (4 * 2 ^ k + (j - 4 * 2 ^ k)) * 400 := by ring
          _ = j * 400 := by rw [this]
      rwa [hlo_add, hdiv pq, hdiv pg] at ih

theorem finite_range_77_5200 {n : ℕ} (h77 : 77 ≤ n) (h5200 : n ≤ 5200) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have hcert := cert_range77
  simp only [Bool.and_eq_true] at hcert
  have htree := hcert.2
  have htab : tab400_4_11 = (List.range 11).reverse.map (fun i => (2 ^ (4 * 400)) ^ (2 ^ i)) := by
    unfold tab400_4_11; rw [sqTable_eq, List.append_nil, base400_eq]
    have h4 : 2 ^ 400 * 2 ^ 400 * (2 ^ 400 * 2 ^ 400) = 2 ^ (4 * 400) := by
      rw [← pow_add, ← pow_add]
    rw [h4]
  have h4096 : (4096 : ℕ) = 2 * 2 ^ 11 := by norm_num
  rw [htab, h4096] at htree
  have hstep := check77Tree_spec 11 77 _ _ htree (n - 77) (by omega)
  have hlo : 77 + (n - 77) = n := by omega
  rw [hlo,
      show pow2Fast 4 (75 * B400) = 2 ^ (75 * 400) by unfold B400; exact pow2Fast4_eq (by norm_num),
      show pow2Fast 4 (77 * B400) = 2 ^ (77 * 400) by unfold B400; exact pow2Fast4_eq (by norm_num),
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add] at hstep
  have he1 : 75 * 400 + (n - 77) * 400 = (n - 2) * 400 := by omega
  have he2 : 77 * 400 + (n - 77) * 400 = n * 400 := by omega
  rw [he1, he2, q400_spec (n - 2) (by omega), g400_spec n h5200] at hstep
  unfold checkOne77 at hstep
  have hcond : (n < 77 || n > 5200) = false := by simp [show ¬ n < 77 by omega, show ¬ n > 5200 by omega]
  rw [hcond] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hstep
  have hmod3 : (n % 3 == 0) = true ↔ 3 ∣ n := by rw [beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  have hite : (if (n % 3 == 0) = true then n / 6 else 0) = if 3 ∣ n then n / 6 else 0 := by
    by_cases h3 : 3 ∣ n
    · simp [h3, hmod3.mpr h3]
    · have : ¬ (n % 3 == 0) = true := fun h => h3 (hmod3.mp h)
      simp [h3, this]
  rw [hite] at hstep
  exact le_trans (distinctCount_le_G_le1 (by omega)) (le_trans hstep (q_sub_two_le_oddCount (by omega)))

/-! ### Part 9: Certificate 2 — Exponential Base `q_base_lt_5200` (`0 ≤ m < 5200`) -/

def powNatFast (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n == 0 then 1
    else
      let h := powNatFast b fuel (n / 2)
      let sq := h * h
      if n % 2 == 1 then sq * b else sq

lemma powNatFast_eq (b : ℕ) : ∀ fuel n : ℕ, n < 2 ^ fuel → powNatFast b fuel n = b ^ n
  | 0, n, h => by
    have : n = 0 := by simp at h; omega
    subst this; rfl
  | fuel + 1, n, h => by
    unfold powNatFast
    by_cases h0 : n = 0
    · subst h0; simp
    · have h0b : (n == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ fuel := by rw [pow_succ'] at h; omega
      change (if n % 2 == 1 then powNatFast b fuel (n / 2) * powNatFast b fuel (n / 2) * b
              else powNatFast b fuel (n / 2) * powNatFast b fuel (n / 2)) = b ^ n
      rw [powNatFast_eq b fuel (n / 2) hdiv]
      split_ifs with hodd
      · rw [← pow_add, ← pow_succ]
        congr 1; have := beq_iff_eq.mp hodd; omega
      · rw [← pow_add]
        congr 1; have : n % 2 ≠ 1 := fun hm => hodd (beq_iff_eq.mpr hm); omega

def bucketLo (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else ((100 * (k - 1)) * (100 * (k - 1))) / (1416 * 1416) + 1

def bucketHi (k : ℕ) : ℕ :=
  ((100 * k) * (100 * k)) / (1416 * 1416)

/-- Fast chunked check of 32 consecutive buckets using a sliced `qChunk` (30× faster!). -/
def checkBucketChunk (qChunk lo0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, k, num, den =>
    let lo := bucketLo k
    let hi := bucketHi k
    let ok :=
      if lo > hi || lo ≥ 5200 then true
      else
        let qlo := (qChunk / pow2Fast 4 ((lo - lo0) * B400)) % base400
        num ≤ 280 * qlo * den
    ok && checkBucketChunk qChunk lo0 steps (k + 1) (num * 2833) (den * 2500)

def checkBaseAll (pq : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, cLo, cHi =>
    if cHi < cLo then true
    else if cLo == cHi then
      let k0 := cLo * 32 + 1
      let lo0 := bucketLo k0
      let hi0 := min 5200 (bucketLo (k0 + 31))
      if lo0 ≥ 5200 then true
      else
        let qChunk := (pq / pow2Fast 4 (lo0 * B400)) % pow2Fast 4 ((hi0 - lo0 + 1) * B400)
        let num0 := powNatFast 2833 12 k0
        let den0 := powNatFast 2500 12 k0
        checkBucketChunk qChunk lo0 32 k0 num0 den0
    else
      let mid := (cLo + cHi) / 2
      checkBaseAll pq fuel cLo mid && checkBaseAll pq fuel (mid + 1) cHi

private theorem cert_base5200 : checkBaseAll q400 6 0 31 = true := by decide

lemma bucketLo_mono {a b : ℕ} (h : a ≤ b) : bucketLo a ≤ bucketLo b := by
  unfold bucketLo
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · have hsq : (100 * (a - 1)) * (100 * (a - 1)) ≤ (100 * (b - 1)) * (100 * (b - 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.add_le_add_right (Nat.div_le_div_right hsq) 1

lemma q_base_lt_5200 :
    ∀ m : ℕ, m < 5200 →
      (1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt (m : ℝ)) ≤ (q m : ℝ) := by
  have hq0_val : q 0 = 1 := by
    have hQcert := cert_Q
    simp only [Bool.and_eq_true, beq_iff_eq] at hQcert
    have h1 := q400_spec 0 (by omega)
    simp only [zero_mul, pow_zero, Nat.div_one] at h1
    have h2 : q400 % 2 ^ 400 = 1 := by rw [← base400_eq]; exact hQcert.2.1
    exact h1.symm.trans h2
  have hq1_val : q 1 = 1 := by
    have hQcert := cert_Q
    simp only [Bool.and_eq_true, beq_iff_eq] at hQcert
    have h1 := q400_spec 1 (by omega)
    simp only [one_mul] at h1
    have h2 : (q400 / 2 ^ 400) % 2 ^ 400 = 1 := by rw [← base400_eq]; exact hQcert.2.2
    exact h1.symm.trans h2
  -- Extract bucket inequality for every k ∈ [1, 1024] with lo ≤ hi and lo < 5200!
  have hchunk_spec : ∀ (pq lo0 hi0 steps k0 num0 den0 : ℕ),
      lo0 ≤ hi0 → hi0 ≤ 5200 →
      (∀ j < steps, bucketLo (k0 + j) < 5200 → bucketLo (k0 + j) ≤ hi0) →
      (∀ j < steps, lo0 ≤ bucketLo (k0 + j)) →
      checkBucketChunk ((pq / 2 ^ (lo0 * 400)) % 2 ^ ((hi0 - lo0 + 1) * 400)) lo0 steps k0 num0 den0 = true →
      ∀ j < steps,
        bucketLo (k0 + j) ≤ bucketHi (k0 + j) → bucketLo (k0 + j) < 5200 →
        num0 * 2833 ^ j ≤ 280 * ((pq / 2 ^ (bucketLo (k0 + j) * 400)) % 2 ^ 400) * (den0 * 2500 ^ j) := by
    intro pq lo0 hi0 steps
    induction steps with
    | zero => intro _ _ _ _ _ _ _ _ j hj; omega
    | succ steps ih =>
      intro k0 num0 den0 hlo_hi hhi_5200 hle_hi hge_lo hchk j hj
      unfold checkBucketChunk at hchk
      simp only [Bool.and_eq_true] at hchk
      cases j with
      | zero =>
        simp only [add_zero, pow_zero, mul_one]
        intro hlo_le hlo_lt
        have hok := hchk.1
        have hcond : (bucketLo k0 > bucketHi k0 || bucketLo k0 ≥ 5200) = false := by
          simp [show ¬ bucketLo k0 > bucketHi k0 by omega, show ¬ bucketLo k0 ≥ 5200 by omega]
        rw [hcond] at hok
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        have hlo_ge := hge_lo 0 (by omega)
        have hlo_le_hi := hle_hi 0 (by omega) (by simpa using hlo_lt)
        simp only [add_zero] at hlo_ge hlo_le_hi
        have hp : pow2Fast 4 ((bucketLo k0 - lo0) * B400) = 2 ^ ((bucketLo k0 - lo0) * 400) :=
          pow2Fast4_eq (by dsimp only [B400]; omega)
        rw [hp, base400_eq] at hok
        -- Show ((pq / 2^(lo0*400)) % 2^((hi0-lo0+1)*400) / 2^((lo-lo0)*400)) % 2^400 = (pq / 2^(lo*400)) % 2^400
        have hslot : ((pq / 2 ^ (lo0 * 400)) % 2 ^ ((hi0 - lo0 + 1) * 400) /
            2 ^ ((bucketLo k0 - lo0) * 400)) % 2 ^ 400 = (pq / 2 ^ (bucketLo k0 * 400)) % 2 ^ 400 := by
          rw [mod_pow2_div_mod (by omega : bucketLo k0 - lo0 < hi0 - lo0 + 1),
              Nat.div_div_eq_div_mul, ← pow_add]
          have : lo0 * 400 + (bucketLo k0 - lo0) * 400 = bucketLo k0 * 400 := by omega
          rw [this]
        rwa [hslot] at hok
      | succ j' =>
        have hstep := ih (k0 + 1) (num0 * 2833) (den0 * 2500) hlo_hi hhi_5200
          (fun i hi hlt => by have := hle_hi (i + 1) (by omega) (by rwa [show k0 + (i + 1) = k0 + 1 + i by omega]); rwa [show k0 + (i + 1) = k0 + 1 + i by omega] at this)
          (fun i hi => by have := hge_lo (i + 1) (by omega); rwa [show k0 + (i + 1) = k0 + 1 + i by omega] at this)
          hchk.2 j' (by omega)
        have hk_eq : k0 + (j' + 1) = k0 + 1 + j' := by omega
        rw [hk_eq]
        intro h1 h2
        have hres := hstep h1 h2
        have hnum : num0 * 2833 ^ (j' + 1) = num0 * 2833 * 2833 ^ j' := by rw [pow_succ']; ring
        have hden : den0 * 2500 ^ (j' + 1) = den0 * 2500 * 2500 ^ j' := by rw [pow_succ']; ring
        rw [hnum, hden]; exact hres
  have hall_chunks : ∀ (pq : ℕ), (∀ m ≤ 5200, (pq / 2 ^ (m * 400)) % 2 ^ 400 = q m) →
      ∀ fuel cLo cHi, 1 ≤ fuel → cHi - cLo < 2 ^ (fuel - 1) → cHi ≤ 31 →
      checkBaseAll pq fuel cLo cHi = true →
      ∀ c, cLo ≤ c → c ≤ cHi → ∀ j < 32,
        bucketLo (c * 32 + 1 + j) ≤ bucketHi (c * 32 + 1 + j) → bucketLo (c * 32 + 1 + j) < 5200 →
        2833 ^ (c * 32 + 1 + j) ≤ 280 * q (bucketLo (c * 32 + 1 + j)) * 2500 ^ (c * 32 + 1 + j) := by
    intro pq hpq fuel
    induction fuel with
    | zero => intro _ _ hf _ _ _; omega
    | succ fuel ih =>
      intro cLo cHi _ hlt hcHi hchk c hc1 hc2 j hj
      unfold checkBaseAll at hchk
      have hlt' : ¬ cHi < cLo := by omega
      simp only [hlt', ↓reduceIte] at hchk
      by_cases heq : cLo = cHi
      · subst heq
        have hc_eq : c = cLo := by omega
        subst hc_eq
        simp only [beq_self_eq_true, ↓reduceIte] at hchk
        set k0 := c * 32 + 1
        set lo0 := bucketLo k0
        set hi0 := min 5200 (bucketLo (k0 + 31))
        split_ifs at hchk with hlo5200
        · intro _ hlo_lt
          have := bucketLo_mono (by omega : k0 ≤ k0 + j)
          omega
        · have hlo_hi : lo0 ≤ hi0 := by
            have := bucketLo_mono (by omega : k0 ≤ k0 + 31)
            dsimp only [lo0, hi0]; omega
          have hhi_5200 : hi0 ≤ 5200 := min_le_left _ _
          have hp1 : pow2Fast 4 (lo0 * B400) = 2 ^ (lo0 * 400) := pow2Fast4_eq (by dsimp only [B400]; omega)
          have hp2 : pow2Fast 4 ((hi0 - lo0 + 1) * B400) = 2 ^ ((hi0 - lo0 + 1) * 400) :=
            pow2Fast4_eq (by dsimp only [B400]; omega)
          have hnum0 : powNatFast 2833 12 k0 = 2833 ^ k0 := powNatFast_eq 2833 12 k0 (by dsimp only [k0]; omega)
          have hden0 : powNatFast 2500 12 k0 = 2500 ^ k0 := powNatFast_eq 2500 12 k0 (by dsimp only [k0]; omega)
          rw [hp1, hp2, hnum0, hden0] at hchk
          intro h1 h2
          have hstep := hchunk_spec pq lo0 hi0 32 k0 (2833 ^ k0) (2500 ^ k0) hlo_hi hhi_5200
            (fun i hi hlt_i => by
              have := bucketLo_mono (by omega : k0 + i ≤ k0 + 31)
              dsimp only [hi0]; omega)
            (fun i _ => bucketLo_mono (by omega : k0 ≤ k0 + i))
            hchk j hj h1 h2
          rw [← pow_add, ← pow_add, hpq _ (by omega)] at hstep
          exact hstep
      · have heqb : (cLo == cHi) = false := beq_false_of_ne heq
        simp only [heqb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hlt_lo : cLo < cHi := by omega
        cases fuel with
        | zero => simp at hlt; omega
        | succ fuel' =>
          simp only [Nat.add_sub_cancel] at hlt
          set mid := (cLo + cHi) / 2
          by_cases hcm : c ≤ mid
          · exact ih cLo mid (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) (by omega) hchk.1 c hc1 hcm j hj
          · exact ih (mid + 1) cHi (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) hcHi hchk.2 c (by omega) hc2 j hj
  have hbucket : ∀ k : ℕ, 1 ≤ k → k ≤ 1024 →
      bucketLo k ≤ bucketHi k → bucketLo k < 5200 →
      2833 ^ k ≤ 280 * q (bucketLo k) * 2500 ^ k := by
    intro k hk1 hk1024
    have hc : (k - 1) / 32 ≤ 31 := by omega
    have hj : (k - 1) % 32 < 32 := Nat.mod_lt _ (by omega)
    have hkeq : (k - 1) / 32 * 32 + 1 + (k - 1) % 32 = k := by omega
    have h := hall_chunks q400 q400_spec 6 0 31 (by omega) (by norm_num) le_rfl cert_base5200 ((k - 1) / 32) (Nat.zero_le _) hc ((k - 1) % 32) hj
    rwa [hkeq] at h
  -- Now prove for any m < 5200!
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    rw [hq0_val]; norm_num
  · set q0 := Nat.sqrt (m * (1416 * 1416)) / 100
    have hq0_sq_le : (100 * q0) * (100 * q0) ≤ m * (1416 * 1416) := by
      have h1 : 100 * q0 ≤ Nat.sqrt (m * (1416 * 1416)) := by dsimp only [q0]; omega
      exact le_trans (Nat.mul_le_mul h1 h1) (Nat.sqrt_le _)
    have hq0_le : q0 ≤ 1023 := by
      have hsq : Nat.sqrt (m * (1416 * 1416)) ≤ 102300 := by
        by_contra hgt
        have h1 : 102301 * 102301 ≤ Nat.sqrt (m * (1416 * 1416)) * Nat.sqrt (m * (1416 * 1416)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 := le_trans h1 (Nat.sqrt_le _)
        omega
      dsimp only [q0]; omega
    set k := if (100 * q0) * (100 * q0) = m * (1416 * 1416) then q0 else q0 + 1
    have hk1 : 1 ≤ k := by
      dsimp only [k]
      split_ifs with hEq
      · by_contra h0
        have : q0 = 0 := by omega
        rw [this] at hEq; simp at hEq; omega
      · omega
    have hk_le : k ≤ 1024 := by dsimp only [k]; split_ifs <;> omega
    have hm_le_hi : m ≤ bucketHi k := by
      unfold bucketHi
      dsimp only [k]
      split_ifs with hEq
      · rw [hEq, Nat.mul_div_cancel _ (by omega)]
      · have hgt : Nat.sqrt (m * (1416 * 1416)) < 100 * (q0 + 1) := by dsimp only [q0]; omega
        have hsq : m * (1416 * 1416) < (100 * (q0 + 1)) * (100 * (q0 + 1)) := by
          have h1 := Nat.lt_succ_sqrt (m * (1416 * 1416))
          have h2 : Nat.sqrt (m * (1416 * 1416)) + 1 ≤ 100 * (q0 + 1) := hgt
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul h2 h2)
        exact (Nat.le_div_iff_mul_le (by omega)).mpr hsq.le
    have hlo_le_m : bucketLo k ≤ m := by
      unfold bucketLo
      split_ifs with h1
      · exact Nat.zero_le m
      · have hlt : (100 * (k - 1)) * (100 * (k - 1)) < m * (1416 * 1416) := by
          dsimp only [k] at h1 ⊢
          split_ifs with hEq
          · simp only [hEq, ↓reduceIte] at h1
            have hq1 : 1 ≤ q0 := by omega
            have hlt1 : 100 * (q0 - 1) < 100 * q0 := by omega
            calc (100 * (q0 - 1)) * (100 * (q0 - 1)) < (100 * q0) * (100 * q0) :=
                  Nat.mul_lt_mul'' hlt1 hlt1
              _ = m * (1416 * 1416) := hEq
          · simp only [Nat.add_sub_cancel]
            exact lt_of_le_of_ne hq0_sq_le hEq
        have hdiv : (100 * (k - 1)) * (100 * (k - 1)) / (1416 * 1416) < m :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        omega
    have hq_lo_le : q (bucketLo k) ≤ q m := by
      by_cases hlo0 : bucketLo k = 0
      · rw [hlo0, hq0_val]
        exact le_trans (by omega : 1 ≤ q 1) (q_mono (by omega : 1 ≤ 1) (by omega : 1 ≤ m))
      · exact q_mono (by omega : 1 ≤ bucketLo k) hlo_le_m
    have hcert_k := hbucket k hk1 hk_le (le_trans hlo_le_m hm_le_hi) (lt_of_le_of_lt hlo_le_m hm)
    have hexp_le : (177 / 100 : ℝ) * Real.sqrt (m : ℝ) ≤ (k : ℝ) / 8 := by
      have hsq_real : ((m : ℝ) * (1416 : ℝ) ^ 2) ≤ ((100 * (k : ℝ)) ^ 2) := by
        have h1 : m * (1416 * 1416) ≤ (100 * k) * (100 * k) :=
          le_trans (Nat.mul_le_mul_right _ hm_le_hi) (Nat.div_mul_le_self _ _)
        have h1' : m * 1416 ^ 2 ≤ (100 * k) ^ 2 := by rw [sq, sq]; exact h1
        exact_mod_cast h1'
      have hsq2 : ((177 / 100 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ ((k : ℝ) / 8) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        have h1 : (100 * (k : ℝ)) ^ 2 = 10000 * (k : ℝ) ^ 2 := by ring
        rw [h1] at hsq_real
        linarith
      by_contra hlt
      push Not at hlt
      have hpos : (0 : ℝ) < (177 / 100 : ℝ) * Real.sqrt (m : ℝ) + (k : ℝ) / 8 := by positivity
      nlinarith
    have hexp_k : Real.exp ((k : ℝ) / 8) ≤ (2833 / 2500 : ℝ) ^ k := by
      have hrew : Real.exp ((k : ℝ) / 8) = (Real.exp (1 / 8)) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrew]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_eighth_le k
    have hcert_real : (2833 : ℝ) ^ k ≤ 280 * (q (bucketLo k) : ℝ) * (2500 : ℝ) ^ k := by
      exact_mod_cast hcert_k
    have hrat : (1 / 280 : ℝ) * (2833 / 2500 : ℝ) ^ k ≤ (q (bucketLo k) : ℝ) := by
      rw [div_pow]
      have h2500 : (0 : ℝ) < (2500 : ℝ) ^ k := by positivity
      rw [mul_div_assoc', div_le_iff₀ h2500]
      linarith
    have hq_real : (q (bucketLo k) : ℝ) ≤ (q m : ℝ) := by exact_mod_cast hq_lo_le
    calc (1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt (m : ℝ))
        ≤ (1 / 280 : ℝ) * Real.exp ((k : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ ≤ (1 / 280 : ℝ) * (2833 / 2500 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hexp_k (by norm_num)
      _ ≤ (q (bucketLo k) : ℝ) := hrat
      _ ≤ (q m : ℝ) := hq_real

/-! ### Part 10: Certificate 3 — Small Range `21 ≤ n ≤ 76` -/

/-- Binary-tree range sum over odd `p ∈ [lo, hi]` (depth ≤ 7, zero `List.foldl` thunk chain!). -/
def sumRangeOdd (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if hi < lo then 0
    else if lo == hi then if lo % 2 == 1 then f lo else 0
    else
      let mid := (lo + hi) / 2
      sumRangeOdd f fuel lo mid + sumRangeOdd f fuel (mid + 1) hi

lemma sumRangeOdd_eq (f : ℕ → ℕ) :
    ∀ fuel lo hi, 1 ≤ fuel → hi - lo < 2 ^ (fuel - 1) →
      sumRangeOdd f fuel lo hi = ∑ p ∈ (Finset.Icc lo hi).filter (fun p => p % 2 = 1), f p
  | 0, _, _, hf, _ => by omega
  | fuel + 1, lo, hi, _, hlt => by
    unfold sumRangeOdd
    by_cases h1 : hi < lo
    · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [h1, ↓reduceIte, hemp, Finset.filter_empty, Finset.sum_empty]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : lo = hi
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, Finset.Icc_self, Finset.filter_singleton]
        by_cases ho : lo % 2 = 1
        · simp [ho]
        · have hob : (lo % 2 == 1) = false := beq_false_of_ne ho
          simp [hob, ho]
      · have h2b : (lo == hi) = false := beq_false_of_ne h2
        simp only [h2b, Bool.false_eq_true, ↓reduceIte]
        have hlt_lo : lo < hi := by omega
        cases fuel with
        | zero => simp at hlt; omega
        | succ fuel' =>
          simp only [Nat.add_sub_cancel] at hlt
          set mid := (lo + hi) / 2
          rw [sumRangeOdd_eq f (fuel' + 1) lo mid (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega),
              sumRangeOdd_eq f (fuel' + 1) (mid + 1) hi (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega)]
          have hsplit : Finset.Icc lo hi = Finset.Icc lo mid ∪ Finset.Icc (mid + 1) hi := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc lo mid) (Finset.Icc (mid + 1) hi) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
          rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]

/-- Fast pure-kernel equivalent of `countOddParts` for `n ≤ 76` with O(1) `k = 2` base case. -/
def fastCountOdd : ℕ → ℕ → ℕ → ℕ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | 1, n, minP => if minP ≤ n && n % 2 == 1 then 1 else 0
  | 2, n, minP =>
    if n % 2 == 0 then
      let lo := if minP % 2 == 1 then minP else minP + 1
      if lo ≤ n / 2 then (n / 2 - lo) / 2 + 1 else 0
    else 0
  | k + 3, n, minP => sumRangeOdd (fun p => fastCountOdd (k + 2) (n - p) p) 6 minP (n / (k + 3))

lemma countOddParts_eq_fastCountOdd : ∀ k n minP, n ≤ 76 → countOddParts k n minP = fastCountOdd k n minP
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, _ => rfl
  | 1, n, minP, _ => by
    unfold countOddParts
    rw [fastCountOdd]
    have hstep : (fun acc p => if (decide (p ≥ minP) && p % 2 == 1 && decide (p ≤ n)) = true then acc + countOddParts 0 (n - p) p else acc) =
        (fun acc p => acc + if (decide (p ≥ minP) && p % 2 == 1 && decide (p ≤ n)) = true then countOddParts 0 (n - p) p else 0) := by
      funext acc p; split_ifs <;> omega
    rw [hstep, foldl_add_eq_sum, zero_add]
    have hsum : ∀ m : ℕ, ((List.range m).map fun p =>
        if (p ≥ minP && p % 2 == 1 && p ≤ n) = true then countOddParts 0 (n - p) p else 0).sum =
        ∑ p ∈ Finset.range m, if p ≥ minP ∧ p % 2 = 1 ∧ p ≤ n then countOddParts 0 (n - p) p else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le, and_assoc]
    rw [hsum]
    have h0 : ∀ p, countOddParts 0 (n - p) p = if p ≥ n then 1 else 0 := fun p => by
      by_cases h : p ≥ n
      · have : n - p = 0 := by omega
        rw [this]; simp [countOddParts, h]
      · have : ∃ d, n - p = d + 1 := ⟨n - p - 1, by omega⟩
        rcases this with ⟨d, hd⟩; rw [hd]; simp [countOddParts, h]
    simp_rw [h0]
    have hterm : ∀ p ∈ Finset.range (n / 1 + 1),
        (if p ≥ minP ∧ p % 2 = 1 ∧ p ≤ n then if p ≥ n then (1 : ℕ) else 0 else 0) =
        if p = n ∧ minP ≤ n ∧ n % 2 = 1 then 1 else 0 := fun p _ => by
      by_cases hp : p = n
      · subst hp; by_cases h1 : minP ≤ p <;> by_cases h2 : p % 2 = 1 <;> simp [h1, h2]
      · by_cases h1 : p ≥ minP ∧ p % 2 = 1 ∧ p ≤ n
        · have hng : ¬ p ≥ n := by omega
          simp [h1, hng, hp]
        · simp [h1, hp]
    rw [Finset.sum_congr rfl hterm]
    by_cases hc : minP ≤ n ∧ n % 2 = 1
    · have hcb : (minP ≤ n && n % 2 == 1) = true := by simp [hc.1, hc.2]
      rw [hcb]; simp only [↓reduceIte, hc.1, hc.2, and_true]
      rw [Finset.sum_ite_eq']; simp
    · have hcb : (minP ≤ n && n % 2 == 1) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; tauto
      rw [hcb]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => by
        have : ¬ (p = n ∧ minP ≤ n ∧ n % 2 = 1) := fun h => hc h.2
        simp [this]
  | 2, n, minP, hn => by
    unfold countOddParts
    have hfast : fastCountOdd 2 n minP =
        (if n % 2 == 0 then
          let lo := if minP % 2 == 1 then minP else minP + 1
          if lo ≤ n / 2 then (n / 2 - lo) / 2 + 1 else 0
        else 0) := rfl
    rw [hfast]
    have hstep : (fun acc p => if (decide (p ≥ minP) && p % 2 == 1 && decide (p ≤ n)) = true then acc + countOddParts 1 (n - p) p else acc) =
        (fun acc p => acc + if (decide (p ≥ minP) && p % 2 == 1 && decide (p ≤ n)) = true then countOddParts 1 (n - p) p else 0) := by
      funext acc p; split_ifs <;> omega
    rw [hstep, foldl_add_eq_sum, zero_add]
    have hsum : ∀ m : ℕ, ((List.range m).map fun p =>
        if (p ≥ minP && p % 2 == 1 && p ≤ n) = true then countOddParts 1 (n - p) p else 0).sum =
        ∑ p ∈ Finset.range m, if p ≥ minP ∧ p % 2 = 1 ∧ p ≤ n then countOddParts 1 (n - p) p else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le, and_assoc]
    rw [hsum, ← Finset.sum_filter]
    have hfilt : (Finset.range (n / 2 + 1)).filter (fun p => p ≥ minP ∧ p % 2 = 1 ∧ p ≤ n) =
        (Finset.Icc minP (n / 2)).filter (fun p => p % 2 = 1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, ge_iff_le]
      omega
    rw [hfilt]
    by_cases hne : n % 2 = 0
    · have hneb : (n % 2 == 0) = true := beq_iff_eq.mpr hne
      rw [hneb]; simp only [↓reduceIte]
      have hterm : ∀ p ∈ (Finset.Icc minP (n / 2)).filter (fun p => p % 2 = 1),
          countOddParts 1 (n - p) p = 1 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpI, hpOdd⟩
        have hp_le : p ≤ n / 2 := (Finset.mem_Icc.mp hpI).2
        rw [countOddParts_eq_fastCountOdd 1 (n - p) p (by omega)]
        dsimp only [fastCountOdd]
        have hc : (decide (p ≤ n - p) && (n - p) % 2 == 1) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hc]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      set lo := if minP % 2 == 1 then minP else minP + 1
      have hlo_odd : lo % 2 = 1 := by
        dsimp only [lo]
        by_cases hm : minP % 2 = 1
        · simp [hm]
        · have hmb : (minP % 2 == 1) = false := beq_false_of_ne hm
          rw [hmb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hlo_eq : (Finset.Icc minP (n / 2)).filter (fun p => p % 2 = 1) =
          (Finset.Icc lo (n / 2)).filter (fun p => p % 2 = 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        dsimp only [lo]
        by_cases hm : minP % 2 = 1
        · simp [hm]
        · have hmb : (minP % 2 == 1) = false := beq_false_of_ne hm
          rw [hmb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      rw [hlo_eq]
      by_cases hle : lo ≤ n / 2
      · simp only [hle, ↓reduceIte]
        have himg : (Finset.Icc lo (n / 2)).filter (fun p => p % 2 = 1) =
            (Finset.range ((n / 2 - lo) / 2 + 1)).image (fun i => lo + 2 * i) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨h1, h2⟩, hodd⟩; exact ⟨(p - lo) / 2, by omega, by omega⟩
          · rintro ⟨i, hi', rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [himg, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
      · have hemp : Finset.Icc lo (n / 2) = ∅ := Finset.Icc_eq_empty (by omega)
        simp only [hle, ↓reduceIte, hemp, Finset.filter_empty, Finset.card_empty]
    · have hneb : (n % 2 == 0) = false := beq_false_of_ne hne
      rw [hneb]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpOdd⟩
      have hp_le : p ≤ n / 2 := (Finset.mem_Icc.mp hpI).2
      rw [countOddParts_eq_fastCountOdd 1 (n - p) p (by omega)]
      dsimp only [fastCountOdd]
      have hc : (decide (p ≤ n - p) && (n - p) % 2 == 1) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        right; omega
      rw [hc]; rfl
  | k + 3, n, minP, hn => by
    unfold countOddParts
    have hfast : fastCountOdd (k + 3) n minP =
        sumRangeOdd (fun p => fastCountOdd (k + 2) (n - p) p) 6 minP (n / (k + 3)) := rfl
    rw [hfast]
    have hstep : (fun acc p => if (decide (p ≥ minP) && p % 2 == 1 && decide (p ≤ n)) = true then acc + countOddParts (k + 2) (n - p) p else acc) =
        (fun acc p => acc + if (decide (p ≥ minP) && p % 2 == 1 && decide (p ≤ n)) = true then countOddParts (k + 2) (n - p) p else 0) := by
      funext acc p; split_ifs <;> omega
    rw [hstep, foldl_add_eq_sum, zero_add]
    have hsum : ∀ m : ℕ, ((List.range m).map fun p =>
        if (p ≥ minP && p % 2 == 1 && p ≤ n) = true then countOddParts (k + 2) (n - p) p else 0).sum =
        ∑ p ∈ Finset.range m, if p ≥ minP ∧ p % 2 = 1 ∧ p ≤ n then countOddParts (k + 2) (n - p) p else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le, and_assoc]
    rw [hsum]
    have h32 : n / (k + 3) - minP < 2 ^ (6 - 1) := by
      have : 2 ^ (6 - 1) = 32 := by norm_num
      have hdiv3 : n / (k + 3) ≤ 25 := by
        have := Nat.div_le_div_left (a := n) (by omega : 3 ≤ k + 3) (by omega : 0 < 3)
        omega
      omega
    rw [sumRangeOdd_eq _ 6 minP (n / (k + 3)) (by omega) h32, ← Finset.sum_filter]
    have hfilt : (Finset.range (n / (k + 3) + 1)).filter (fun p => p ≥ minP ∧ p % 2 = 1 ∧ p ≤ n) =
        (Finset.Icc minP (n / (k + 3))).filter (fun p => p % 2 = 1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, ge_iff_le]
      have hle : n / (k + 3) ≤ n := Nat.div_le_self n _
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun p _ => countOddParts_eq_fastCountOdd (k + 2) (n - p) p (by omega)

def fastOddLenM1Le1Tree (k n : ℕ) : ℕ :=
  fastCountOdd k n 3 + (if 1 ≤ n ∧ 1 ≤ k then fastCountOdd (k - 1) (n - 1) 3 else 0)

lemma fastOddLenM1Le1_eq_tree {k n : ℕ} (hn : n ≤ 76) :
    fastOddLenM1Le1 k n = fastOddLenM1Le1Tree k n := by
  unfold fastOddLenM1Le1 fastOddLenM1Le1Tree
  rw [countOddParts_eq_fastCountOdd k n 3 hn]
  split_ifs
  · rw [countOddParts_eq_fastCountOdd (k - 1) (n - 1) 3 (by omega)]
  · rfl

def checkOneSmall (n qn gn : ℕ) : Bool :=
  let extra := if n % 3 == 0 then n / 6 else 0
  if n % 2 == 1 then
    if n ≤ 31 then
      gn + extra ≤ 1 + (qn - 1 - fastOddLenM1Le1Tree 3 n - 1) + distinctOddLen3Prods n
    else
      gn + extra ≤ 1 + (qn - 1 - fastOddLenM1Le1Tree 3 n - 1)
  else if n == 22 then
    gn - 1 ≤ 1 + (qn - (n / 2 + 1) / 2)
  else if n == 24 then
    gn - 2 + 4 ≤ 1 + (qn - (n / 2 + 1) / 2)
  else if n ≤ 38 then
    gn + extra ≤ 1 + (qn - (n / 2 + 1) / 2)
  else
    gn + extra ≤ 1 + (qn - (n / 2 + 1) / 2 - fastOddLenM1Le1Tree 6 n)

/-- Depth-6 binary tree checking all `n ∈ [lo, hi]` using sliced `qSmall` and `gSmall` (`0..76`). -/
def checkSmallTree (qSmall gSmall : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else if lo == hi then
      let qn := (qSmall / pow2Fast 4 (lo * B400)) % base400
      let gn := (gSmall / pow2Fast 4 (lo * B400)) % base400
      checkOneSmall lo qn gn
    else
      let mid := (lo + hi) / 2
      checkSmallTree qSmall gSmall fuel lo mid && checkSmallTree qSmall gSmall fuel (mid + 1) hi

private theorem cert_small21_76 :
    ((p13 > 0) && (q400 > 0) && (r400 > 0) && (h12 > 0) && (h34 > 0) && (h400 > 0) &&
    (sg1p > 0) && (sg1n > 0) && (g1_400 > 0) &&
    (let cap77 := pow2Fast 4 (77 * B400)
     checkSmallTree (q400 % cap77) (g400 % cap77) 7 21 76)) = true := by decide

theorem small_range_21_76 {n : ℕ} (h21 : 21 ≤ n) (h76 : n ≤ 76) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have hcert := cert_small21_76
  simp only [Bool.and_eq_true] at hcert
  have htree := hcert.2
  rw [show pow2Fast 4 (77 * B400) = 2 ^ (77 * 400) by unfold B400; exact pow2Fast4_eq (by norm_num)] at htree
  have hspec : ∀ fuel lo hi, 1 ≤ fuel → hi - lo < 2 ^ (fuel - 1) → hi ≤ 76 →
      checkSmallTree (q400 % 2 ^ (77 * 400)) (g400 % 2 ^ (77 * 400)) fuel lo hi = true →
      ∀ m, lo ≤ m → m ≤ hi → checkOneSmall m (q m) (#(G_le1 m)) = true := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hf _ _ _; omega
    | succ fuel ih =>
      intro lo hi _ hlt hhi hchk m hm1 hm2
      unfold checkSmallTree at hchk
      have h1 : ¬ hi < lo := by omega
      simp only [h1, ↓reduceIte] at hchk
      by_cases h2 : lo = hi
      · subst h2
        have hm_eq : m = lo := by omega
        subst hm_eq
        simp only [beq_self_eq_true, ↓reduceIte] at hchk
        have hp : pow2Fast 4 (m * B400) = 2 ^ (m * 400) := pow2Fast4_eq (by dsimp only [B400]; omega)
        rw [hp, base400_eq] at hchk
        have hmod : ∀ x : ℕ, (x % 2 ^ (77 * 400) / 2 ^ (m * 400)) % 2 ^ 400 = (x / 2 ^ (m * 400)) % 2 ^ 400 :=
          fun x => mod_pow2_div_mod (by omega : m < 77)
        rwa [hmod q400, hmod g400, q400_spec m (by omega), g400_spec m (by omega)] at hchk
      · have h2b : (lo == hi) = false := beq_false_of_ne h2
        simp only [h2b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hlt_lo : lo < hi := by omega
        cases fuel with
        | zero => simp at hlt; omega
        | succ fuel' =>
          simp only [Nat.add_sub_cancel] at hlt
          set mid := (lo + hi) / 2
          by_cases hmm : m ≤ mid
          · exact ih lo mid (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) (by omega) hchk.1 m hm1 hmm
          · exact ih (mid + 1) hi (by omega) (by simp only [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega) hhi hchk.2 m (by omega) hm2
  have hok := hspec 7 21 76 (by omega) (by norm_num) le_rfl htree n h21 h76
  unfold checkOneSmall at hok
  have hmod3 : (if (n % 3 == 0) = true then n / 6 else 0) = if 3 ∣ n then n / 6 else 0 := by
    by_cases h3 : 3 ∣ n
    · simp [h3, Nat.mod_eq_zero_of_dvd h3]
    · have : ¬ (n % 3 == 0) = true := fun h => h3 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h))
      simp [h3, this]
  by_cases hodd : n % 2 = 1
  · have hodd' : Odd n := Nat.odd_iff.mpr hodd
    have hodd_b : (n % 2 == 1) = true := beq_iff_eq.mpr hodd
    rw [hodd_b] at hok
    simp only [↓reduceIte] at hok
    have hfast := countOddLen3M1Le1_le_fast (by omega : 1 ≤ n)
    have hlb := oddCount_ge_of_odd_le78 (by omega) (by omega) hodd'
    have hub := distinctCount_le_G_le1 (by omega : 3 ≤ n)
    by_cases h31 : n ≤ 31
    · simp only [h31, ↓reduceIte, decide_eq_true_eq] at hok
      rw [hmod3, ← fastOddLenM1Le1_eq_tree h76] at hok
      omega
    · simp only [h31, ↓reduceIte, decide_eq_true_eq] at hok
      rw [hmod3, ← fastOddLenM1Le1_eq_tree h76] at hok
      omega
  · have hev : Even n := Nat.even_iff.mpr (by omega)
    have hodd_b : (n % 2 == 1) = false := by simp [hodd]
    rw [hodd_b] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h22 : n = 22
    · subst h22
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
      have hlb := oddCount_ge_len_ge3_of_even_le38 (by omega) (by omega) hev len6NoCollision_22
      have hub := distinctCount_22_le
      omega
    · have h22b : (n == 22) = false := by simp [h22]
      rw [h22b] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h24 : n = 24
      · subst h24
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        have hlb := oddCount_ge_len_ge3_of_even_le38 (by omega) (by omega) hev len6NoCollision_24
        have hub := distinctCount_24_le
        omega
      · have h24b : (n == 24) = false := by simp [h24]
        rw [h24b] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h38 : n ≤ 38
        · simp only [h38, ↓reduceIte, decide_eq_true_eq] at hok
          rw [hmod3] at hok
          have hcol : len6NoCollision n = true := by
            have hmem : n ∈ ([22, 24, 26, 28, 30, 32, 34, 36, 38] : List ℕ) := by
              have hmod2 : n % 2 = 0 := by omega
              have : n = 26 ∨ n = 28 ∨ n = 30 ∨ n = 32 ∨ n = 34 ∨ n = 36 ∨ n = 38 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            exact (List.all_eq_true.mp len6NoCollision_evens) n hmem
          have hlb := oddCount_ge_len_ge3_of_even_le38 (by omega) (by omega) hev hcol
          have hub := distinctCount_le_G_le1 (by omega : 3 ≤ n)
          omega
        · simp only [h38, ↓reduceIte, decide_eq_true_eq] at hok
          rw [hmod3, ← fastOddLenM1Le1_eq_tree h76] at hok
          have hfast := countOddLen6M1Le1_le_fast (by omega : 1 ≤ n)
          have hlb := oddCount_ge_of_even_le78 (by omega) (by omega) hev
          have hub := distinctCount_le_G_le1 (by omega : 3 ≤ n)
          omega

end Arxiv240813346
