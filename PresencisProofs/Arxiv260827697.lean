module

public import Mathlib

@[expose] public section

namespace Nat

def triangular (n : ℕ) : ℕ :=
  n * (n + 1) / 2

end Nat

namespace Arxiv.«2608.27697»

def HasTriangularPair (n : ℤ) : Prop :=
  ∃ a b : ℕ, ∃ s : ℤ, 0 < a ∧ 0 < b ∧ 0 < s ∧
    (Nat.triangular a : ℤ) * (Nat.triangular b : ℤ) + n = s ^ 2

end Arxiv.«2608.27697»

end

/-!
# A family outside the two excluded classes for triangular pairs

For n = 2 · 7^(6t+2), an odd divisor of either triangular number must be
1 or 7 modulo 8. We prove the restriction by descent on the divisor, using
an odd representative of a square root of 2. Applying it to the odd member
of each consecutive pair forces both triangular numbers to be 0 or 1
modulo 4. This contradicts the square equation since n is 2 modulo 4.
-/

open Arxiv.«2608.27697»

namespace Arxiv260827697Proof

private theorem oddSquare (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

private theorem transfer (d : ℕ) (k : ℤ) (hd : d % 2 = 1)
    (hprod : ((d : ℤ) * k) % 8 = 7) (hk : k % 8 = 1 ∨ k % 8 = 7) :
    d % 8 = 1 ∨ d % 8 = 7 := by
  by_contra! h
  have hr : (d : ℤ) % 8 = 3 ∨ (d : ℤ) % 8 = 5 := by omega
  rw [Int.mul_emod] at hprod
  rcases hr with hr | hr <;> rcases hk with hk | hk <;>
    rw [hr, hk] at hprod <;> norm_num at hprod

/-- An odd divisor of a square minus two is ±1 modulo eight. -/
private theorem rootTwo (d : ℕ) (hd : d % 2 = 1) (x : ℤ)
    (hx : (d : ℤ) ∣ x ^ 2 - 2) : d % 8 = 1 ∨ d % 8 = 7 := by
  revert hd x
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd x hx
    by_cases hsmall : d ≤ 1
    · omega
    have hd3 : (3 : ℤ) ≤ d := by omega
    have hr := Int.emod_nonneg x (show (d : ℤ) ≠ 0 by omega)
    have ht := Int.emod_lt_of_pos x (show (0 : ℤ) < d by omega)
    obtain ⟨z, w, hz, hlo, hhi, he⟩ :
        ∃ z w : ℤ, z % 2 = 1 ∧ -(d : ℤ) ≤ z ∧ z ≤ d ∧ x = z + d * w := by
      have he := Int.emod_add_mul_ediv x (d : ℤ)
      by_cases h : (x % d) % 2 = 1
      · exact ⟨x % d, x / d, h, by omega, by omega, he.symm⟩
      · refine ⟨x % d - d, x / d + 1, by omega, by omega, by omega, ?_⟩
        rw [mul_add, mul_one]
        omega
    have hzdiv : (d : ℤ) ∣ z ^ 2 - 2 := by
      obtain ⟨v, hv⟩ := hx
      rw [he] at hv
      refine ⟨v - 2 * z * w - d * w ^ 2, ?_⟩
      linear_combination hv
    obtain ⟨k, hk⟩ := hzdiv
    have hkn : 0 ≤ k := by
      by_contra! h
      have hk1 : k ≤ -1 := by omega
      nlinarith only [hk, hd3, sq_nonneg z,
        mul_le_mul_of_nonneg_left hk1 (show (0 : ℤ) ≤ d by omega)]
    have hkl : k < d := by
      by_contra! h
      nlinarith only [hk, mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ (d : ℤ) + z by omega),
        mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ d by omega)]
    have hz8 := oddSquare z hz
    have hprod : ((d : ℤ) * k) % 8 = 7 := by rw [← hk]; omega
    have hko : k % 2 = 1 := by
      have h2 : ((d : ℤ) * k) % 2 = 1 := by omega
      rw [Int.mul_emod, show (d : ℤ) % 2 = 1 by omega, one_mul] at h2
      omega
    have hkd : (k.toNat : ℤ) ∣ z ^ 2 - 2 := by
      rw [Int.toNat_of_nonneg hkn, hk]
      exact dvd_mul_left _ _
    have h8 := ih k.toNat (by omega) (by omega) z hkd
    exact transfer d k hd hprod (by omega)

/-- Remove factors of seven from the modulus, then invert the scale. -/
private theorem scaledRoot (e : ℕ) (s : ℤ) (d : ℕ) (hd : d % 2 = 1)
    (hs : (d : ℤ) ∣ s ^ 2 - 2 * ((7 : ℤ) ^ e) ^ 2) :
    d % 8 = 1 ∨ d % 8 = 7 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h7 : 7 ∣ d
    · obtain ⟨b, hb⟩ := h7
      have hbdiv : (b : ℤ) ∣ d := by rw [hb, Nat.cast_mul]; exact dvd_mul_left _ _
      have h8 := ih b (by omega) (by omega) (hbdiv.trans hs)
      rw [hb, Nat.mul_mod]
      rcases h8 with h8 | h8 <;> rw [h8] <;> decide
    have hc : Nat.Coprime (7 ^ e) d :=
      ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr h7).pow_left e
    have hbez := Nat.gcd_eq_gcd_ab (7 ^ e) d
    rw [show Nat.gcd (7 ^ e) d = 1 from hc] at hbez
    push_cast at hbez
    obtain ⟨u, v, hu⟩ : ∃ u v : ℤ, 1 = (7 : ℤ) ^ e * u + d * v :=
      ⟨_, _, hbez⟩
    apply rootTwo d hd (s * u)
    obtain ⟨w, hw⟩ := hs
    refine ⟨w * u ^ 2 - 2 * v * ((7 : ℤ) ^ e * u + 1), ?_⟩
    linear_combination u ^ 2 * hw - 2 * ((7 : ℤ) ^ e * u + 1) * hu

private theorem triangleMod (a : ℕ)
    (h : ∀ d : ℕ, d % 2 = 1 → d ∣ Nat.triangular a → d % 8 = 1 ∨ d % 8 = 7) :
    Nat.triangular a % 4 = 0 ∨ Nat.triangular a % 4 = 1 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, a = 2 * j ∨ a = 2 * j + 1 := ⟨a / 2, by omega⟩
  rcases hj with rfl | rfl
  · have ht : Nat.triangular (2 * j) = j * (2 * j + 1) := by
      rw [Nat.triangular, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [ht] at h ⊢
    have hd := h (2 * j + 1) (by omega) (dvd_mul_left _ _)
    rcases hd with hd | hd
    · left
      rw [Nat.mul_mod, show j % 4 = 0 by omega, zero_mul, Nat.zero_mod]
    · right
      rw [Nat.mul_mod, show j % 4 = 3 by omega, show (2 * j + 1) % 4 = 3 by omega]
  · have ht : Nat.triangular (2 * j + 1) = (2 * j + 1) * (j + 1) := by
      rw [Nat.triangular, show (2 * j + 1) * (2 * j + 1 + 1) =
        2 * ((2 * j + 1) * (j + 1)) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [ht] at h ⊢
    have hd := h (2 * j + 1) (by omega) (dvd_mul_right _ _)
    rcases hd with hd | hd
    · right
      rw [Nat.mul_mod, show (2 * j + 1) % 4 = 1 by omega, show (j + 1) % 4 = 1 by omega]
    · left
      rw [Nat.mul_mod, show (j + 1) % 4 = 0 by omega, mul_zero, Nat.zero_mod]

private theorem oddScale (e : ℕ) : (7 : ℤ) ^ e % 2 = 1 := by
  induction e with
  | zero => decide
  | succ i ih => rw [pow_succ, Int.mul_emod, ih]; decide

private theorem noPair (e : ℕ) :
    ¬ HasTriangularPair (2 * ((7 : ℤ) ^ e) ^ 2) := by
  rintro ⟨a, b, s, _, _, _, he⟩
  have hprod : s ^ 2 - 2 * ((7 : ℤ) ^ e) ^ 2 =
      (Nat.triangular a : ℤ) * Nat.triangular b := by linarith only [he]
  have ha := triangleMod a (by
    intro d hd hdv
    apply scaledRoot e s d hd
    rw [hprod]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hdv) _)
  have hb := triangleMod b (by
    intro d hd hdv
    apply scaledRoot e s d hd
    rw [hprod]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hdv) _)
  have hmod : ((Nat.triangular a : ℤ) * Nat.triangular b) % 4 = 0 ∨
      ((Nat.triangular a : ℤ) * Nat.triangular b) % 4 = 1 := by
    have hma : (Nat.triangular a : ℤ) % 4 = 0 ∨ (Nat.triangular a : ℤ) % 4 = 1 := by omega
    have hmb : (Nat.triangular b : ℤ) % 4 = 0 ∨ (Nat.triangular b : ℤ) % 4 = 1 := by omega
    rw [Int.mul_emod]
    rcases hma with h | h <;> rcases hmb with g | g <;> rw [h, g] <;> decide
  have hscale := oddSquare (7 ^ e) (oddScale e)
  have hsq : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
    rw [sq, Int.mul_emod]
    have hc : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide
  omega

private def family (t : ℕ) : ℤ := 2 * ((7 : ℤ) ^ (3 * t + 1)) ^ 2

private theorem step (t : ℕ) : family (t + 1) = family t * 117649 := by
  unfold family
  rw [show 3 * (t + 1) + 1 = 3 * t + 1 + 3 by omega, pow_add]
  ring

private theorem residue (t : ℕ) : family t % 9 = 8 := by
  induction t with
  | zero => decide
  | succ t ih => rw [step, Int.mul_emod, ih]; decide

theorem infinite_sporadic :
    {n : ℤ | n % 9 ≠ 2 ∧ n % 9 ≠ 5 ∧ ¬ HasTriangularPair n}.Infinite := by
  have hmono : StrictMono family := by
    apply strictMono_nat_of_lt_succ
    intro t
    have hpos : 0 < family t := by unfold family; positivity
    rw [step]
    linarith
  apply (Set.infinite_range_of_injective hmono.injective).mono
  rintro _ ⟨t, rfl⟩
  have ht := residue t
  exact ⟨by omega, by omega, noPair (3 * t + 1)⟩

end Arxiv260827697Proof

@[expose] public section

namespace Arxiv.«2608.27697»

theorem infinite_sporadic_no_triangular_pair :
    {n : ℤ | n % 9 ≠ 2 ∧ n % 9 ≠ 5 ∧ ¬ HasTriangularPair n}.Infinite :=
  Arxiv260827697Proof.infinite_sporadic

end Arxiv.«2608.27697»

end
