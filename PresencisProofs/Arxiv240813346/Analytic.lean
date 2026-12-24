module

public import PresencisProofs.Arxiv240813346.Basic

@[expose] public section

/-!
# 100% Elementary Asymptotic Proof (`n ≥ 5200`) for `arXiv:2408.13346`

Contains ZERO complex analysis, ZERO circle integrals, ZERO Hardy-Ramanujan asymptotics:
1. Elementary exponential/hyperbolic inequalities (`exp_half_ge`, `exp_eighth_le`, `S1_lower`,
   `S3_upper`, finite telescoping identities `F1_eq` and `F3_le`).
2. Lower bound on `q m`: given `∀ m < 5200, (1/280) * exp(1.77 * √m) ≤ q m`, strong induction
   via Euler's recurrence `euler_recurrence` proves `∀ m, (1/280) * exp(1.77 * √m) ≤ q m`.
3. Upper bound on `#(G_le1 n)`:
   - 5-line Shift-Max injection `#(G_le1 n) ≤ #(G_le1 (n + 2r - 1)) + #(G_le1 (n + 2r))`
   - Finite generating function expansion over `A_N = {a ∈ [1, N] | Even (a.factorization 2)}`
   - 1-line AM-GM + `∑_{a ∈ A_N} e^{-as} ≤ 2 / (3s)`
   - Direct algebraic midpoint convexity `2 g(c) ≤ g(c - δ) + g(c + δ)` + uniform block series
     bound `∫_0^M log(1 + e^{-x} + e^{-2x}) dx ≤ π² / 9` (via `hasSum_zeta_two`).
4. Final asymptotic separation `asymptotic_ge_5200`: for all `n ≥ 5200`,
   `distinctCount 3 n ≤ oddCount 3 n`.
-/

open Finset

namespace Arxiv240813346

/-! ### Part A: Elementary real & hyperbolic helpers -/

lemma exp_half_ge : (211 / 128 : ℝ) ≤ Real.exp (1 / 2) := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  exact h

lemma exp_half_ge_79_48 : (79 / 48 : ℝ) ≤ Real.exp (1 / 2) :=
  le_trans (by norm_num) exp_half_ge

lemma exp_eighth_le : Real.exp (1 / 8) ≤ 2833 / 2500 := by
  have h := Real.exp_bound (x := (1 / 8 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  rw [abs_le] at h
  norm_num at h
  linarith

lemma exp_neg_ge_one_sub (y : ℝ) : 1 - y ≤ Real.exp (-y) := by
  linarith [Real.add_one_le_exp (-y)]

lemma cosh_gt_one_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [Real.cosh_eq]
  have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have he_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  have hsq : 0 < (Real.exp x - 1) ^ 2 := by positivity
  have h1 : 2 * Real.exp x < (Real.exp x) ^ 2 + 1 := by nlinarith
  have h2 : 2 < Real.exp x + (Real.exp x)⁻¹ := by
    field_simp
    linarith
  linarith

lemma cosh_ge_one (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have he_pos : 0 < Real.exp x := Real.exp_pos x
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have h1 : 2 * Real.exp x ≤ (Real.exp x) ^ 2 + 1 := by nlinarith
  have h2 : 2 ≤ Real.exp x + (Real.exp x)⁻¹ := by
    field_simp
    linarith
  linarith

lemma sinh_gt_self_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hmono : StrictMonoOn (fun t => Real.sinh t - t) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun u => Real.sinh u - u) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [cosh_gt_one_of_pos ht]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

lemma sinh_ge_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact (sinh_gt_self_of_pos hpos).le

lemma cosh_ge_one_add_half_sq {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hmono : MonotoneOn (fun t => Real.cosh t - 1 - t ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_cosh.sub continuous_const).sub
        ((continuous_pow 2).div_const 2)).continuousOn
    · exact ((Real.differentiable_cosh.sub (differentiable_const 1)).sub
        ((differentiable_pow 2).div_const 2)).differentiableOn
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun u => Real.cosh u - 1 - u ^ 2 / 2) (Real.sinh t - t) t := by
        have h1 := (Real.hasDerivAt_cosh t).sub (hasDerivAt_const t (1 : ℝ))
        have h2 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
        convert h1.sub h2 using 1
        ring
      rw [hd.deriv]
      linarith [sinh_ge_self_of_nonneg ht.le]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

lemma sinh_ge_add_cube {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun t => Real.sinh t - t - t ^ 3 / 6) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_sinh.sub continuous_id).sub
        ((continuous_pow 3).div_const 6)).continuousOn
    · exact ((Real.differentiable_sinh.sub differentiable_id).sub
        ((differentiable_pow 3).div_const 6)).differentiableOn
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun u => Real.sinh u - u - u ^ 3 / 6) (Real.cosh t - 1 - t ^ 2 / 2) t := by
        have h1 := (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
        have h2 := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
        have hsub : HasDerivAt (fun u => Real.sinh u - u - u ^ 3 / 6)
            ((Real.cosh t - 1) - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) t := h1.sub h2
        convert hsub using 1
        norm_num
        ring
      rw [hd.deriv]
      linarith [cosh_ge_one_add_half_sq ht.le]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.sinh_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h0
  linarith

lemma cosh_le_poly {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 4) :
    Real.cosh s ≤ 1 + s ^ 2 / 2 + s ^ 4 / 20 := by
  have habs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; linarith
  have habs2 : |-s| ≤ 1 := by rw [abs_neg, abs_of_nonneg hs0]; linarith
  have hp := Real.exp_bound habs1 (n := 5) (by norm_num)
  have hm := Real.exp_bound habs2 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    abs_neg, abs_of_nonneg hs0] at hp hm
  rw [abs_le] at hp hm
  rw [Real.cosh_eq]
  have hs5 : s ^ 5 ≤ (3 / 4 : ℝ) * s ^ 4 := by
    have : 0 ≤ s ^ 4 := by positivity
    nlinarith
  norm_num at hp hm
  linarith

lemma sinh_le_poly {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 4) :
    Real.sinh s ≤ s + s ^ 3 / 6 + s ^ 5 / 100 := by
  have habs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; linarith
  have habs2 : |-s| ≤ 1 := by rw [abs_neg, abs_of_nonneg hs0]; linarith
  have hp := Real.exp_bound habs1 (n := 5) (by norm_num)
  have hm := Real.exp_bound habs2 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    abs_neg, abs_of_nonneg hs0] at hp hm
  rw [abs_le] at hp hm
  rw [Real.sinh_eq]
  norm_num at hp hm
  linarith

lemma S1_lower {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 3 / 4) :
    1 / (2 * s ^ 2) ≤ Real.cosh s / (2 * (Real.sinh s) ^ 2) := by
  have hsh_pos : 0 < Real.sinh s := lt_trans hs0 (sinh_gt_self_of_pos hs0)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- Need 2 * (sinh s)^2 ≤ 2 * s^2 * cosh s, i.e., (sinh s)^2 ≤ s^2 * cosh s
  have hsh_ub := sinh_le_poly hs0.le hs1
  have hch_lb := cosh_ge_one_add_half_sq hs0.le
  set u := s ^ 2 with hu_def
  have hu0 : 0 ≤ u := sq_nonneg s
  have hu_le : u ≤ 9 / 16 := by nlinarith
  have hsh_lin : Real.sinh s ≤ s * (1 + (18 / 100 : ℝ) * u) := by
    have h1 : s ^ 5 = s * u ^ 2 := by rw [hu_def]; ring
    have h2 : s ^ 3 = s * u := by rw [hu_def]; ring
    have h3 : u ^ 2 / 100 ≤ (9 / 1600 : ℝ) * u := by nlinarith
    nlinarith
  have hsq : (Real.sinh s) ^ 2 ≤ s ^ 2 * (1 + (18 / 100 : ℝ) * u) ^ 2 := by
    have : 0 ≤ s * (1 + (18 / 100 : ℝ) * u) := by positivity
    nlinarith [sq_nonneg (s * (1 + (18 / 100 : ℝ) * u) - Real.sinh s)]
  have hpoly : (1 + (18 / 100 : ℝ) * u) ^ 2 ≤ 1 + u / 2 := by nlinarith
  nlinarith

lemma S3_upper {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 3 / 4) :
    Real.cosh s * (5 + (Real.cosh s) ^ 2) / (2 * (Real.sinh s) ^ 4) ≤ 7 / (2 * s ^ 4) := by
  have hsh_pos : 0 < Real.sinh s := lt_trans hs0 (sinh_gt_self_of_pos hs0)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- Need s^4 * cosh s * (5 + cosh^2 s) ≤ 7 * (sinh s)^4
  have hch_ub := cosh_le_poly hs0.le hs1
  have hch_pos : 0 < Real.cosh s := lt_of_lt_of_le (by norm_num) (cosh_ge_one s)
  have hsh_lb := sinh_ge_add_cube hs0.le
  set u := s ^ 2 with hu_def
  have hu0 : 0 ≤ u := sq_nonneg s
  have hu_le : u ≤ 9 / 16 := by nlinarith
  have hch_lin : Real.cosh s ≤ 1 + (53 / 100 : ℝ) * u := by
    have h4 : s ^ 4 = u ^ 2 := by rw [hu_def]; ring
    nlinarith
  have hsh4 : s ^ 4 * (1 + u / 6) ^ 4 ≤ (Real.sinh s) ^ 4 := by
    have hfac : s * (1 + u / 6) = s + s ^ 3 / 6 := by rw [hu_def]; ring
    have hnn : 0 ≤ s * (1 + u / 6) := by positivity
    have hpow := pow_le_pow_left₀ hnn (hfac ▸ hsh_lb) 4
    calc s ^ 4 * (1 + u / 6) ^ 4 = (s * (1 + u / 6)) ^ 4 := by ring
      _ ≤ (Real.sinh s) ^ 4 := hpow
  have hc_prod : Real.cosh s * (5 + (Real.cosh s) ^ 2) ≤
      (1 + (53 / 100 : ℝ) * u) * (5 + (1 + (53 / 100 : ℝ) * u) ^ 2) := by
    have hc2 : (Real.cosh s) ^ 2 ≤ (1 + (53 / 100 : ℝ) * u) ^ 2 :=
      pow_le_pow_left₀ hch_pos.le hch_lin 2
    nlinarith
  have hpoly : (1 + (53 / 100 : ℝ) * u) * (5 + (1 + (53 / 100 : ℝ) * u) ^ 2) ≤
      7 * (1 + u / 6) ^ 4 := by
    have h1 : 0 ≤ u ^ 4 := by positivity
    have h2 : u ^ 3 ≤ (9 / 16 : ℝ) * u ^ 2 := by nlinarith
    nlinarith
  have hs4_nn : 0 ≤ s ^ 4 := by positivity
  nlinarith

/-! ### Part B: Exact finite telescoping identities for `S₁` and `S₃` -/

lemma F1_eq (J : ℕ) (x : ℝ) :
    (1 - x ^ 2) ^ 2 * (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1)) =
      x * (1 + x ^ 2) - (((2 * J + 1 : ℕ) : ℝ) - ((2 * J : ℝ) - 1) * x ^ 2) * x ^ (2 * J + 1) := by
  induction J with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma F1_lower {J : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 3 / 4) :
    Real.cosh s / (2 * (Real.sinh s) ^ 2) -
      (3 * (s * ((2 * J + 1 : ℕ) : ℝ)) + 1) * Real.exp (-(s * ((2 * J + 1 : ℕ) : ℝ))) / (2 * s ^ 2) ≤
    ∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)) := by
  set x := Real.exp (-s) with hx_def
  have hx_pos : 0 < x := Real.exp_pos (-s)
  have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hsum_eq : (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ))) =
      ∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx_def, ← Real.exp_nat_mul]; congr 2; ring
  rw [hsum_eq]
  have hF1 := F1_eq J x
  have hdiv : (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1)) =
      x * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 -
      (((2 * J + 1 : ℕ) : ℝ) - ((2 * J : ℝ) - 1) * x ^ 2) * x ^ (2 * J + 1) / (1 - x ^ 2) ^ 2 := by
    rw [← sub_div, eq_div_iff (by positivity), mul_comm]
    exact hF1
  rw [hdiv]
  -- Identify x*(1+x^2)/(1-x^2)^2 = cosh s / (2 * sinh^2 s)
  have hsinh_x : Real.sinh s = (1 - x ^ 2) / (2 * x) := by
    rw [Real.sinh_eq, hx_def, Real.exp_neg]
    have hpos : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp
  have hcosh_x : Real.cosh s = (1 + x ^ 2) / (2 * x) := by
    rw [Real.cosh_eq, hx_def, Real.exp_neg]
    have hpos : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp
  have hmain : x * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 = Real.cosh s / (2 * (Real.sinh s) ^ 2) := by
    rw [hcosh_x, hsinh_x]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have h1mx_ne : 1 - x ^ 2 ≠ 0 := h1mx2_pos.ne'
    field_simp
  rw [hmain]
  -- Bound the tail: ((2J+1) - (2J-1) x^2) * x^(2J+1) / (1-x^2)^2 ≤ (3 u + 1) * e^(-u) / (2 s^2)
  have htail :
      (((2 * J + 1 : ℕ) : ℝ) - ((2 * J : ℝ) - 1) * x ^ 2) * x ^ (2 * J + 1) / (1 - x ^ 2) ^ 2 ≤
      (3 * (s * ((2 * J + 1 : ℕ) : ℝ)) + 1) * Real.exp (-(s * ((2 * J + 1 : ℕ) : ℝ))) / (2 * s ^ 2) := by
    set u := s * ((2 * J + 1 : ℕ) : ℝ)
    have hpow : x ^ (2 * J + 1) = Real.exp (-u) := by
      rw [hx_def, ← Real.exp_nat_mul]; congr 1; push_cast [u]; ring
    have h1mx_ge : 2 * s * x ≤ 1 - x ^ 2 := by
      have hgt := sinh_ge_self_of_nonneg hs0.le
      rw [hsinh_x] at hgt
      rw [le_div_iff₀ (by positivity)] at hgt
      linarith
    have hexp_s_le : Real.exp s ≤ 3 := by
      have h := Real.exp_bound (x := s) (by rw [abs_of_nonneg hs0.le]; linarith) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        abs_of_nonneg hs0.le] at h
      rw [abs_le] at h
      norm_num at h
      have h1 : s ^ 2 ≤ 1 := by nlinarith
      have h2 : s ^ 3 ≤ 1 := by nlinarith
      have h3 : s ^ 4 ≤ 1 := by nlinarith
      linarith
    have hnum_split :
        (((2 * J + 1 : ℕ) : ℝ) - ((2 * J : ℝ) - 1) * x ^ 2) =
        ((2 * J + 1 : ℕ) : ℝ) * (1 - x ^ 2) + 2 * x ^ 2 := by
      push_cast; ring
    rw [hnum_split, add_mul, add_div, hpow]
    have hterm1 :
        ((2 * J + 1 : ℕ) : ℝ) * (1 - x ^ 2) * Real.exp (-u) / (1 - x ^ 2) ^ 2 ≤
        3 * u * Real.exp (-u) / (2 * s ^ 2) := by
      have hsimp : ((2 * J + 1 : ℕ) : ℝ) * (1 - x ^ 2) * Real.exp (-u) / (1 - x ^ 2) ^ 2 =
          ((2 * J + 1 : ℕ) : ℝ) * Real.exp (-u) / (1 - x ^ 2) := by
        have hne : 1 - x ^ 2 ≠ 0 := h1mx2_pos.ne'
        field_simp
      rw [hsimp, div_le_div_iff₀ h1mx2_pos (by positivity)]
      have hinv : x * Real.exp s = 1 := by rw [hx_def, ← Real.exp_add]; simp
      have hle1 : ((2 * J + 1 : ℕ) : ℝ) * (2 * s ^ 2) = 2 * s * u := by dsimp only [u]; ring
      have hle4 : 2 * s * u ≤ 3 * u * (1 - x ^ 2) := by
        have hu_nn : 0 ≤ u := by positivity
        have h1 : 2 * s * u = 2 * s * u * (x * Real.exp s) := by rw [hinv, mul_one]
        have h2 : 2 * s * u * (x * Real.exp s) ≤ 2 * s * u * (x * 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_s_le hx_pos.le) (by positivity)
        have h3 : 2 * s * u * (x * 3) = 3 * u * (2 * s * x) := by ring
        have h4 : 3 * u * (2 * s * x) ≤ 3 * u * (1 - x ^ 2) :=
          mul_le_mul_of_nonneg_left h1mx_ge (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hle4 (Real.exp_pos (-u)).le
      have hL : ((2 * J + 1 : ℕ) : ℝ) * Real.exp (-u) * (2 * s ^ 2) = 2 * s * u * Real.exp (-u) := by
        rw [← hle1]; ring
      have hR : 3 * u * Real.exp (-u) * (1 - x ^ 2) = 3 * u * (1 - x ^ 2) * Real.exp (-u) := by ring
      linarith
    have hterm2 :
        2 * x ^ 2 * Real.exp (-u) / (1 - x ^ 2) ^ 2 ≤ Real.exp (-u) / (2 * s ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 4 * s ^ 2 * x ^ 2 ≤ (1 - x ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1mx_ge 2
        linarith [show (2 * s * x) ^ 2 = 4 * s ^ 2 * x ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-u)).le
      have hL : 2 * x ^ 2 * Real.exp (-u) * (2 * s ^ 2) = 4 * s ^ 2 * x ^ 2 * Real.exp (-u) := by ring
      have hR : Real.exp (-u) * (1 - x ^ 2) ^ 2 = (1 - x ^ 2) ^ 2 * Real.exp (-u) := by ring
      linarith
    have hadd : 3 * u * Real.exp (-u) / (2 * s ^ 2) + Real.exp (-u) / (2 * s ^ 2) =
        (3 * u + 1) * Real.exp (-u) / (2 * s ^ 2) := by ring
    linarith
  linarith

lemma F3_eq (J : ℕ) (x : ℝ) :
    (1 - x ^ 2) ^ 4 * (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * x ^ (2 * j + 1)) =
      x * (1 + 23 * x ^ 2 + 23 * x ^ 4 + x ^ 6) -
      x ^ (2 * J + 1) * (
        ((2 * (J : ℝ) + 1) ^ 3)
        + (-24 * (J : ℝ) ^ 3 - 12 * (J : ℝ) ^ 2 + 30 * (J : ℝ) + 23) * x ^ 2
        + (24 * (J : ℝ) ^ 3 - 12 * (J : ℝ) ^ 2 - 30 * (J : ℝ) + 23) * x ^ 4
        - (2 * (J : ℝ) - 1) ^ 3 * x ^ 6) := by
  induction J with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma F3_tail_nonneg (J : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ ((2 * (J : ℝ) + 1) ^ 3)
        + (-24 * (J : ℝ) ^ 3 - 12 * (J : ℝ) ^ 2 + 30 * (J : ℝ) + 23) * y
        + (24 * (J : ℝ) ^ 3 - 12 * (J : ℝ) ^ 2 - 30 * (J : ℝ) + 23) * y ^ 2
        - (2 * (J : ℝ) - 1) ^ 3 * y ^ 3 := by
  rcases J with _ | _ | k
  · norm_num
    have : 0 ≤ y ^ 2 := sq_nonneg y
    have : 0 ≤ y ^ 3 := by positivity
    nlinarith
  · norm_num
    have h1 : 0 ≤ y * (1 - y) := by nlinarith
    have h2 : y ^ 3 ≤ 1 := by nlinarith [sq_nonneg y]
    nlinarith
  · set u := 1 - y
    have hu0 : 0 ≤ u := by linarith
    have hJ : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    set R := ((k + 2 : ℕ) : ℝ)
    have hid :
        ((2 * R + 1) ^ 3)
        + (-24 * R ^ 3 - 12 * R ^ 2 + 30 * R + 23) * y
        + (24 * R ^ 3 - 12 * R ^ 2 - 30 * R + 23) * y ^ 2
        - (2 * R - 1) ^ 3 * y ^ 3 =
        48 + (48 * R - 72) * u + (24 * (R - 1) ^ 2 + 2) * u ^ 2 + (2 * R - 1) ^ 3 * u ^ 3 := by
      dsimp only [u]; ring
    rw [hid]
    have h1 : 0 ≤ 48 * R - 72 := by linarith
    have h2 : 0 ≤ 24 * (R - 1) ^ 2 + 2 := by positivity
    have h3 : 0 ≤ (2 * R - 1) ^ 3 := by
      have : 0 ≤ 2 * R - 1 := by linarith
      positivity
    positivity

lemma F3_upper {J : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 3 / 4) :
    (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ))) ≤
      7 / (2 * s ^ 4) := by
  set x := Real.exp (-s) with hx_def
  have hx_pos : 0 < x := Real.exp_pos (-s)
  have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hsum_eq : (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ))) =
      ∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * x ^ (2 * j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx_def, ← Real.exp_nat_mul]; congr 2; ring
  rw [hsum_eq]
  have hF3 := F3_eq J x
  have htail := F3_tail_nonneg J (y := x ^ 2) (sq_nonneg x) (by nlinarith)
  have hbound : (1 - x ^ 2) ^ 4 * (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * x ^ (2 * j + 1)) ≤
      x * (1 + 23 * x ^ 2 + 23 * x ^ 4 + x ^ 6) := by
    have hxpow : 0 ≤ x ^ (2 * J + 1) := by positivity
    have hsub : 0 ≤ x ^ (2 * J + 1) * (
        ((2 * (J : ℝ) + 1) ^ 3)
        + (-24 * (J : ℝ) ^ 3 - 12 * (J : ℝ) ^ 2 + 30 * (J : ℝ) + 23) * x ^ 2
        + (24 * (J : ℝ) ^ 3 - 12 * (J : ℝ) ^ 2 - 30 * (J : ℝ) + 23) * x ^ 4
        - (2 * (J : ℝ) - 1) ^ 3 * x ^ 6) := by
      have h4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
      have h6 : (x ^ 2) ^ 3 = x ^ 6 := by ring
      rw [h4, h6] at htail
      exact mul_nonneg hxpow htail
    linarith
  have hle_rat : (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * x ^ (2 * j + 1)) ≤
      x * (1 + 23 * x ^ 2 + 23 * x ^ 4 + x ^ 6) / (1 - x ^ 2) ^ 4 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hbound
  have hsinh_x : Real.sinh s = (1 - x ^ 2) / (2 * x) := by
    rw [Real.sinh_eq, hx_def, Real.exp_neg]
    have hpos : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp
  have hcosh_x : Real.cosh s = (1 + x ^ 2) / (2 * x) := by
    rw [Real.cosh_eq, hx_def, Real.exp_neg]
    have hpos : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp
  have hid : x * (1 + 23 * x ^ 2 + 23 * x ^ 4 + x ^ 6) / (1 - x ^ 2) ^ 4 =
      Real.cosh s * (5 + (Real.cosh s) ^ 2) / (2 * (Real.sinh s) ^ 4) := by
    rw [hcosh_x, hsinh_x]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have h1mx_ne : 1 - x ^ 2 ≠ 0 := h1mx2_pos.ne'
    field_simp; ring
  exact le_trans hle_rat (hid ▸ S3_upper hs0 hs1)

/-! ### Part C: Lower bound on `q m` for ALL `m` via Euler's recurrence -/

lemma H2_60_ge : (1628 / 1000 : ℝ) ≤ ∑ r ∈ Finset.Icc (1 : ℕ) 60, (1 : ℝ) / ((r : ℝ) ^ 2) := by
  have hnat : 1628000 ≤ ∑ r ∈ Finset.Icc (1 : ℕ) 60, 1000000 / (r * r) := by decide
  have hreal : (1628000 : ℝ) ≤ ∑ r ∈ Finset.Icc (1 : ℕ) 60, ((1000000 / (r * r) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hterm : ∀ r ∈ Finset.Icc (1 : ℕ) 60, ((1000000 / (r * r) : ℕ) : ℝ) ≤ 1000000 / ((r : ℝ) ^ 2) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hrpos]
    have hdiv : (1000000 / (r * r)) * (r * r) ≤ 1000000 := Nat.div_mul_le_self _ _
    have hcast : ((1000000 / (r * r) : ℕ) : ℝ) * ((r * r : ℕ) : ℝ) ≤ (1000000 : ℝ) := by
      exact_mod_cast hdiv
    simpa [sq, Nat.cast_mul] using hcast
  have hsum := le_trans hreal (Finset.sum_le_sum hterm)
  have hfac : (∑ r ∈ Finset.Icc (1 : ℕ) 60, (1000000 : ℝ) / ((r : ℝ) ^ 2)) =
      1000000 * ∑ r ∈ Finset.Icc (1 : ℕ) 60, (1 : ℝ) / ((r : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hfac] at hsum
  linarith

lemma sqrt_sub_le_quad {m k : ℝ} (hm : 0 < m) (hk0 : 0 ≤ k) (hkm : k ≤ m / 4) :
    Real.sqrt m - Real.sqrt (m - k) ≤ k / (2 * Real.sqrt m) + k ^ 2 / (6 * m * Real.sqrt m) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsm_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hm.le
  set a := Real.sqrt m - k / (2 * Real.sqrt m) - k ^ 2 / (6 * m * Real.sqrt m)
  have ha_nn : 0 ≤ a := by
    have h1 : k / (2 * Real.sqrt m) ≤ Real.sqrt m / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : k ^ 2 / (6 * m * Real.sqrt m) ≤ Real.sqrt m / 96 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : k ^ 2 ≤ m ^ 2 / 16 := by nlinarith
      nlinarith
    linarith
  have ha_sq : a ^ 2 ≤ m - k := by
    have hsm_ne : Real.sqrt m ≠ 0 := hsm.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have ha_frac : a = (6 * m ^ 2 - 3 * m * k - k ^ 2) / (6 * m * Real.sqrt m) := by
      dsimp only [a]
      field_simp
      rw [hsm_sq]
      ring
    have ha2_frac : a ^ 2 = (6 * m ^ 2 - 3 * m * k - k ^ 2) ^ 2 / (36 * m ^ 3) := by
      rw [ha_frac, div_pow]
      congr 1
      calc (6 * m * Real.sqrt m) ^ 2 = 36 * m ^ 2 * (Real.sqrt m) ^ 2 := by ring
        _ = 36 * m ^ 3 := by rw [hsm_sq]; ring
    have hexp : a ^ 2 - (m - k) =
        -(k ^ 2 / (12 * m)) * (1 - 2 * k / m - k ^ 2 / (3 * m ^ 2)) := by
      rw [ha2_frac]
      field_simp
      ring
    have hinner : 0 ≤ 1 - 2 * k / m - k ^ 2 / (3 * m ^ 2) := by
      have h1 : 2 * k / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm (by norm_num)]; linarith
      have h2 : k ^ 2 / (3 * m ^ 2) ≤ 1 / 48 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hfac : 0 ≤ k ^ 2 / (12 * m) := by positivity
    nlinarith
  have hle : a ≤ Real.sqrt (m - k) := by
    rw [← Real.sqrt_sq ha_nn]
    exact Real.sqrt_le_sqrt ha_sq
  linarith

lemma tail_small_of_ge_15 {u : ℝ} (hu : 15 ≤ u) :
    (3 * u + 1) * Real.exp (-u) ≤ 1 / 7000 := by
  have h1 : u / 5 ≤ Real.exp (u / 5) := by linarith [Real.add_one_le_exp (u / 5)]
  have h2 : (150000 : ℝ) ≤ Real.exp (4 * u / 5) := by
    have h12 : (12 : ℝ) ≤ 4 * u / 5 := by linarith
    have he12 : Real.exp 12 ≤ Real.exp (4 * u / 5) := Real.exp_le_exp.mpr h12
    have hpow : ((79 / 48 : ℝ) ^ 24) ≤ Real.exp 12 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 79 / 48) exp_half_ge_79_48 24
      rw [← Real.exp_nat_mul] at h
      have h12' : ((24 : ℕ) : ℝ) * (1 / 2 : ℝ) = 12 := by norm_num
      rwa [h12'] at h
    have hnum : (150000 : ℝ) ≤ (79 / 48 : ℝ) ^ 24 := by norm_num
    linarith
  have hprod : (u / 5) * 150000 ≤ Real.exp u := by
    have hsplit : Real.exp u = Real.exp (u / 5) * Real.exp (4 * u / 5) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul h1 h2 (by norm_num) (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (by norm_num)]
  nlinarith

private lemma euler_sum_60_le (m : ℕ) :
    ∑ r ∈ Finset.Icc (1 : ℕ) 60,
      ∑ j ∈ Finset.range ((m / (4 * r) + 1) / 2),
        (2 * j + 1) * q (m - r * (2 * j + 1)) ≤ m * q m := by
  rw [euler_recurrence m]
  let oddsM := (Finset.Icc (1 : ℕ) m).filter Odd
  have hRHS : (∑ k ∈ Finset.Icc 1 m, sigmaOdd k * q (m - k)) =
      ∑ d ∈ oddsM, ∑ k ∈ (Finset.Icc 1 m).filter (d ∣ ·), d * q (m - k) := by
    calc ∑ k ∈ Finset.Icc 1 m, sigmaOdd k * q (m - k)
        = ∑ k ∈ Finset.Icc 1 m, ∑ d ∈ k.divisors.filter Odd, d * q (m - k) := by
            refine Finset.sum_congr rfl fun k _ => by rw [sigmaOdd, Finset.sum_mul]
      _ = ∑ k ∈ Finset.Icc 1 m, ∑ d ∈ oddsM, if d ∣ k then d * q (m - k) else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext d
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
            simp only [oddsM, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hdvd, _⟩, hodd⟩
              have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
              have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hdvd
              exact ⟨⟨⟨hd_pos, le_trans hd_le hkm⟩, hodd⟩, hdvd⟩
            · rintro ⟨⟨_, hodd⟩, hdvd⟩
              exact ⟨⟨hdvd, by omega⟩, hodd⟩
      _ = ∑ d ∈ oddsM, ∑ k ∈ Finset.Icc 1 m, if d ∣ k then d * q (m - k) else 0 := Finset.sum_comm
      _ = ∑ d ∈ oddsM, ∑ k ∈ (Finset.Icc 1 m).filter (d ∣ ·), d * q (m - k) := by
            refine Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
  rw [hRHS]
  have hLHS_le : (∑ r ∈ Finset.Icc (1 : ℕ) 60,
        ∑ j ∈ Finset.range ((m / (4 * r) + 1) / 2), (2 * j + 1) * q (m - r * (2 * j + 1))) ≤
      ∑ r ∈ Finset.Icc (1 : ℕ) 60, ∑ d ∈ oddsM, if r * d ≤ m then d * q (m - r * d) else 0 := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [← Finset.sum_filter]
    have hrew : (∑ j ∈ Finset.range ((m / (4 * r) + 1) / 2), (2 * j + 1) * q (m - r * (2 * j + 1))) =
        ∑ d ∈ (Finset.range ((m / (4 * r) + 1) / 2)).image (fun j => 2 * j + 1), d * q (m - r * d) :=
      (Finset.sum_image (f := fun d => d * q (m - r * d)) (g := fun j => 2 * j + 1)
        (fun _ _ _ _ h => by dsimp only at h; omega)).symm
    rw [hrew]
    refine Finset.sum_le_sum_of_subset ?_
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    have hj_lt : j < (m / (4 * r) + 1) / 2 := Finset.mem_range.mp hj
    have h2j1_le : 2 * j + 1 ≤ m / (4 * r) := by omega
    have hk_le4 : 4 * r * (2 * j + 1) ≤ m :=
      le_trans (Nat.mul_le_mul_left (4 * r) h2j1_le) (Nat.mul_div_le m (4 * r))
    have hk_le : r * (2 * j + 1) ≤ m :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)) (by rwa [← mul_assoc])
    have hd_le : 2 * j + 1 ≤ m := le_trans (Nat.le_mul_of_pos_left _ hr1) hk_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hd_le⟩, ⟨j, rfl⟩⟩, hk_le⟩
  refine le_trans hLHS_le ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  rw [← Finset.sum_filter]
  have himg : (∑ r ∈ (Finset.Icc (1 : ℕ) 60).filter (fun r => r * d ≤ m), d * q (m - r * d)) =
      ∑ k ∈ ((Finset.Icc (1 : ℕ) 60).filter (fun r => r * d ≤ m)).image (fun r => r * d),
        d * q (m - k) :=
    (Finset.sum_image (f := fun k => d * q (m - k)) (g := fun r => r * d)
      (fun r₁ _ r₂ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)).symm
  rw [himg]
  refine Finset.sum_le_sum_of_subset ?_
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
  rcases Finset.mem_filter.mp hr with ⟨hrI, hrd⟩
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hd1, hrd⟩, dvd_mul_left d r⟩

private lemma q_exp_step_r {m r : ℕ} (hm : 5200 ≤ m) (hr1 : 1 ≤ r) (hr60 : r ≤ 60) :
    ((1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt (m : ℝ))) * (m : ℝ) *
      ((2 / (177 / 100 : ℝ) ^ 2 * (6999 / 7000) - 28 / (3 * (177 / 100 : ℝ) ^ 3 * 72)) *
        (1 / ((r : ℝ) ^ 2))) ≤
    ∑ j ∈ Finset.range ((m / (4 * r) + 1) / 2),
      ((2 * j + 1 : ℕ) : ℝ) *
        ((1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt ((m - r * (2 * j + 1) : ℕ) : ℝ))) := by
  set α : ℝ := 177 / 100
  set c : ℝ := 1 / 280
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsm_ge : (72 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 72)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 72 ^ 2 ≤ m))
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_le60 : (r : ℝ) ≤ 60 := by exact_mod_cast hr60
  set J := (m / (4 * r) + 1) / 2
  set s := α * (r : ℝ) / (2 * Real.sqrt (m : ℝ))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 3 / 4 := by
    dsimp only [s, α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm : ∀ j ∈ Finset.range J,
      (c * Real.exp (α * Real.sqrt (m : ℝ))) *
        (((2 * j + 1 : ℕ) : ℝ) * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)) -
         (α * (r : ℝ) ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ))) *
           (((2 * j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)))) ≤
      ((2 * j + 1 : ℕ) : ℝ) * (c * Real.exp (α * Real.sqrt ((m - r * (2 * j + 1) : ℕ) : ℝ))) := by
    intro j hj
    have hj_lt : j < J := Finset.mem_range.mp hj
    have h2j1_le : 2 * j + 1 ≤ m / (4 * r) := by omega
    have hk_le4_nat : 4 * r * (2 * j + 1) ≤ m :=
      le_trans (Nat.mul_le_mul_left (4 * r) h2j1_le) (Nat.mul_div_le m (4 * r))
    have hk_le4_nat' : 4 * (r * (2 * j + 1)) ≤ m := by rwa [← mul_assoc]
    have hk_le_nat : r * (2 * j + 1) ≤ m :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)) hk_le4_nat'
    set k : ℝ := ((r * (2 * j + 1) : ℕ) : ℝ)
    have hk0 : 0 ≤ k := by positivity
    have hk_le4 : k ≤ (m : ℝ) / 4 := by
      have h4 : (4 : ℝ) * k ≤ (m : ℝ) := by dsimp only [k]; exact_mod_cast hk_le4_nat'
      linarith
    have hsub_cast : ((m - r * (2 * j + 1) : ℕ) : ℝ) = (m : ℝ) - k := by rw [Nat.cast_sub hk_le_nat]
    rw [hsub_cast]
    have hsq_ineq := sqrt_sub_le_quad hm_pos hk0 hk_le4
    have hlin : α * Real.sqrt (m : ℝ) - s * ((2 * j + 1 : ℕ) : ℝ) -
        α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        α * Real.sqrt ((m : ℝ) - k) := by
      have hsk : s * ((2 * j + 1 : ℕ) : ℝ) = α * k / (2 * Real.sqrt (m : ℝ)) := by
        dsimp only [s, k]; push_cast; ring
      have hm1 := mul_le_mul_of_nonneg_left hsq_ineq (by norm_num [α] : (0 : ℝ) ≤ α)
      have hm2 : α * (k / (2 * Real.sqrt (m : ℝ)) + k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ))) =
          s * ((2 * j + 1 : ℕ) : ℝ) + α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [hsk]; ring
      linarith
    have hexp1 : Real.exp (α * Real.sqrt (m : ℝ)) * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)) *
        Real.exp (-(α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)))) ≤
        Real.exp (α * Real.sqrt ((m : ℝ) - k)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp2 : 1 - α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        Real.exp (-(α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)))) :=
      exp_neg_ge_one_sub _
    have hk_sq : k ^ 2 = (r : ℝ) ^ 2 * ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp only [k]; push_cast; ring
    have hfac_nn : 0 ≤ ((2 * j + 1 : ℕ) : ℝ) * (c * (Real.exp (α * Real.sqrt (m : ℝ)) *
        Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)))) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hexp2 hfac_nn
    have h2 : ((2 * j + 1 : ℕ) : ℝ) * (c * (Real.exp (α * Real.sqrt (m : ℝ)) *
        Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)) *
        Real.exp (-(α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)))))) ≤
        ((2 * j + 1 : ℕ) : ℝ) * (c * Real.exp (α * Real.sqrt ((m : ℝ) - k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (by positivity)
    have hlhs_eq :
        (c * Real.exp (α * Real.sqrt (m : ℝ))) *
          (((2 * j + 1 : ℕ) : ℝ) * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)) -
           (α * (r : ℝ) ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ))) *
             (((2 * j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)))) =
        ((2 * j + 1 : ℕ) : ℝ) * (c * (Real.exp (α * Real.sqrt (m : ℝ)) *
          Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)))) *
          (1 - α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ))) := by
      rw [hk_sq]; ring
    rw [hlhs_eq]
    have h12 : ((2 * j + 1 : ℕ) : ℝ) * (c * (Real.exp (α * Real.sqrt (m : ℝ)) *
        Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)))) *
        Real.exp (-(α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)))) =
        ((2 * j + 1 : ℕ) : ℝ) * (c * (Real.exp (α * Real.sqrt (m : ℝ)) *
          Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)) *
          Real.exp (-(α * k ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ)))))) := by ring
    exact le_trans h1 (h12 ▸ h2)
  have hsum_step := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
  have hS1 := le_trans (sub_le_sub_right (S1_lower hs0 hs1) _) (F1_lower (J := J) hs0 hs1)
  have hu_ge : (15 : ℝ) ≤ s * ((2 * J + 1 : ℕ) : ℝ) := by
    have hJ_nat : m < 4 * r * (2 * J + 1) := by
      have h1 : m / (4 * r) < 2 * J + 1 := by omega
      have h2 := Nat.lt_div_mul_add (a := m) (b := 4 * r) (by omega)
      have h3 : m / (4 * r) * (4 * r) + 4 * r = (m / (4 * r) + 1) * (4 * r) := by ring
      have h4 : (m / (4 * r) + 1) * (4 * r) ≤ (2 * J + 1) * (4 * r) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    have hJ_real : (m : ℝ) < 4 * (r : ℝ) * ((2 * J + 1 : ℕ) : ℝ) := by exact_mod_cast hJ_nat
    have hsu : s * ((2 * J + 1 : ℕ) : ℝ) =
        α * (4 * (r : ℝ) * ((2 * J + 1 : ℕ) : ℝ)) / (8 * Real.sqrt (m : ℝ)) := by
      dsimp only [s]; ring
    rw [hsu]
    have hgt : α * (m : ℝ) / (8 * Real.sqrt (m : ℝ)) <
        α * (4 * (r : ℝ) * ((2 * J + 1 : ℕ) : ℝ)) / (8 * Real.sqrt (m : ℝ)) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_left hJ_real (by norm_num [α])
    have hsimp : α * (m : ℝ) / (8 * Real.sqrt (m : ℝ)) = α * Real.sqrt (m : ℝ) / 8 := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hne : Real.sqrt (m : ℝ) ≠ 0 := hsm_pos.ne'
      calc α * (m : ℝ) / (8 * Real.sqrt (m : ℝ))
          = α * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / (8 * Real.sqrt (m : ℝ)) := by rw [hsq]
        _ = α * Real.sqrt (m : ℝ) / 8 := by field_simp
    rw [hsimp] at hgt
    have : (15 : ℝ) ≤ α * Real.sqrt (m : ℝ) / 8 := by dsimp only [α]; linarith
    linarith
  have htail_le := tail_small_of_ge_15 hu_ge
  have hS1' : (6999 / 7000 : ℝ) / (2 * s ^ 2) ≤
      ∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ)) := by
    have h1 : (3 * (s * ((2 * J + 1 : ℕ) : ℝ)) + 1) *
        Real.exp (-(s * ((2 * J + 1 : ℕ) : ℝ))) / (2 * s ^ 2) ≤ (1 / 7000 : ℝ) / (2 * s ^ 2) :=
      div_le_div_of_nonneg_right htail_le (by positivity)
    have h2 : 1 / (2 * s ^ 2) - (1 / 7000 : ℝ) / (2 * s ^ 2) = (6999 / 7000 : ℝ) / (2 * s ^ 2) := by ring
    exact le_trans (h2 ▸ sub_le_sub_left h1 _) hS1
  have hS3 := F3_upper (J := J) hs0 hs1
  have hS1_simp : (6999 / 7000 : ℝ) / (2 * s ^ 2) =
      (m : ℝ) * (2 / α ^ 2 * (6999 / 7000)) * (1 / (r : ℝ) ^ 2) := by
    have hα_ne : α ≠ 0 := by norm_num [α]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hs2 : s ^ 2 = α ^ 2 * (r : ℝ) ^ 2 / (4 * (m : ℝ)) := by
      dsimp only [s]; rw [div_pow, mul_pow, mul_pow, hsq]; ring
    rw [hs2]; field_simp; ring
  have hS3_simp : (α * (r : ℝ) ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ))) * (7 / (2 * s ^ 4)) =
      (m : ℝ) * (28 / (3 * α ^ 3 * Real.sqrt (m : ℝ))) * (1 / (r : ℝ) ^ 2) := by
    have hα_ne : α ≠ 0 := by norm_num [α]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := hsm_pos.ne'
    have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hs4 : s ^ 4 = α ^ 4 * (r : ℝ) ^ 4 / (16 * (m : ℝ) ^ 2) := by
      have h4 : (Real.sqrt (m : ℝ)) ^ 4 = (m : ℝ) ^ 2 := by
        calc (Real.sqrt (m : ℝ)) ^ 4 = ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 := by rw [hsq]
      dsimp only [s]; rw [div_pow, mul_pow, mul_pow, h4]; ring
    rw [hs4]; field_simp; ring
  have hS3_72 : (m : ℝ) * (28 / (3 * α ^ 3 * Real.sqrt (m : ℝ))) * (1 / (r : ℝ) ^ 2) ≤
      (m : ℝ) * (28 / (3 * α ^ 3 * 72)) * (1 / (r : ℝ) ^ 2) := by
    have hinv : 28 / (3 * α ^ 3 * Real.sqrt (m : ℝ)) ≤ 28 / (3 * α ^ 3 * 72) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hsm_ge (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hm_pos.le) (by positivity)
  have herr_le :
      (α * (r : ℝ) ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ))) *
        (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ))) ≤
      (m : ℝ) * (28 / (3 * α ^ 3 * 72)) * (1 / (r : ℝ) ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_left hS3 (by positivity)) (hS3_simp.symm ▸ hS3_72)
  have hdiff_ge :
      (m : ℝ) * ((2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72)) * (1 / (r : ℝ) ^ 2)) ≤
      (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ))) -
      (α * (r : ℝ) ^ 2 / (6 * (m : ℝ) * Real.sqrt (m : ℝ))) *
        (∑ j ∈ Finset.range J, ((2 * j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-s * ((2 * j + 1 : ℕ) : ℝ))) := by
    have hsub := sub_le_sub (hS1_simp ▸ hS1') herr_le
    have hring : (m : ℝ) * ((2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72)) * (1 / (r : ℝ) ^ 2)) =
        (m : ℝ) * (2 / α ^ 2 * (6999 / 7000)) * (1 / (r : ℝ) ^ 2) -
        (m : ℝ) * (28 / (3 * α ^ 3 * 72)) * (1 / (r : ℝ) ^ 2) := by ring
    exact hring.symm ▸ hsub
  have hmul := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : 0 ≤ c * Real.exp (α * Real.sqrt (m : ℝ)))
  have hrew : (c * Real.exp (α * Real.sqrt (m : ℝ))) * (m : ℝ) *
        ((2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72)) * (1 / (r : ℝ) ^ 2)) =
      (c * Real.exp (α * Real.sqrt (m : ℝ))) *
        ((m : ℝ) * ((2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72)) * (1 / (r : ℝ) ^ 2))) := by ring
  exact le_trans (hrew ▸ hmul) hsum_step

/-- Main lower bound on `q m`: assuming the base range `m < 5200`, strong induction via Euler's
recurrence proves `(1 / 280) * exp (1.77 * √m) ≤ q m` for ALL `m : ℕ`! -/
theorem q_exp_lower_bound
    (hbase : ∀ m : ℕ, m < 5200 → (1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt (m : ℝ)) ≤ (q m : ℝ)) :
    ∀ m : ℕ, (1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt (m : ℝ)) ≤ (q m : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 5200
    · exact hbase m hm
    · push Not at hm
      set α : ℝ := 177 / 100
      set c : ℝ := 1 / 280
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have heuler_nat := euler_sum_60_le m
      have heuler_real :
          (∑ r ∈ Finset.Icc (1 : ℕ) 60,
            ∑ j ∈ Finset.range ((m / (4 * r) + 1) / 2),
              ((2 * j + 1 : ℕ) : ℝ) * (c * Real.exp (α * Real.sqrt ((m - r * (2 * j + 1) : ℕ) : ℝ)))) ≤
          (m : ℝ) * (q m : ℝ) := by
        have hcast : (∑ r ∈ Finset.Icc (1 : ℕ) 60, ∑ j ∈ Finset.range ((m / (4 * r) + 1) / 2),
            ((2 * j + 1 : ℕ) : ℝ) * (q (m - r * (2 * j + 1)) : ℝ)) ≤ (m : ℝ) * (q m : ℝ) := by
          exact_mod_cast heuler_nat
        refine le_trans (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun j hj => ?_) hcast
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hpos : 1 ≤ r * (2 * j + 1) := Nat.mul_pos hr1 (by omega)
        have hlt : m - r * (2 * j + 1) < m := Nat.sub_lt (by omega) hpos
        exact mul_le_mul_of_nonneg_left (ih _ hlt) (by positivity)
      have hr_bound : ∀ r ∈ Finset.Icc (1 : ℕ) 60,
          (c * Real.exp (α * Real.sqrt (m : ℝ))) * (m : ℝ) *
            ((2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72)) * (1 / ((r : ℝ) ^ 2))) ≤
          ∑ j ∈ Finset.range ((m / (4 * r) + 1) / 2),
            ((2 * j + 1 : ℕ) : ℝ) * (c * Real.exp (α * Real.sqrt ((m - r * (2 * j + 1) : ℕ) : ℝ))) := by
        intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr60⟩
        exact q_exp_step_r hm hr1 hr60
      -- Step 3: Sum over r = 1..60 and conclude!
      have htot := le_trans (Finset.sum_le_sum hr_bound) heuler_real
      rw [← Finset.mul_sum, ← Finset.mul_sum] at htot
      have hconst_pos : (0 : ℝ) < 2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72) := by
        dsimp only [α]; norm_num
      have hratio_ge : (1 : ℝ) ≤ (2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72)) *
          (∑ r ∈ Finset.Icc (1 : ℕ) 60, (1 : ℝ) / ((r : ℝ) ^ 2)) := by
        have h1 : (1 : ℝ) ≤ (2 / α ^ 2 * (6999 / 7000) - 28 / (3 * α ^ 3 * 72)) * (1628 / 1000) := by
          dsimp only [α]; norm_num
        exact le_trans h1 (mul_le_mul_of_nonneg_left H2_60_ge hconst_pos.le)
      have hcm_le : (c * Real.exp (α * Real.sqrt (m : ℝ))) * (m : ℝ) ≤ (m : ℝ) * (q m : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hratio_ge
          (by positivity : 0 ≤ (c * Real.exp (α * Real.sqrt (m : ℝ))) * (m : ℝ))
        rw [mul_one] at h1
        exact le_trans h1 htot
      have hcm_le' : (m : ℝ) * (c * Real.exp (α * Real.sqrt (m : ℝ))) ≤ (m : ℝ) * (q m : ℝ) := by
        linarith
      exact le_of_mul_le_mul_left hcm_le' hm_pos

/-! ### Part D: Upper bound on `#(G_le1 n)` via Shift-Max + AM-GM + Midpoint Convexity -/

lemma inA_of_odd {x : ℕ} (hx : Odd x) : inA x := by
  have hx0 : x ≠ 0 := by rcases hx with ⟨k, rfl⟩; omega
  refine ⟨hx0, ?_⟩
  have hnotdvd : ¬ 2 ∣ x := by rcases hx with ⟨k, rfl⟩; omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd]
  exact ⟨0, rfl⟩

/-- 5-line Shift-Max injection: `#(G_le1 n) ≤ #(G_le1 (n + 2r - 1)) + #(G_le1 (n + 2r))` for all `n, r ≥ 1`. -/
theorem G_le1_shift_max {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    #(G_le1 n) ≤ #(G_le1 (n + 2 * r - 1)) + #(G_le1 (n + 2 * r)) := by
  let S_even := (G_le1 n).filter (fun p =>
    ∃ hne : p.parts.toFinset.Nonempty, Even (p.parts.toFinset.max' hne))
  let S_odd := (G_le1 n).filter (fun p =>
    ¬ ∃ hne : p.parts.toFinset.Nonempty, Even (p.parts.toFinset.max' hne))
  have hsplit : #(G_le1 n) = #S_even + #S_odd :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- Helper: bumping the unique max part M of p ∈ G_le1 n by Δ ≥ 1 so that M + Δ is odd stays in G_le1 (n + Δ) and is injective!
  have hbump : ∀ (Δ : ℕ) (hΔ : 1 ≤ Δ) (S : Finset (Nat.Partition n))
      (hS_sub : S ⊆ G_le1 n)
      (hS_odd : ∀ p ∈ S, ∀ hne : p.parts.toFinset.Nonempty, Odd (p.parts.toFinset.max' hne + Δ)),
      #S ≤ #(G_le1 (n + Δ)) := by
    intro Δ hΔ S hS_sub hS_odd
    let f : Nat.Partition n → Nat.Partition (n + Δ) := fun p =>
      if hne : p.parts.toFinset.Nonempty then
        let M := p.parts.toFinset.max' hne
        { parts := (M + Δ) ::ₘ p.parts.erase M
          parts_pos := by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact p.parts_pos (Multiset.mem_of_mem_erase hx')
          parts_sum := by
            have hM : M ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
            have hs : M + (p.parts.erase M).sum = n := by
              simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hM)
            simp only [Multiset.sum_cons]; omega }
      else
        { parts := Multiset.replicate (n + Δ) 1
          parts_pos := by intro x hx; rw [Multiset.eq_of_mem_replicate hx]; omega
          parts_sum := by simp }
    have hne_of : ∀ p : Nat.Partition n, p.parts.toFinset.Nonempty := fun p => by
      have h0 : p.parts ≠ 0 := by intro h; have := p.parts_sum; simp [h] at this; omega
      rcases Multiset.exists_mem_of_ne_zero h0 with ⟨x, hx⟩
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    have hf_mem : ∀ p ∈ S, f p ∈ G_le1 (n + Δ) := by
      intro p hp
      have hpG := hS_sub hp
      have hpnd : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hpG).1).2
      have hbp : #(badPairs p) ≤ 1 := (Finset.mem_filter.mp hpG).2
      have hne := hne_of p
      set M := p.parts.toFinset.max' hne
      have hodd : Odd (M + Δ) := hS_odd p hp hne
      have hf_eq : (f p).parts = (M + Δ) ::ₘ p.parts.erase M := by
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hne)]
      rw [G_le1, Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hf_eq, Multiset.nodup_cons]
        refine ⟨?_, hpnd.erase M⟩
        intro hmem
        have hle := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hmem))
        omega
      · -- Every bad pair of (f p) is already a bad pair of p!
        have hsub : badPairs (f p) ⊆ badPairs p := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨ham, haA, h2am⟩
          have ham' : a ∈ (M + Δ) ::ₘ p.parts.erase M := by rw [← hf_eq]; exact Multiset.mem_toFinset.mp ham
          rw [hf_eq] at h2am
          have ha_pos : 0 < a := Nat.pos_of_ne_zero haA.1
          -- 2*a cannot equal M + Δ (since M + Δ is odd!)
          have h2a_ne : 2 * a ≠ M + Δ := by rcases hodd with ⟨k, hk⟩; omega
          have h2a_er : 2 * a ∈ p.parts.erase M := by
            rcases Multiset.mem_cons.mp h2am with h | h
            · exact absurd h h2a_ne
            · exact h
          have h2a_p : 2 * a ∈ p.parts := Multiset.mem_of_mem_erase h2a_er
          -- And a < 2*a ≤ M < M + Δ, so a ≠ M + Δ!
          have h2a_le : 2 * a ≤ M := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr h2a_p)
          have ha_p : a ∈ p.parts := by
            rcases Multiset.mem_cons.mp ham' with h | h
            · omega
            · exact Multiset.mem_of_mem_erase h
          exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha_p, haA, h2a_p⟩
        exact le_trans (Finset.card_le_card hsub) hbp
    have hf_inj : Set.InjOn f (S : Set (Nat.Partition n)) := by
      intro p₁ _ p₂ _ hEq
      have hne₁ := hne_of p₁
      have hne₂ := hne_of p₂
      set M₁ := p₁.parts.toFinset.max' hne₁
      set M₂ := p₂.parts.toFinset.max' hne₂
      have hparts : (M₁ + Δ) ::ₘ p₁.parts.erase M₁ = (M₂ + Δ) ::ₘ p₂.parts.erase M₂ := by
        have h := congrArg Nat.Partition.parts hEq
        dsimp only [f] at h
        rw [dite_eq_left_of_eq_true (eq_true hne₁), dite_eq_left_of_eq_true (eq_true hne₂)] at h
        exact h
      have hM_eq : M₁ = M₂ := by
        have h1 : M₁ + Δ ∈ (M₂ + Δ) ::ₘ p₂.parts.erase M₂ := hparts ▸ Multiset.mem_cons_self _ _
        have h2 : M₂ + Δ ∈ (M₁ + Δ) ::ₘ p₁.parts.erase M₁ := hparts.symm ▸ Multiset.mem_cons_self _ _
        have hle1 : M₁ ≤ M₂ := by
          rcases Multiset.mem_cons.mp h1 with h | h
          · omega
          · have := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h)); omega
        have hle2 : M₂ ≤ M₁ := by
          rcases Multiset.mem_cons.mp h2 with h | h
          · omega
          · have := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h)); omega
        omega
      have herase : p₁.parts.erase M₁ = p₂.parts.erase M₂ := by
        rw [hM_eq] at hparts ⊢
        exact (Multiset.cons_inj_right (M₂ + Δ)).mp hparts
      have hM1_mem : M₁ ∈ p₁.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne₁)
      have hM2_mem : M₂ ∈ p₂.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne₂)
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase hM1_mem, ← Multiset.cons_erase hM2_mem, herase, hM_eq]
    exact Finset.card_le_card_of_injOn f hf_mem hf_inj
  have h1 : #S_even ≤ #(G_le1 (n + (2 * r - 1))) := by
    refine hbump (2 * r - 1) (by omega) S_even (Finset.filter_subset _ _) fun p hp hne => ?_
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, hev⟩
    rcases hev with ⟨k, hk⟩
    exact ⟨k + r - 1, by omega⟩
  have h2 : #S_odd ≤ #(G_le1 (n + 2 * r)) := by
    refine hbump (2 * r) (by omega) S_odd (Finset.filter_subset _ _) fun p hp hne => ?_
    have hnot := (Finset.mem_filter.mp hp).2
    have hnot_ev : ¬ Even (p.parts.toFinset.max' hne) := fun he => hnot ⟨hne, he⟩
    rcases Nat.not_even_iff_odd.mp hnot_ev with ⟨k, hk⟩
    exact ⟨k + r, by omega⟩
  have heq : n + (2 * r - 1) = n + 2 * r - 1 := by omega
  rw [heq] at h1
  omega

/-- Every positive integer `x` factors uniquely as `a` or `2 * a` with `a ∈ A`. -/
lemma eq_inA_or_two_mul_inA {x : ℕ} (hx : 0 < x) :
    (inA x) ∨ (Even x ∧ inA (x / 2)) := by
  by_cases hev : Even (x.factorization 2)
  · exact Or.inl ⟨by omega, hev⟩
  · right
    have hodd_v : Odd (x.factorization 2) := Nat.not_even_iff_odd.mp hev
    have hv_pos : 0 < x.factorization 2 := by rcases hodd_v with ⟨k, hk⟩; omega
    have h2dvd : 2 ∣ x := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mpr hv_pos
    rcases h2dvd with ⟨y, rfl⟩
    have hy0 : y ≠ 0 := by omega
    have hval : (2 * y).factorization 2 = y.factorization 2 + 1 := by
      rw [Nat.factorization_mul (by norm_num) hy0, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, add_comm]
    rw [hval] at hodd_v
    have hy_ev : Even (y.factorization 2) := by
      rcases hodd_v with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    refine ⟨⟨y, by omega⟩, ?_⟩
    rw [Nat.mul_div_cancel_left y (by norm_num : 0 < 2)]
    exact ⟨hy0, hy_ev⟩

/-- Finite generating function upper bound for `G_le1`:
For every `N : ℕ` and `t > 0`, letting `A_N = (Finset.Icc 1 N).filter inA`:
`∑ k ∈ Finset.range (N + 1), #(G_le1 k) * exp (-k * t) ≤ (1 + ∑ a ∈ A_N, exp (-3at) / (1 + exp (-at) + exp (-2at))) * ∏ a ∈ A_N, (1 + exp (-at) + exp (-2at))`. -/
lemma G_le1_gf_upper (N : ℕ) {t : ℝ} (_ht : 0 < t) :
    let AN := (Finset.Icc 1 N).filter inA
    (∑ k ∈ Finset.range (N + 1), (#(G_le1 k) : ℝ) * Real.exp (-(k : ℝ) * t)) ≤
      (1 + ∑ a ∈ AN, Real.exp (-3 * (a : ℝ) * t) /
          (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t))) *
      ∏ a ∈ AN, (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t)) := by
  intro AN
  -- Represent each p ∈ G_le1 k (k ≤ N) by its choice function c : AN → Fin 4
  -- where 0 ↦ neither, 1 ↦ {a}, 2 ↦ {2a}, 3 ↦ {a, 2a} (at most one a has c a = 3!).
  let weight : ℕ → Fin 4 → ℕ := fun a v =>
    match v with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => 2 * a
    | ⟨3, _⟩ => 3 * a
  let C0 : Finset (AN → Fin 4) := Finset.univ.filter fun f => ∀ a, f a ≠ 3
  let C1 (a₀ : AN) : Finset (AN → Fin 4) := Finset.univ.filter fun f => f a₀ = 3 ∧ ∀ a, a ≠ a₀ → f a ≠ 3
  let Call : Finset (AN → Fin 4) := C0 ∪ AN.attach.biUnion C1
  -- Map each (k, p) with k ≤ N, p ∈ G_le1 k to f : AN → Fin 4
  let toF : (Σ k : ℕ, Nat.Partition k) → (AN → Fin 4) := fun kp a =>
    let has1 := (a : ℕ) ∈ kp.2.parts
    let has2 := 2 * (a : ℕ) ∈ kp.2.parts
    if has1 then (if has2 then 3 else 1) else (if has2 then 2 else 0)
  let Dom : Finset (Σ k : ℕ, Nat.Partition k) := (Finset.range (N + 1)).sigma G_le1
  have hsum_eq : ∀ kp ∈ Dom, ∑ a ∈ AN.attach, weight a (toF kp a) = kp.1 := by
    rintro ⟨k, p⟩ hkp
    rcases Finset.mem_sigma.mp hkp with ⟨hk, hpG⟩
    dsimp only at hk hpG ⊢
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpnd : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hpG).1).2
    have hsum_parts : ∑ x ∈ p.parts.toFinset, x = k := by
      have hval : p.parts.toFinset.val = p.parts := Multiset.dedup_eq_self.mpr hpnd
      calc ∑ x ∈ p.parts.toFinset, x = p.parts.toFinset.val.sum := by simp only [Finset.sum, Multiset.map_id']
        _ = p.parts.sum := by rw [hval]
        _ = k := p.parts_sum
    trans (∑ x ∈ p.parts.toFinset, x)
    swap
    · exact hsum_parts
    have hsplit_w : (∑ a ∈ AN.attach, weight a (toF ⟨k, p⟩ a)) =
        (∑ a ∈ AN, if a ∈ p.parts then a else 0) +
        (∑ a ∈ AN, if 2 * a ∈ p.parts then 2 * a else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_attach AN]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [toF, weight]
      by_cases h1 : (a : ℕ) ∈ p.parts <;> by_cases h2 : 2 * (a : ℕ) ∈ p.parts <;>
        simp only [h1, h2, ↓reduceIte] <;> omega
    rw [hsplit_w]
    have hpart := (Finset.sum_filter_add_sum_filter_not p.parts.toFinset inA id).symm
    dsimp only [id] at hpart
    rw [hpart]
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter, AN, Finset.mem_Icc, Multiset.mem_toFinset]
      constructor
      · rintro ⟨⟨_, hxA⟩, hxp⟩; exact ⟨hxp, hxA⟩
      · rintro ⟨hxp, hxA⟩
        have hx_le : x ≤ k := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hxp
        exact ⟨⟨⟨p.parts_pos hxp, le_trans hx_le hkN⟩, hxA⟩, hxp⟩
    · rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun a => 2 * a) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haAN, h2ap⟩
        have haA : inA a := (Finset.mem_filter.mp haAN).2
        exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h2ap, not_inA_two_mul haA⟩
      · intro a₁ _ a₂ _ h; dsimp only at h; omega
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxp, hnotA⟩
        have hxp' := Multiset.mem_toFinset.mp hxp
        have hx_pos := p.parts_pos hxp'
        rcases eq_inA_or_two_mul_inA hx_pos with hA | ⟨hev, hhalfA⟩
        · exact absurd hA hnotA
        · have hx_le : x ≤ k := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hxp'
          have h2eq : 2 * (x / 2) = x := by rcases hev with ⟨m, rfl⟩; omega
          refine ⟨x / 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hhalfA⟩, by rwa [h2eq]⟩, h2eq⟩
  have hmaps : ∀ kp ∈ Dom, toF kp ∈ Call := by
    intro kp hkp
    rcases Finset.mem_sigma.mp hkp with ⟨hk, hpG⟩
    have hkN : kp.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbp : #(badPairs kp.2) ≤ 1 := (Finset.mem_filter.mp hpG).2
    by_cases h0 : ∀ a : AN, toF kp a ≠ 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · push Not at h0
      rcases h0 with ⟨a₀, ha₀⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_attach _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀, fun a ha_ne => ?_⟩⟩)
      intro ha3
      have hmem_bp : ∀ b : AN, toF kp b = 3 → (b : ℕ) ∈ badPairs kp.2 := by
        intro b hb
        dsimp only [toF] at hb
        have hb1 : (b : ℕ) ∈ kp.2.parts := by by_contra h; simp [h] at hb; split_ifs at hb <;> simp at hb
        have hb2 : 2 * (b : ℕ) ∈ kp.2.parts := by by_contra h; simp [hb1, h] at hb
        exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hb1, (Finset.mem_filter.mp b.2).2, hb2⟩
      have hb_eq : (a : ℕ) = (a₀ : ℕ) :=
        Finset.card_le_one.mp hbp (a : ℕ) (hmem_bp a ha3) (a₀ : ℕ) (hmem_bp a₀ ha₀)
      exact ha_ne (Subtype.ext hb_eq)
  have hinj : Set.InjOn toF (Dom : Set (Σ k : ℕ, Nat.Partition k)) := by
    intro kp₁ hkp₁ kp₂ hkp₂ hEq
    have hk_eq : kp₁.1 = kp₂.1 := by
      rw [← hsum_eq kp₁ hkp₁, ← hsum_eq kp₂ hkp₂, hEq]
    rcases kp₁ with ⟨k₁, p₁⟩; rcases kp₂ with ⟨k₂, p₂⟩
    dsimp only at hk_eq
    subst hk_eq
    congr 1
    have hpnd₁ : p₁.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hkp₁).2).1).2
    have hpnd₂ : p₂.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hkp₂).2).1).2
    have hkN : k₁ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hkp₁).1)
    apply Nat.Partition.ext
    refine (Multiset.Nodup.ext hpnd₁ hpnd₂).mpr fun x => ?_
    by_cases hle : 1 ≤ x ∧ x ≤ N
    · rcases eq_inA_or_two_mul_inA hle.1 with hxA | ⟨hev, hhalfA⟩
      · have hxAN : x ∈ AN := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hle, hxA⟩
        have h := congrFun hEq ⟨x, hxAN⟩
        dsimp only [toF] at h
        by_cases h1 : x ∈ p₁.parts <;> by_cases h2 : 2 * x ∈ p₁.parts <;>
          by_cases h3 : x ∈ p₂.parts <;> by_cases h4 : 2 * x ∈ p₂.parts <;>
          simp [h1, h2, h3, h4] at h ⊢
      · have h2eq : 2 * (x / 2) = x := by rcases hev with ⟨m, rfl⟩; omega
        have hxAN : x / 2 ∈ AN := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hhalfA⟩
        have h := congrFun hEq ⟨x / 2, hxAN⟩
        dsimp only [toF] at h
        rw [h2eq] at h
        by_cases h1 : x / 2 ∈ p₁.parts <;> by_cases h2 : x ∈ p₁.parts <;>
          by_cases h3 : x / 2 ∈ p₂.parts <;> by_cases h4 : x ∈ p₂.parts <;>
          simp [h1, h2, h3, h4] at h ⊢
    · have hnot1 : x ∉ p₁.parts := fun hx => by
        have h1 := p₁.parts_pos hx
        have h2 : x ≤ k₁ := by rw [← p₁.parts_sum]; exact Multiset.le_sum_of_mem hx
        omega
      have hnot2 : x ∉ p₂.parts := fun hx => by
        have h1 := p₂.parts_pos hx
        have h2 : x ≤ k₁ := by rw [← p₂.parts_sum]; exact Multiset.le_sum_of_mem hx
        omega
      simp [hnot1, hnot2]
  -- Now bound LHS by sum over Call!
  have hLHS_eq : (∑ k ∈ Finset.range (N + 1), (#(G_le1 k) : ℝ) * Real.exp (-(k : ℝ) * t)) =
      ∑ kp ∈ Dom, Real.exp (-(kp.1 : ℝ) * t) := by
    symm
    dsimp only [Dom]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => by dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
  rw [hLHS_eq]
  have hstep1 : (∑ kp ∈ Dom, Real.exp (-(kp.1 : ℝ) * t)) ≤
      ∑ f ∈ Call, Real.exp (-((∑ a ∈ AN.attach, weight a (f a) : ℕ) : ℝ) * t) := by
    have hrew : (∑ kp ∈ Dom, Real.exp (-(kp.1 : ℝ) * t)) =
        ∑ kp ∈ Dom, Real.exp (-((∑ a ∈ AN.attach, weight a (toF kp a) : ℕ) : ℝ) * t) :=
      Finset.sum_congr rfl fun kp hkp => by rw [hsum_eq kp hkp]
    rw [hrew, ← Finset.sum_image (f := fun f => Real.exp (-((∑ a ∈ AN.attach, weight a (f a) : ℕ) : ℝ) * t)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨kp, hkp, rfl⟩
    exact hmaps kp hkp
  -- Evaluate sum over Call ≤ sum over C0 + ∑ a₀ ∈ AN.attach, sum over C1 a₀!
  let Φ : (AN → Fin 4) → ℝ := fun f => ∏ a ∈ AN.attach, Real.exp (-(weight a (f a) : ℝ) * t)
  have hPhi : ∀ f : AN → Fin 4,
      Real.exp (-((∑ a ∈ AN.attach, weight a (f a) : ℕ) : ℝ) * t) = Φ f := by
    intro f
    dsimp only [Φ]
    rw [← Real.exp_sum, Nat.cast_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hPhi] at hstep1
  -- C0 and all C1 a₀ are pairwise disjoint, so sum over Call = sum over C0 + ∑ a₀, sum over C1 a₀!
  have hdisj0 : Disjoint C0 (AN.attach.biUnion C1) := by
    rw [Finset.disjoint_left]
    intro f hf0 hf1
    rcases Finset.mem_biUnion.mp hf1 with ⟨a₀, _, hfa₀⟩
    exact (Finset.mem_filter.mp hf0).2 a₀ (Finset.mem_filter.mp hfa₀).2.1
  have hdisj1 : Set.PairwiseDisjoint (AN.attach : Set AN) C1 := by
    intro a₁ _ a₂ _ hne
    change Disjoint (C1 a₁) (C1 a₂)
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have h1 := (Finset.mem_filter.mp hf1).2.1
    have h2 := (Finset.mem_filter.mp hf2).2.2 a₁ hne
    exact h2 h1
  have hCall_eq : (∑ f ∈ Call, Φ f) = (∑ f ∈ C0, Φ f) + ∑ a₀ ∈ AN.attach, ∑ f ∈ C1 a₀, Φ f := by
    dsimp only [Call]
    rw [Finset.sum_union hdisj0, Finset.sum_biUnion hdisj1]
  let termVal : AN → Fin 4 → ℝ := fun a v => Real.exp (-(weight a v : ℝ) * t)
  have hPhi_eq : ∀ f : AN → Fin 4, Φ f = ∏ a : AN, termVal a (f a) := fun _ => rfl
  have hC0 : (∑ f ∈ C0, Φ f) =
      ∏ a ∈ AN, (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t)) := by
    let inc : Fin 3 → Fin 4 := fun v => ⟨v.val, by omega⟩
    let lift : (AN → Fin 3) → (AN → Fin 4) := fun g a => inc (g a)
    have hC0_img : C0 = Finset.univ.image lift := by
      ext f
      simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        refine ⟨fun a => ⟨(f a).val, by
          have := (f a).isLt; have h3 := hf a
          have : (f a).val ≠ 3 := fun h => h3 (Fin.ext h)
          omega⟩, ?_⟩
        ext a; rfl
      · rintro ⟨g, rfl⟩ a h3
        have hlt := (g a).isLt
        have : (g a).val = 3 := congrArg Fin.val h3
        omega
    have hlift_inj : Function.Injective lift := by
      intro g₁ g₂ hEq
      ext a
      have := congrArg Fin.val (congrFun hEq a)
      simpa [lift, inc] using this
    rw [hC0_img, Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
    simp_rw [hPhi_eq]
    have hps := (Fintype.prod_sum (fun (a : AN) (v : Fin 3) => termVal a (inc v))).symm
    rw [hps, ← Finset.prod_coe_sort AN]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_three]
    simp only [termVal, inc, weight, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero,
      Nat.cast_mul, Nat.cast_ofNat]
    congr 1; congr 1; ring_nf
  have hC1 : ∀ a₀ ∈ AN.attach,
      (∑ f ∈ C1 a₀, Φ f) =
        (Real.exp (-3 * (a₀ : ℝ) * t) /
          (1 + Real.exp (-(a₀ : ℝ) * t) + Real.exp (-2 * (a₀ : ℝ) * t))) *
        ∏ a ∈ AN, (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t)) := by
    intro a₀ _
    let inc : Fin 3 → Fin 4 := fun v => ⟨v.val, by omega⟩
    let restT := {a : AN // a ≠ a₀}
    let lift1 : (restT → Fin 3) → (AN → Fin 4) := fun g a =>
      if h : a = a₀ then 3 else inc (g ⟨a, h⟩)
    have hC1_img : C1 a₀ = Finset.univ.image lift1 := by
      ext f
      simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hf0, hfrest⟩
        refine ⟨fun b => ⟨(f b.1).val, by
          have := (f b.1).isLt; have h3 := hfrest b.1 b.2
          have : (f b.1).val ≠ 3 := fun hv => h3 (Fin.ext hv)
          omega⟩, ?_⟩
        ext a
        dsimp only [lift1]
        by_cases h : a = a₀
        · subst h; simp [hf0]
        · simp [h, inc]
      · rintro ⟨g, rfl⟩
        refine ⟨by simp [lift1], fun a ha h3 => ?_⟩
        simp only [lift1, ha, ↓reduceDIte] at h3
        have hlt := (g ⟨a, ha⟩).isLt
        have : (g ⟨a, ha⟩).val = 3 := congrArg Fin.val h3
        omega
    have hlift1_inj : Function.Injective lift1 := by
      intro g₁ g₂ hEq
      funext ⟨a, ha⟩
      have hfa := congrFun hEq a
      simp only [lift1, ha, ↓reduceDIte] at hfa
      exact Fin.ext (by simpa [inc] using congrArg Fin.val hfa)
    rw [hC1_img, Finset.sum_image (fun _ _ _ _ h => hlift1_inj h)]
    simp_rw [hPhi_eq]
    have hsplit_prod : ∀ g : restT → Fin 3,
        (∏ a : AN, termVal a (lift1 g a)) =
        Real.exp (-3 * (a₀ : ℝ) * t) * ∏ b : restT, termVal b.1 (inc (g b)) := by
      intro g
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      congr 1
      · simp only [lift1, ↓reduceDIte, termVal, weight, Nat.cast_mul, Nat.cast_ofNat]
        congr 1; ring
      · symm
        refine Finset.prod_bij (fun (b : restT) _ => b.1)
          (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
          (fun b _ => by simp only [lift1, b.2, ↓reduceDIte]; rfl)
    have hrew_sum : (∑ g : restT → Fin 3, ∏ a : AN, termVal a (lift1 g a)) =
        Real.exp (-3 * (a₀ : ℝ) * t) * ∑ g : restT → Fin 3, ∏ b : restT, termVal b.1 (inc (g b)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => hsplit_prod g
    rw [hrew_sum]
    have hps := (Fintype.prod_sum (fun (b : restT) (v : Fin 3) => termVal b.1 (inc v))).symm
    rw [hps]
    have hinner_val : ∀ b : restT,
        (∑ v : Fin 3, termVal b.1 (inc v)) =
        1 + Real.exp (-(b.1 : ℝ) * t) + Real.exp (-2 * (b.1 : ℝ) * t) := by
      intro b
      rw [Fin.sum_univ_three]
      simp only [termVal, inc, weight, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero,
        Nat.cast_mul, Nat.cast_ofNat]
      congr 1; congr 1; ring_nf
    simp_rw [hinner_val]
    have hprod_rest :
        (∏ b : restT, (1 + Real.exp (-(b.1 : ℝ) * t) + Real.exp (-2 * (b.1 : ℝ) * t))) *
        (1 + Real.exp (-(a₀ : ℝ) * t) + Real.exp (-2 * (a₀ : ℝ) * t)) =
        ∏ a ∈ AN, (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t)) := by
      rw [← Finset.prod_coe_sort AN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀), mul_comm]
      congr 1
      refine Finset.prod_bij (fun (b : restT) _ => b.1)
        (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hden_pos : 0 < 1 + Real.exp (-(a₀ : ℝ) * t) + Real.exp (-2 * (a₀ : ℝ) * t) := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne', mul_assoc, hprod_rest]
  rw [hCall_eq, hC0, Finset.sum_congr rfl hC1, ← Finset.sum_mul,
      Finset.sum_attach AN (fun a : ℕ => Real.exp (-3 * (a : ℝ) * t) /
        (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t)))] at hstep1
  linarith

/-- `∑ a ∈ A_N, exp (-a * s) ≤ 2 / (3 * s)` for all `N : ℕ` and `s > 0`. -/
lemma sum_exp_inA_le (N : ℕ) {s : ℝ} (hs : 0 < s) :
    (∑ a ∈ (Finset.Icc 1 N).filter inA, Real.exp (-(a : ℝ) * s)) ≤ 2 / (3 * s) := by
  let AN := (Finset.Icc 1 N).filter inA
  let P := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let toA : ℕ × ℕ → ℕ := fun pj => 4 ^ pj.1 * (2 * pj.2 + 1)
  have hsub : AN ⊆ P.image toA := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, ha0, haEv⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, haN⟩
    rcases haEv with ⟨p, hp⟩
    have h2p : 2 ^ (2 * p) ∣ a := by
      have hfac : a.factorization 2 = 2 * p := by omega
      rw [← hfac]
      exact Nat.ordProj_dvd a 2
    have h4p : 4 ^ p ∣ a := by
      have : 4 ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
      rwa [this]
    rcases h4p with ⟨q, hq⟩
    have hq_odd : Odd q := by
      by_contra hnot
      rcases Nat.not_odd_iff_even.mp hnot with ⟨r, hr⟩
      have hq2r : q = 2 * r := by omega
      rw [hq2r] at hq
      have ha_eq : a = 2 ^ (2 * p + 1) * r := by
        have : 4 ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
        rw [hq, this, pow_succ]; ring
      have hr0 : r ≠ 0 := by intro h; simp [h] at ha_eq; omega
      have hv : a.factorization 2 = 2 * p + 1 + r.factorization 2 := by
        rw [ha_eq, Nat.factorization_mul (by positivity) hr0, Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization_self Nat.prime_two, mul_one]
      omega
    rcases hq_odd with ⟨j, rfl⟩
    have hp_le : p ≤ N := by
      have h1 : p < 4 ^ p := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) p)
      have h2 : 4 ^ p ≤ a := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hj_le : j ≤ N := by
      have h1 : 2 * j + 1 ≤ a := by rw [hq]; exact Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact Finset.mem_image.mpr ⟨(p, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hq.symm⟩
  have hinj : Set.InjOn toA (P : Set (ℕ × ℕ)) := by
    rintro ⟨p₁, j₁⟩ _ ⟨p₂, j₂⟩ _ hEq
    dsimp only [toA] at hEq
    have hv : ∀ p j : ℕ, (4 ^ p * (2 * j + 1)).factorization 2 = 2 * p := by
      intro p j
      have h4 : 4 ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
      rw [h4, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * j + 1), add_zero]
    have hp_eq : p₁ = p₂ := by
      have := congrArg (fun k => k.factorization 2) hEq
      rw [hv p₁ j₁, hv p₂ j₂] at this; omega
    subst hp_eq
    have hj_eq : 2 * j₁ + 1 = 2 * j₂ + 1 := Nat.eq_of_mul_eq_mul_left (by positivity) hEq
    ext <;> omega
  have h1 : (∑ a ∈ AN, Real.exp (-(a : ℝ) * s)) ≤
      ∑ p ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        Real.exp (-((4 ^ p * (2 * j + 1) : ℕ) : ℝ) * s) := by
    calc ∑ a ∈ AN, Real.exp (-(a : ℝ) * s)
        ≤ ∑ a ∈ P.image toA, Real.exp (-(a : ℝ) * s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      _ = ∑ pj ∈ P, Real.exp (-(toA pj : ℝ) * s) := Finset.sum_image hinj
      _ = _ := Finset.sum_product ..
  have hinner : ∀ p : ℕ,
      (∑ j ∈ Finset.range (N + 1), Real.exp (-((4 ^ p * (2 * j + 1) : ℕ) : ℝ) * s)) ≤
        1 / (2 * (4 : ℝ) ^ p * s) := by
    intro p
    set x := (4 : ℝ) ^ p * s
    have hx : 0 < x := by positivity
    have hrew : (∑ j ∈ Finset.range (N + 1), Real.exp (-((4 ^ p * (2 * j + 1) : ℕ) : ℝ) * s)) =
        Real.exp (-x) * ∑ j ∈ Finset.range (N + 1), (Real.exp (-2 * x)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast [x]; ring
    rw [hrew]
    have hr_lt1 : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr_ne1 : Real.exp (-2 * x) ≠ 1 := hr_lt1.ne
    rw [geom_sum_eq hr_ne1]
    have hden_pos : 0 < 1 - Real.exp (-2 * x) := by linarith
    have hnum_le : 1 - (Real.exp (-2 * x)) ^ (N + 1) ≤ 1 := by
      have : 0 ≤ (Real.exp (-2 * x)) ^ (N + 1) := by positivity
      linarith
    have hstep : Real.exp (-x) * (((Real.exp (-2 * x)) ^ (N + 1) - 1) / (Real.exp (-2 * x) - 1)) ≤
        Real.exp (-x) / (1 - Real.exp (-2 * x)) := by
      have heq : ((Real.exp (-2 * x)) ^ (N + 1) - 1) / (Real.exp (-2 * x) - 1) =
          (1 - (Real.exp (-2 * x)) ^ (N + 1)) / (1 - Real.exp (-2 * x)) := by
        rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ) (Real.exp (-2 * x)), neg_div_neg_eq]
      rw [heq, mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le hnum_le) hden_pos.le
    have hsinh : Real.exp (-x) / (1 - Real.exp (-2 * x)) = 1 / (2 * Real.sinh x) := by
      rw [Real.sinh_eq]
      have he_pos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have he2 : Real.exp (-2 * x) = (Real.exp x)⁻¹ * (Real.exp x)⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [he2, Real.exp_neg]
      have h1 : 1 - (Real.exp x)⁻¹ * (Real.exp x)⁻¹ ≠ 0 := by rw [← he2]; exact hden_pos.ne'
      have h2 : Real.exp x - (Real.exp x)⁻¹ ≠ 0 := by
        have := sinh_gt_self_of_pos hx
        rw [Real.sinh_eq, Real.exp_neg] at this
        linarith
      field_simp
    have hle_x : 1 / (2 * Real.sinh x) ≤ 1 / (2 * (4 : ℝ) ^ p * s) := by
      have hx_eq : 2 * (4 : ℝ) ^ p * s = 2 * x := by dsimp only [x]; ring
      rw [hx_eq]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith [sinh_gt_self_of_pos hx]
    exact le_trans hstep (hsinh ▸ hle_x)
  have houter : (∑ p ∈ Finset.range (N + 1), (1 : ℝ) / (2 * (4 : ℝ) ^ p * s)) ≤ 2 / (3 * s) := by
    have hrew : (∑ p ∈ Finset.range (N + 1), (1 : ℝ) / (2 * (4 : ℝ) ^ p * s)) =
        (1 / (2 * s)) * ∑ p ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [one_div_pow]; field_simp
    rw [hrew, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 4 : ℝ) ^ (N + 1) := by positivity
    have hgeom : ((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
      have hid : ((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ (N + 1)) := by ring
      linarith
    have hs_pos : 0 ≤ 1 / (2 * s) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hgeom hs_pos
    calc (1 / (2 * s)) * (((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1))
        ≤ (1 / (2 * s)) * (4 / 3) := hmul
      _ = 2 / (3 * s) := by ring
  exact le_trans h1 (le_trans (Finset.sum_le_sum fun p _ => hinner p) houter)

/-- AM-GM bound on the single-bad-pair factor in `G_le1_gf_upper`. -/
lemma sum_badpair_factor_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ a ∈ (Finset.Icc 1 N).filter inA,
      Real.exp (-3 * (a : ℝ) * t) /
        (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t))) ≤ 1 / (9 * t) := by
  have hterm : ∀ a ∈ (Finset.Icc 1 N).filter inA,
      Real.exp (-3 * (a : ℝ) * t) /
        (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t)) ≤
      (1 / 3) * Real.exp (-(a : ℝ) * (2 * t)) := by
    intro a _
    set u := Real.exp (-(a : ℝ) * t) with hu_def
    have hu_pos : 0 < u := Real.exp_pos _
    have hu2 : Real.exp (-2 * (a : ℝ) * t) = u ^ 2 := by
      rw [hu_def, sq, ← Real.exp_add]; congr 1; ring
    have hu2' : Real.exp (-(a : ℝ) * (2 * t)) = u ^ 2 := by
      rw [hu_def, sq, ← Real.exp_add]; congr 1; ring
    have hu3 : Real.exp (-3 * (a : ℝ) * t) = u ^ 3 := by
      rw [hu_def, pow_succ, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hu2, hu2', hu3]
    have hamgm : 3 * u ≤ 1 + u + u ^ 2 := by nlinarith [sq_nonneg (1 - u)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ ∑ a ∈ (Finset.Icc 1 N).filter inA, (1 / 3 : ℝ) * Real.exp (-(a : ℝ) * (2 * t)) :=
        Finset.sum_le_sum hterm
    _ = (1 / 3) * ∑ a ∈ (Finset.Icc 1 N).filter inA, Real.exp (-(a : ℝ) * (2 * t)) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / 3) * (2 / (3 * (2 * t))) :=
        mul_le_mul_of_nonneg_left (sum_exp_inA_le N (by linarith)) (by norm_num)
    _ = 1 / (9 * t) := by ring

/-! ### Part E: Direct algebraic midpoint convexity & `∫_0^M log(1 + e^{-x} + e^{-2x}) dx ≤ π² / 9` -/

noncomputable def gLog (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x) + Real.exp (-2 * x))

lemma gLog_continuous : Continuous gLog := by
  unfold gLog
  refine Continuous.log ?_ (fun x => by positivity)
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).add
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- Direct 3-line algebraic midpoint convexity of `gLog`: NO second derivative needed! -/
lemma two_mul_gLog_le (c δ : ℝ) : 2 * gLog c ≤ gLog (c - δ) + gLog (c + δ) := by
  unfold gLog
  set v := Real.exp (-c) with hv_def
  set r := Real.exp δ with hr_def
  have hv : 0 < v := Real.exp_pos _
  have hr : 0 < r := Real.exp_pos _
  have h1 : Real.exp (-(c - δ)) = r * v := by rw [hr_def, hv_def, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-2 * (c - δ)) = r ^ 2 * v ^ 2 := by
    rw [hr_def, hv_def, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(c + δ)) = v / r := by
    rw [hr_def, hv_def, ← Real.exp_sub]; congr 1; ring
  have h4 : Real.exp (-2 * (c + δ)) = v ^ 2 / r ^ 2 := by
    rw [hr_def, hv_def, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have h5 : Real.exp (-2 * c) = v ^ 2 := by rw [hv_def, sq, ← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, h4, h5]
  rw [← Real.log_mul (by positivity) (by positivity),
      show (2 : ℝ) * Real.log (1 + v + v ^ 2) = Real.log ((1 + v + v ^ 2) ^ 2) by
        rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by positivity) ?_
  have hid :
      (1 + r * v + r ^ 2 * v ^ 2) * (1 + v / r + v ^ 2 / r ^ 2) - (1 + v + v ^ 2) ^ 2 =
      (r - 1) ^ 2 / r * v + (r ^ 2 - 1) ^ 2 / r ^ 2 * v ^ 2 + (r - 1) ^ 2 / r * v ^ 3 := by
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp; ring
  have hnn : 0 ≤ (r - 1) ^ 2 / r * v + (r ^ 2 - 1) ^ 2 / r ^ 2 * v ^ 2 + (r - 1) ^ 2 / r * v ^ 3 := by
    positivity
  linarith

/-- Block function `B_m(u) = u^(3m+1)/(3m+1) + u^(3m+2)/(3m+2) - 2*u^(3m+3)/(3m+3)`. -/
noncomputable def blockB (m : ℕ) (u : ℝ) : ℝ :=
  u ^ (3 * m + 1) / ((3 * m + 1 : ℕ) : ℝ) +
  u ^ (3 * m + 2) / ((3 * m + 2 : ℕ) : ℝ) -
  2 * u ^ (3 * m + 3) / ((3 * m + 3 : ℕ) : ℝ)

lemma blockB_mono (m : ℕ) : MonotoneOn (blockB m) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · unfold blockB; fun_prop
  · unfold blockB; fun_prop
  · intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt (blockB m) (u ^ (3 * m) * (1 - u) * (1 + 2 * u)) u := by
      unfold blockB
      have h1 := (hasDerivAt_pow (3 * m + 1) u).div_const ((3 * m + 1 : ℕ) : ℝ)
      have h2 := (hasDerivAt_pow (3 * m + 2) u).div_const ((3 * m + 2 : ℕ) : ℝ)
      have h3 := ((hasDerivAt_pow (3 * m + 3) u).const_mul (2 : ℝ)).div_const ((3 * m + 3 : ℕ) : ℝ)
      convert (h1.add h2).sub h3 using 1
      have hne1 : ((3 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((3 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : ((3 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have he1 : 3 * m + 1 - 1 = 3 * m := by omega
      have he2 : 3 * m + 2 - 1 = 3 * m + 1 := by omega
      have he3 : 3 * m + 3 - 1 = 3 * m + 2 := by omega
      rw [he1, he2, he3]
      field_simp; ring
    rw [hd.deriv]
    have hu0 : 0 ≤ u := hu.1.le
    have h1 : 0 ≤ u ^ (3 * m) := by positivity
    have h2 : 0 ≤ 1 - u := by linarith [hu.2]
    have h3 : 0 ≤ 1 + 2 * u := by linarith [hu.1]
    positivity

lemma blockB_nonneg (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ blockB m u := by
  have h0 : blockB m 0 = 0 := by simp [blockB]
  rw [← h0]
  exact blockB_mono m ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0

lemma blockB_le_one (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : blockB m u ≤ blockB m 1 :=
  blockB_mono m ⟨hu0, hu1⟩ ⟨zero_le_one, le_rfl⟩ hu1

lemma blockB_one_le (m : ℕ) : blockB m 1 ≤ 3 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  unfold blockB
  simp only [one_pow, mul_one]
  have hne1 : ((3 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((3 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : ((3 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (1 : ℝ) / ((3 * m + 1 : ℕ) : ℝ) + 1 / ((3 * m + 2 : ℕ) : ℝ) - 2 / ((3 * m + 3 : ℕ) : ℝ) =
      2 / (((3 * m + 1 : ℕ) : ℝ) * ((3 * m + 3 : ℕ) : ℝ)) +
      1 / (((3 * m + 2 : ℕ) : ℝ) * ((3 * m + 3 : ℕ) : ℝ)) := by
    field_simp; push_cast; ring
  rw [h1]
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have ha : 2 / (((3 * m + 1 : ℕ) : ℝ) * ((3 * m + 3 : ℕ) : ℝ)) ≤ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) hm_pos
    push_cast; nlinarith
  have hb : 1 / (((3 * m + 2 : ℕ) : ℝ) * ((3 * m + 3 : ℕ) : ℝ)) ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) hm_pos
    push_cast; nlinarith
  have hadd : (2 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2 = 3 / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
  linarith

lemma summable_blockB_one : Summable (fun m => blockB m 1) := by
  have hz : Summable (fun m : ℕ => (3 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have h := (hasSum_zeta_two.summable.comp_injective Nat.succ_injective).mul_left (3 : ℝ)
    convert h using 1
    ext m
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring
  exact Summable.of_nonneg_of_le (fun m => blockB_nonneg m zero_le_one le_rfl) blockB_one_le hz

lemma sum_blockB_eq (K : ℕ) (u : ℝ) :
    (∑ m ∈ Finset.range K, blockB m u) =
      (∑ k ∈ Finset.range (3 * K), u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) -
      (∑ m ∈ Finset.range K, (u ^ 3) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
    rw [Finset.sum_range_succ, ih, h3, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
    unfold blockB
    have hpow : (u ^ 3) ^ (k + 1) = u ^ (3 * k + 3) := by rw [← pow_mul, Nat.mul_succ]
    have h3k3 : ((3 * k + 3 : ℕ) : ℝ) = 3 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hpow]
    have h2 : (3 * k + 1 + 1 : ℕ) = 3 * k + 2 := by omega
    have h3' : (3 * k + 1 + 1 + 1 : ℕ) = 3 * k + 3 := by omega
    rw [h2, h3', h3k3]
    field_simp; ring

lemma tendsto_sum_blockB {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun K => ∑ m ∈ Finset.range K, blockB m (Real.exp (-x)))
      Filter.atTop (nhds (gLog x)) := by
  set u := Real.exp (-x) with hu_def
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu_abs : |u| < 1 := by rw [abs_of_pos hu0]; exact hu1
  have hu3_abs : |u ^ 3| < 1 := by
    rw [abs_of_pos (by positivity)]
    nlinarith [sq_nonneg u]
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hu_abs).tendsto_sum_nat
  have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one hu3_abs).tendsto_sum_nat
  have h1' : Filter.Tendsto (fun K => ∑ k ∈ Finset.range (3 * K), u ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (-Real.log (1 - u))) := by
    have hcomp : Filter.Tendsto (fun K => ∑ k ∈ Finset.range (3 * K), u ^ (k + 1) / ((k : ℝ) + 1))
        Filter.atTop (nhds (-Real.log (1 - u))) :=
      h1.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩))
    simpa [Nat.cast_add, Nat.cast_one] using hcomp
  have h2' : Filter.Tendsto (fun K => ∑ m ∈ Finset.range K, (u ^ 3) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (-Real.log (1 - u ^ 3))) := by
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hsub := h1'.sub h2'
  have hlim : -Real.log (1 - u) - -Real.log (1 - u ^ 3) = gLog x := by
    unfold gLog
    have h2u : Real.exp (-2 * x) = u ^ 2 := by rw [hu_def, sq, ← Real.exp_add]; congr 1; ring
    rw [← hu_def, h2u]
    have hfac : 1 - u ^ 3 = (1 - u) * (1 + u + u ^ 2) := by ring
    rw [hfac, Real.log_mul (by linarith) (by positivity)]
    ring
  rw [hlim] at hsub
  simpa only [sum_blockB_eq] using hsub

lemma gLog_le_partial_add_tail (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    gLog x ≤ (∑ m ∈ Finset.range K, blockB m (Real.exp (-x))) +
      ∑' m : ℕ, blockB (m + K) 1 := by
  have hpos_case : ∀ y : ℝ, 0 < y →
      gLog y ≤ (∑ m ∈ Finset.range K, blockB m (Real.exp (-y))) +
        ∑' m : ℕ, blockB (m + K) 1 := by
    intro y hy
    have hu0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
    have hu1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hshift : Summable (fun m => blockB (m + K) 1) :=
      summable_blockB_one.comp_injective (add_left_injective K)
    have hlim_y := tendsto_sum_blockB hy
    have hle_L : ∀ L : ℕ,
        (∑ m ∈ Finset.range (L + K), blockB m (Real.exp (-y))) ≤
          (∑ m ∈ Finset.range K, blockB m (Real.exp (-y))) +
          (∑ m ∈ Finset.range L, blockB (m + K) 1) := by
      intro L
      rw [Nat.add_comm L K, Finset.sum_range_add]
      gcongr with m _
      rw [add_comm]
      exact blockB_le_one _ hu0 hu1
    have hlim_lhs : Filter.Tendsto (fun L => ∑ m ∈ Finset.range (L + K), blockB m (Real.exp (-y)))
        Filter.atTop (nhds (gLog y)) :=
      hlim_y.comp (Filter.tendsto_add_atTop_nat K)
    have hlim_rhs : Filter.Tendsto
        (fun L => (∑ m ∈ Finset.range K, blockB m (Real.exp (-y))) +
          ∑ m ∈ Finset.range L, blockB (m + K) 1)
        Filter.atTop (nhds ((∑ m ∈ Finset.range K, blockB m (Real.exp (-y))) +
          ∑' m : ℕ, blockB (m + K) 1)) :=
      tendsto_const_nhds.add hshift.hasSum.tendsto_sum_nat
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hle_L)
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hL : Filter.Tendsto (fun n : ℕ => gLog (1 / ((n + 1 : ℕ) : ℝ))) Filter.atTop (nhds (gLog 0)) :=
      gLog_continuous.continuousAt.tendsto.comp hseq
    have hcontR : Continuous (fun z : ℝ => (∑ m ∈ Finset.range K, blockB m (Real.exp (-z))) +
        ∑' m : ℕ, blockB (m + K) 1) := by
      refine Continuous.add ?_ continuous_const
      clear hpos_case hseq hL
      induction K with
      | zero => simp [continuous_const]
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (by unfold blockB; fun_prop)
    have hR := hcontR.continuousAt.tendsto.comp hseq
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun n =>
      hpos_case _ (by positivity))
  · exact hpos_case x hpos

lemma integral_exp_neg_mul (k : ℕ) (hk : 1 ≤ k) (R : ℝ) :
    ∫ x in (0 : ℝ)..R, Real.exp (-((k : ℝ) * x)) = (1 - Real.exp (-((k : ℝ) * R))) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have h1 : (∫ x in (0 : ℝ)..R, Real.exp (-((k : ℝ) * x))) =
      ∫ x in (0 : ℝ)..R, Real.exp ((-(k : ℝ)) * x) := by
    refine intervalIntegral.integral_congr fun x _ => by ring_nf
  rw [h1, intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) (neg_ne_zero.mpr hk_ne),
      integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp; ring

lemma integral_blockB_le (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (∫ x in (0 : ℝ)..M, blockB m (Real.exp (-x))) ≤
      1 / ((3 * m + 1 : ℕ) : ℝ) ^ 2 + 1 / ((3 * m + 2 : ℕ) : ℝ) ^ 2 -
      2 / ((3 * m + 3 : ℕ) : ℝ) ^ 2 := by
  have hcont : Continuous (fun x => blockB m (Real.exp (-x))) := by unfold blockB; fun_prop
  have hle_R : ∀ R : ℝ, M ≤ R →
      (∫ x in (0 : ℝ)..M, blockB m (Real.exp (-x))) ≤
        (1 - Real.exp (-((3 * m + 1 : ℕ) : ℝ) * R)) / ((3 * m + 1 : ℕ) : ℝ) ^ 2 +
        (1 - Real.exp (-((3 * m + 2 : ℕ) : ℝ) * R)) / ((3 * m + 2 : ℕ) : ℝ) ^ 2 -
        2 * (1 - Real.exp (-((3 * m + 3 : ℕ) : ℝ) * R)) / ((3 * m + 3 : ℕ) : ℝ) ^ 2 := by
    intro R hMR
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 M)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) M R)
    have hnn : 0 ≤ ∫ x in M..R, blockB m (Real.exp (-x)) := by
      refine intervalIntegral.integral_nonneg hMR fun x hx => ?_
      exact blockB_nonneg m (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
    have hstep : (∫ x in (0 : ℝ)..M, blockB m (Real.exp (-x))) ≤
        ∫ x in (0 : ℝ)..R, blockB m (Real.exp (-x)) := by linarith
    have heval : (∫ x in (0 : ℝ)..R, blockB m (Real.exp (-x))) =
        (1 - Real.exp (-((3 * m + 1 : ℕ) : ℝ) * R)) / ((3 * m + 1 : ℕ) : ℝ) ^ 2 +
        (1 - Real.exp (-((3 * m + 2 : ℕ) : ℝ) * R)) / ((3 * m + 2 : ℕ) : ℝ) ^ 2 -
        2 * (1 - Real.exp (-((3 * m + 3 : ℕ) : ℝ) * R)) / ((3 * m + 3 : ℕ) : ℝ) ^ 2 := by
      have hterm : ∀ k : ℕ, 1 ≤ k →
          (∫ x in (0 : ℝ)..R, (Real.exp (-x)) ^ k / (k : ℝ)) =
            (1 - Real.exp (-((k : ℝ) * R))) / (k : ℝ) ^ 2 := by
        intro k hk
        have hrew : (fun x => (Real.exp (-x)) ^ k / (k : ℝ)) =
            fun x => Real.exp (-((k : ℝ) * x)) / (k : ℝ) := by
          ext x; rw [← Real.exp_nat_mul]; congr 2; ring
        rw [hrew, intervalIntegral.integral_div, integral_exp_neg_mul k hk R, div_div, sq]
      unfold blockB
      have hi1 : IntervalIntegrable (fun x => (Real.exp (-x)) ^ (3 * m + 1) / ((3 * m + 1 : ℕ) : ℝ))
          MeasureTheory.volume 0 R := (by fun_prop : Continuous _).intervalIntegrable 0 R
      have hi2 : IntervalIntegrable (fun x => (Real.exp (-x)) ^ (3 * m + 2) / ((3 * m + 2 : ℕ) : ℝ))
          MeasureTheory.volume 0 R := (by fun_prop : Continuous _).intervalIntegrable 0 R
      have hi3 : IntervalIntegrable (fun x => 2 * (Real.exp (-x)) ^ (3 * m + 3) / ((3 * m + 3 : ℕ) : ℝ))
          MeasureTheory.volume 0 R := (by fun_prop : Continuous _).intervalIntegrable 0 R
      rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
      have h3 : (∫ x in (0 : ℝ)..R, 2 * (Real.exp (-x)) ^ (3 * m + 3) / ((3 * m + 3 : ℕ) : ℝ)) =
          2 * (∫ x in (0 : ℝ)..R, (Real.exp (-x)) ^ (3 * m + 3) / ((3 * m + 3 : ℕ) : ℝ)) := by
        simp_rw [mul_div_assoc]; exact intervalIntegral.integral_const_mul _ _
      rw [h3, hterm (3 * m + 1) (by omega), hterm (3 * m + 2) (by omega),
          hterm (3 * m + 3) (by omega)]
      simp_rw [neg_mul]
      ring
    linarith
  have htend : ∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto (fun R : ℝ => (1 - Real.exp (-(k : ℝ) * R)) / (k : ℝ) ^ 2)
        Filter.atTop (nhds (1 / (k : ℝ) ^ 2)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hexp0 : Filter.Tendsto (fun R : ℝ => Real.exp (-(k : ℝ) * R)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun R : ℝ => -(k : ℝ) * R) Filter.atTop Filter.atBot := by
        have h := Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hk_pos)
        convert h using 1; ext R; simp [neg_mul]
      exact Real.tendsto_exp_atBot.comp h1
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
    simpa using hnum.div_const ((k : ℝ) ^ 2)
  have hlim : Filter.Tendsto (fun R : ℝ =>
      (1 - Real.exp (-((3 * m + 1 : ℕ) : ℝ) * R)) / ((3 * m + 1 : ℕ) : ℝ) ^ 2 +
      (1 - Real.exp (-((3 * m + 2 : ℕ) : ℝ) * R)) / ((3 * m + 2 : ℕ) : ℝ) ^ 2 -
      2 * (1 - Real.exp (-((3 * m + 3 : ℕ) : ℝ) * R)) / ((3 * m + 3 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (1 / ((3 * m + 1 : ℕ) : ℝ) ^ 2 + 1 / ((3 * m + 2 : ℕ) : ℝ) ^ 2 -
        2 / ((3 * m + 3 : ℕ) : ℝ) ^ 2)) := by
    have h3 := (htend (3 * m + 3) (by omega)).const_mul (2 : ℝ)
    simp_rw [mul_div_assoc', mul_one] at h3
    exact ((htend (3 * m + 1) (by omega)).add (htend (3 * m + 2) (by omega))).sub h3
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨M, hle_R⟩)

lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k t hk ih =>
    have hk_int : IntervalIntegrable (f k) MeasureTheory.volume a b :=
      hf k (Finset.mem_insert_self k t)
    have ht_int : ∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
      clear ih hk hk_int hf
      induction t using Finset.induction with
      | empty => simp [intervalIntegrable_const]
      | @insert j u hj ihu =>
        have h1 : IntervalIntegrable (f j) MeasureTheory.volume a b := ht_int j (Finset.mem_insert_self j u)
        have h2 := ihu fun i hi => ht_int i (Finset.mem_insert_of_mem hi)
        have hrew : (fun x => ∑ i ∈ insert j u, f i x) = fun x => f j x + ∑ i ∈ u, f i x := by
          ext x; exact Finset.sum_insert hj
        rw [hrew]; exact h1.add h2
    have hrew : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [hrew, intervalIntegral.integral_add hk_int hsum_int, ih ht_int, Finset.sum_insert hk]

/-- Master integral bound: `∫ x in 0..M, log(1 + e^{-x} + e^{-2x}) ≤ π² / 9` for all `M ≥ 0`. -/
lemma integral_gLog_le_pi_sq_div_nine {M : ℝ} (hM : 0 ≤ M) :
    (∫ x in (0 : ℝ)..M, gLog x) ≤ Real.pi ^ 2 / 9 := by
  have hK_bound : ∀ K : ℕ,
      (∫ x in (0 : ℝ)..M, gLog x) ≤
        (∑ n ∈ Finset.range (3 * K), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) -
        (1 / 3) * (∑ m ∈ Finset.range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) +
        M * (∑' m : ℕ, blockB (m + K) 1) := by
    intro K
    have hi_lhs : IntervalIntegrable gLog MeasureTheory.volume 0 M :=
      gLog_continuous.intervalIntegrable 0 M
    have hi_term : ∀ m ∈ Finset.range K,
        IntervalIntegrable (fun x => blockB m (Real.exp (-x))) MeasureTheory.volume 0 M := by
      intro m _; exact (by unfold blockB; fun_prop : Continuous _).intervalIntegrable 0 M
    have hi_sum : IntervalIntegrable (fun x => ∑ m ∈ Finset.range K, blockB m (Real.exp (-x)))
        MeasureTheory.volume 0 M := by
      have hcs : Continuous (fun x : ℝ => ∑ m ∈ Finset.range K, blockB m (Real.exp (-x))) := by
        clear hi_lhs hi_term
        induction K with
        | zero => simp [continuous_const]
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (by unfold blockB; fun_prop)
      exact hcs.intervalIntegrable 0 M
    have hi_rhs : IntervalIntegrable (fun x =>
        (∑ m ∈ Finset.range K, blockB m (Real.exp (-x))) + ∑' m : ℕ, blockB (m + K) 1)
        MeasureTheory.volume 0 M := hi_sum.add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on hM hi_lhs hi_rhs
      (fun x hx => gLog_le_partial_add_tail K hx.1)
    rw [intervalIntegral.integral_add hi_sum intervalIntegrable_const,
        intervalIntegral_finset_sum_fun (Finset.range K) (fun m x => blockB m (Real.exp (-x))) 0 M hi_term,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hsum_le : (∑ m ∈ Finset.range K, ∫ x in (0 : ℝ)..M, blockB m (Real.exp (-x))) ≤
        ∑ m ∈ Finset.range K, (1 / ((3 * m + 1 : ℕ) : ℝ) ^ 2 +
          1 / ((3 * m + 2 : ℕ) : ℝ) ^ 2 - 2 / ((3 * m + 3 : ℕ) : ℝ) ^ 2) :=
      Finset.sum_le_sum fun m _ => integral_blockB_le m hM
    have halg : (∑ m ∈ Finset.range K, (1 / ((3 * m + 1 : ℕ) : ℝ) ^ 2 +
          1 / ((3 * m + 2 : ℕ) : ℝ) ^ 2 - 2 / ((3 * m + 3 : ℕ) : ℝ) ^ 2)) =
        (∑ n ∈ Finset.range (3 * K), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) -
        (1 / 3) * (∑ m ∈ Finset.range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
      clear hi_lhs hi_term hi_sum hi_rhs hmono hsum_le
      induction K with
      | zero => simp
      | succ k ih =>
        have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
        rw [Finset.sum_range_succ, ih, h3, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ]
        have h2 : (3 * k + 1 + 1 : ℕ) = 3 * k + 2 := by omega
        have h3' : (3 * k + 1 + 1 + 1 : ℕ) = 3 * k + 3 := by omega
        have h3k3 : ((3 * k + 3 : ℕ) : ℝ) = 3 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [h2, h3', h3k3]
        field_simp; ring
    linarith
  have hzeta_shift : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
    have h0 := hasSum_zeta_two.tendsto_sum_nat
    have hshift : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + 1), (1 : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds (Real.pi ^ 2 / 6)) := h0.comp (Filter.tendsto_add_atTop_nat 1)
    have heq : ∀ K : ℕ, (∑ n ∈ Finset.range (K + 1), (1 : ℝ) / (n : ℝ) ^ 2) =
        ∑ n ∈ Finset.range K, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      intro K; rw [Finset.sum_range_succ']; simp
    simpa only [heq] using hshift
  have h3K : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (3 * K), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) :=
    hzeta_shift.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩))
  have htail0 : Filter.Tendsto (fun K : ℕ => ∑' m : ℕ, blockB (m + K) 1) Filter.atTop (nhds 0) := by
    have hpart := summable_blockB_one.hasSum.tendsto_sum_nat
    have htsum_eq : ∀ K : ℕ, (∑' m : ℕ, blockB (m + K) 1) =
        (∑' m : ℕ, blockB m 1) - ∑ m ∈ Finset.range K, blockB m 1 := by
      intro K
      have hsplit := summable_blockB_one.sum_add_tsum_nat_add K
      linarith
    simp_rw [htsum_eq]
    simpa using (tendsto_const_nhds (x := ∑' m : ℕ, blockB m 1)).sub hpart
  have hlim := (h3K.sub (hzeta_shift.const_mul (1 / 3 : ℝ))).add (htail0.const_mul M)
  have hval : Real.pi ^ 2 / 6 - 1 / 3 * (Real.pi ^ 2 / 6) + M * 0 = Real.pi ^ 2 / 9 := by ring
  rw [hval] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hK_bound)

/-- Sum of `log(1 + e^{-at} + e^{-2at})` over `a ∈ A_N` is at most `2 π² / (27 t)`. -/
lemma sum_gLog_inA_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ a ∈ (Finset.Icc 1 N).filter inA, gLog ((a : ℝ) * t)) ≤ 2 * Real.pi ^ 2 / (27 * t) := by
  let AN := (Finset.Icc 1 N).filter inA
  let P := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let toA : ℕ × ℕ → ℕ := fun pj => 4 ^ pj.1 * (2 * pj.2 + 1)
  have hsub : AN ⊆ P.image toA := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, ha0, haEv⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, haN⟩
    rcases haEv with ⟨p, hp⟩
    have h4p : 4 ^ p ∣ a := by
      have hfac : a.factorization 2 = 2 * p := by omega
      have h2p : 2 ^ (2 * p) ∣ a := by rw [← hfac]; exact Nat.ordProj_dvd a 2
      have : 4 ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
      rwa [this]
    rcases h4p with ⟨q, hq⟩
    have hq_odd : Odd q := by
      by_contra hnot
      rcases Nat.not_odd_iff_even.mp hnot with ⟨r, hr⟩
      have hq2r : q = 2 * r := by omega
      rw [hq2r] at hq
      have ha_eq : a = 2 ^ (2 * p + 1) * r := by
        have : 4 ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
        rw [hq, this, pow_succ]; ring
      have hr0 : r ≠ 0 := by intro h; simp [h] at ha_eq; omega
      have hv : a.factorization 2 = 2 * p + 1 + r.factorization 2 := by
        rw [ha_eq, Nat.factorization_mul (by positivity) hr0, Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization_self Nat.prime_two, mul_one]
      omega
    rcases hq_odd with ⟨j, rfl⟩
    have hp_le : p ≤ N := by
      have h1 : p < 4 ^ p := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) p)
      have h2 : 4 ^ p ≤ a := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hj_le : j ≤ N := by
      have h1 : 2 * j + 1 ≤ a := by rw [hq]; exact Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact Finset.mem_image.mpr ⟨(p, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hq.symm⟩
  have hinj : Set.InjOn toA (P : Set (ℕ × ℕ)) := by
    rintro ⟨p₁, j₁⟩ _ ⟨p₂, j₂⟩ _ hEq
    dsimp only [toA] at hEq
    have hv : ∀ p j : ℕ, (4 ^ p * (2 * j + 1)).factorization 2 = 2 * p := by
      intro p j
      have h4 : 4 ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
      rw [h4, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * j + 1), add_zero]
    have hp_eq : p₁ = p₂ := by
      have := congrArg (fun k => k.factorization 2) hEq
      rw [hv p₁ j₁, hv p₂ j₂] at this; omega
    subst hp_eq
    have hj_eq : 2 * j₁ + 1 = 2 * j₂ + 1 := Nat.eq_of_mul_eq_mul_left (by positivity) hEq
    ext <;> omega
  have hg_nn : ∀ x : ℝ, 0 ≤ gLog x := fun x =>
    Real.log_nonneg (by linarith [Real.exp_pos (-x), Real.exp_pos (-2 * x)])
  have h1 : (∑ a ∈ AN, gLog ((a : ℝ) * t)) ≤
      ∑ p ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        gLog (((4 ^ p * (2 * j + 1) : ℕ) : ℝ) * t) := by
    calc ∑ a ∈ AN, gLog ((a : ℝ) * t)
        ≤ ∑ a ∈ P.image toA, gLog ((a : ℝ) * t) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg_nn _)
      _ = ∑ pj ∈ P, gLog ((toA pj : ℝ) * t) := Finset.sum_image hinj
      _ = _ := Finset.sum_product ..
  have hinner : ∀ p : ℕ,
      (∑ j ∈ Finset.range (N + 1), gLog (((4 ^ p * (2 * j + 1) : ℕ) : ℝ) * t)) ≤
        Real.pi ^ 2 / (18 * (4 : ℝ) ^ p * t) := by
    intro p
    set h := (4 : ℝ) ^ p * t
    have hh : 0 < h := by positivity
    have hstep : ∀ j : ℕ,
        2 * h * gLog (((2 * j + 1 : ℕ) : ℝ) * h) ≤
          ∫ x in ((2 * j : ℝ) * h)..((2 * (j + 1) : ℝ) * h), gLog x := by
      intro j
      set c := ((2 * j + 1 : ℕ) : ℝ) * h
      have hconst : 2 * h * gLog c = ∫ _δ in (0 : ℝ)..h, 2 * gLog c := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      rw [hconst]
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh.le
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (((gLog_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) 0 h).add
         ((gLog_continuous.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) 0 h))
        (fun δ _ => two_mul_gLog_le c δ)
      rw [intervalIntegral.integral_add
            ((gLog_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) 0 h)
            ((gLog_continuous.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) 0 h)] at hmono
      dsimp only [Function.comp, Pi.sub_apply, Pi.add_apply, id_eq] at hmono
      rw [intervalIntegral.integral_comp_sub_left gLog c,
          intervalIntegral.integral_comp_add_left gLog c] at hmono
      have hc1 : c - h = (2 * (j : ℝ)) * h := by dsimp only [c]; push_cast; ring
      have hc2 : c - 0 = c := by ring
      have hc3 : c + 0 = c := by ring
      have hc4 : c + h = (2 * ((j + 1 : ℕ) : ℝ)) * h := by dsimp only [c]; push_cast; ring
      rw [hc1, hc2, hc3, hc4, intervalIntegral.integral_add_adjacent_intervals
            (gLog_continuous.intervalIntegrable _ _) (gLog_continuous.intervalIntegrable _ _)] at hmono
      simpa [Nat.cast_add, Nat.cast_one] using hmono
    have hsum_mid :
        2 * h * (∑ j ∈ Finset.range (N + 1), gLog (((2 * j + 1 : ℕ) : ℝ) * h)) ≤
          ∫ x in (0 : ℝ)..((2 * ((N + 1 : ℕ) : ℝ)) * h), gLog x := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range (N + 1), 2 * h * gLog (((2 * j + 1 : ℕ) : ℝ) * h)
          ≤ ∑ j ∈ Finset.range (N + 1), ∫ x in ((2 * (j : ℝ)) * h)..((2 * ((j + 1 : ℕ) : ℝ)) * h), gLog x :=
            Finset.sum_le_sum fun j _ => by simpa [Nat.cast_add, Nat.cast_one] using hstep j
        _ = ∫ x in ((2 * ((0 : ℕ) : ℝ)) * h)..((2 * ((N + 1 : ℕ) : ℝ)) * h), gLog x :=
            intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (2 * (k : ℝ)) * h)
              (fun k _ => gLog_continuous.intervalIntegrable _ _)
        _ = ∫ x in (0 : ℝ)..((2 * ((N + 1 : ℕ) : ℝ)) * h), gLog x := by simp
    have hint := integral_gLog_le_pi_sq_div_nine (by positivity : (0 : ℝ) ≤ (2 * ((N + 1 : ℕ) : ℝ)) * h)
    have hrew : ∀ j : ℕ, (((4 ^ p * (2 * j + 1) : ℕ) : ℝ) * t) = ((2 * j + 1 : ℕ) : ℝ) * h := by
      intro j; push_cast [h]; ring
    simp_rw [hrew]
    rw [le_div_iff₀ (by positivity)]
    have : 18 * (4 : ℝ) ^ p * t = 9 * (2 * h) := by dsimp only [h]; ring
    rw [this]
    linarith
  have houter : (∑ p ∈ Finset.range (N + 1), Real.pi ^ 2 / (18 * (4 : ℝ) ^ p * t)) ≤
      2 * Real.pi ^ 2 / (27 * t) := by
    have hrew : (∑ p ∈ Finset.range (N + 1), Real.pi ^ 2 / (18 * (4 : ℝ) ^ p * t)) =
        (Real.pi ^ 2 / (18 * t)) * ∑ p ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [one_div_pow]; field_simp
    rw [hrew, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 4 : ℝ) ^ (N + 1) := by positivity
    have hgeom : ((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
      have hid : ((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ (N + 1)) := by ring
      linarith
    have hfac : 0 ≤ Real.pi ^ 2 / (18 * t) := by positivity
    calc (Real.pi ^ 2 / (18 * t)) * (((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1))
        ≤ (Real.pi ^ 2 / (18 * t)) * (4 / 3) := mul_le_mul_of_nonneg_left hgeom hfac
      _ = 2 * Real.pi ^ 2 / (27 * t) := by ring
  exact le_trans h1 (le_trans (Finset.sum_le_sum fun p _ => hinner p) houter)

/-- Master upper bound on `#(G_le1 n)` for all `n ≥ 1` and `t > 0`. -/
theorem G_le1_upper_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (#(G_le1 n) : ℝ) ≤
      (Real.exp (2 * t) - 1) * (1 + 1 / (9 * t)) *
        Real.exp ((n : ℝ) * t + 2 * Real.pi ^ 2 / (27 * t)) := by
  have he2t_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hstep_M : ∀ M : ℕ,
      (#(G_le1 n) : ℝ) * (1 - Real.exp (-2 * (M : ℝ) * t)) ≤
        (Real.exp (2 * t) - 1) * (1 + 1 / (9 * t)) *
          Real.exp ((n : ℝ) * t + 2 * Real.pi ^ 2 / (27 * t)) := by
    intro M
    let N := n + 2 * M
    have hr_ineq : ∀ r ∈ Finset.Icc 1 M,
        (#(G_le1 n) : ℝ) * Real.exp (-((n + 2 * r : ℕ) : ℝ) * t) ≤
          (#(G_le1 (n + 2 * r - 1)) : ℝ) * Real.exp (-((n + 2 * r - 1 : ℕ) : ℝ) * t) +
          (#(G_le1 (n + 2 * r)) : ℝ) * Real.exp (-((n + 2 * r : ℕ) : ℝ) * t) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hsm : (#(G_le1 n) : ℝ) ≤ (#(G_le1 (n + 2 * r - 1)) : ℝ) + (#(G_le1 (n + 2 * r)) : ℝ) := by
        exact_mod_cast G_le1_shift_max hn hr1
      have hexp_le : Real.exp (-((n + 2 * r : ℕ) : ℝ) * t) ≤
          Real.exp (-((n + 2 * r - 1 : ℕ) : ℝ) * t) := by
        apply Real.exp_le_exp.mpr
        have hle : ((n + 2 * r - 1 : ℕ) : ℝ) ≤ ((n + 2 * r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + 2 * r - 1 ≤ n + 2 * r)
        nlinarith
      have h1 := mul_le_mul_of_nonneg_right hsm (Real.exp_pos (-((n + 2 * r : ℕ) : ℝ) * t)).le
      have h2 : (#(G_le1 (n + 2 * r - 1)) : ℝ) * Real.exp (-((n + 2 * r : ℕ) : ℝ) * t) ≤
          (#(G_le1 (n + 2 * r - 1)) : ℝ) * Real.exp (-((n + 2 * r - 1 : ℕ) : ℝ) * t) :=
        mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      linarith
    have hsum_r := Finset.sum_le_sum hr_ineq
    have hLHS : (∑ r ∈ Finset.Icc 1 M, (#(G_le1 n) : ℝ) * Real.exp (-((n + 2 * r : ℕ) : ℝ) * t)) =
        (#(G_le1 n) : ℝ) * Real.exp (-(n : ℝ) * t) * (1 - Real.exp (-2 * (M : ℝ) * t)) /
          (Real.exp (2 * t) - 1) := by
      have hrew : (∑ r ∈ Finset.Icc 1 M, (#(G_le1 n) : ℝ) * Real.exp (-((n + 2 * r : ℕ) : ℝ) * t)) =
          (#(G_le1 n) : ℝ) * Real.exp (-(n : ℝ) * t) * Real.exp (-2 * t) *
            ∑ j ∈ Finset.range M, (Real.exp (-2 * t)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun r => r - 1)
          (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ h => by
            dsimp only at h
            have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by simp⟩)
          (fun r hr => by
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            rw [mul_assoc, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
            rw [hr_cast]; congr 2; push_cast; ring)
      rw [hrew, geom_sum_eq (Real.exp_lt_one_iff.mpr (by linarith) |>.ne)]
      have hpow : (Real.exp (-2 * t)) ^ M = Real.exp (-2 * (M : ℝ) * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      have hden_ne : Real.exp (2 * t) - 1 ≠ 0 := by linarith
      have hden2_ne : Real.exp (-2 * t) - 1 ≠ 0 := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
      have hinv : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
      have hfrac : Real.exp (-2 * t) * ((Real.exp (-2 * (M : ℝ) * t) - 1) / (Real.exp (-2 * t) - 1)) =
          (1 - Real.exp (-2 * (M : ℝ) * t)) / (Real.exp (2 * t) - 1) := by
        rw [mul_div_assoc', div_eq_div_iff hden2_ne hden_ne]
        have heq : Real.exp (-2 * t) * (Real.exp (2 * t) - 1) = -(Real.exp (-2 * t) - 1) := by linarith [hinv]
        calc Real.exp (-2 * t) * (Real.exp (-2 * (M : ℝ) * t) - 1) * (Real.exp (2 * t) - 1)
            = (Real.exp (-2 * t) * (Real.exp (2 * t) - 1)) * (Real.exp (-2 * (M : ℝ) * t) - 1) := by ring
          _ = (-(Real.exp (-2 * t) - 1)) * (Real.exp (-2 * (M : ℝ) * t) - 1) := by rw [heq]
          _ = (1 - Real.exp (-2 * (M : ℝ) * t)) * (Real.exp (-2 * t) - 1) := by ring
      calc (#(G_le1 n) : ℝ) * Real.exp (-(n : ℝ) * t) * Real.exp (-2 * t) *
            ((Real.exp (-2 * (M : ℝ) * t) - 1) / (Real.exp (-2 * t) - 1))
          = (#(G_le1 n) : ℝ) * Real.exp (-(n : ℝ) * t) *
            (Real.exp (-2 * t) * ((Real.exp (-2 * (M : ℝ) * t) - 1) / (Real.exp (-2 * t) - 1))) := by ring
        _ = (#(G_le1 n) : ℝ) * Real.exp (-(n : ℝ) * t) *
            ((1 - Real.exp (-2 * (M : ℝ) * t)) / (Real.exp (2 * t) - 1)) := by rw [hfrac]
        _ = _ := by ring
    have hRHS : (∑ r ∈ Finset.Icc 1 M,
        ((#(G_le1 (n + 2 * r - 1)) : ℝ) * Real.exp (-((n + 2 * r - 1 : ℕ) : ℝ) * t) +
         (#(G_le1 (n + 2 * r)) : ℝ) * Real.exp (-((n + 2 * r : ℕ) : ℝ) * t))) ≤
        ∑ k ∈ Finset.range (N + 1), (#(G_le1 k) : ℝ) * Real.exp (-(k : ℝ) * t) := by
      rw [Finset.sum_add_distrib]
      let f : ℕ → ℝ := fun k => (#(G_le1 k) : ℝ) * Real.exp (-(k : ℝ) * t)
      let I1 := (Finset.Icc 1 M).image (fun r => n + 2 * r - 1)
      let I2 := (Finset.Icc 1 M).image (fun r => n + 2 * r)
      have h1 : (∑ r ∈ Finset.Icc 1 M, f (n + 2 * r - 1)) = ∑ k ∈ I1, f k :=
        (Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h => by
          have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)).symm
      have h2 : (∑ r ∈ Finset.Icc 1 M, f (n + 2 * r)) = ∑ k ∈ I2, f k :=
        (Finset.sum_image (fun r₁ _ r₂ _ h => by omega)).symm
      have hdisj : Disjoint I1 I2 := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨r₂, hr₂, hEq⟩
        have := Finset.mem_Icc.mp hr₁; omega
      have hsub : I1 ∪ I2 ⊆ Finset.range (N + 1) := by
        intro k hk
        rcases Finset.mem_union.mp hk with hk1 | hk2
        · rcases Finset.mem_image.mp hk1 with ⟨r, hr, rfl⟩
          have := Finset.mem_Icc.mp hr; exact Finset.mem_range.mpr (by dsimp only [N]; omega)
        · rcases Finset.mem_image.mp hk2 with ⟨r, hr, rfl⟩
          have := Finset.mem_Icc.mp hr; exact Finset.mem_range.mpr (by dsimp only [N]; omega)
      change (∑ r ∈ Finset.Icc 1 M, f (n + 2 * r - 1)) + (∑ r ∈ Finset.Icc 1 M, f (n + 2 * r)) ≤ _
      rw [h1, h2, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by dsimp only [f]; positivity)
    have hgf := G_le1_gf_upper N ht
    have hbp := sum_badpair_factor_le N ht
    have hprod_le : (∏ a ∈ (Finset.Icc 1 N).filter inA,
        (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t))) ≤
        Real.exp (2 * Real.pi ^ 2 / (27 * t)) := by
      have hlog : (∏ a ∈ (Finset.Icc 1 N).filter inA,
          (1 + Real.exp (-(a : ℝ) * t) + Real.exp (-2 * (a : ℝ) * t))) =
          Real.exp (∑ a ∈ (Finset.Icc 1 N).filter inA, gLog ((a : ℝ) * t)) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun a _ => ?_
        unfold gLog
        rw [Real.exp_log (by positivity)]
        have h1 : -((a : ℝ) * t) = -(a : ℝ) * t := by ring
        have h2 : -2 * ((a : ℝ) * t) = -2 * (a : ℝ) * t := by ring
        rw [h1, h2]
      rw [hlog]
      exact Real.exp_le_exp.mpr (sum_gLog_inA_le N ht)
    have hchain : (∑ k ∈ Finset.range (N + 1), (#(G_le1 k) : ℝ) * Real.exp (-(k : ℝ) * t)) ≤
        (1 + 1 / (9 * t)) * Real.exp (2 * Real.pi ^ 2 / (27 * t)) := by
      refine le_trans hgf ?_
      exact mul_le_mul (by linarith) hprod_le
        (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    have hcomb : (#(G_le1 n) : ℝ) * Real.exp (-(n : ℝ) * t) * (1 - Real.exp (-2 * (M : ℝ) * t)) /
        (Real.exp (2 * t) - 1) ≤ (1 + 1 / (9 * t)) * Real.exp (2 * Real.pi ^ 2 / (27 * t)) := by
      linarith
    rw [div_le_iff₀ (by linarith)] at hcomb
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos ((n : ℝ) * t)).le
    have hcancel : Real.exp (-(n : ℝ) * t) * Real.exp ((n : ℝ) * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hcombine : Real.exp (2 * Real.pi ^ 2 / (27 * t)) * Real.exp ((n : ℝ) * t) =
        Real.exp ((n : ℝ) * t + 2 * Real.pi ^ 2 / (27 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hL' : (#(G_le1 n) : ℝ) * Real.exp (-(n : ℝ) * t) * (1 - Real.exp (-2 * (M : ℝ) * t)) *
        Real.exp ((n : ℝ) * t) = (#(G_le1 n) : ℝ) * (1 - Real.exp (-2 * (M : ℝ) * t)) := by
      calc _ = (#(G_le1 n) : ℝ) * (Real.exp (-(n : ℝ) * t) * Real.exp ((n : ℝ) * t)) *
                (1 - Real.exp (-2 * (M : ℝ) * t)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    have hR' : (1 + 1 / (9 * t)) * Real.exp (2 * Real.pi ^ 2 / (27 * t)) *
        (Real.exp (2 * t) - 1) * Real.exp ((n : ℝ) * t) =
        (Real.exp (2 * t) - 1) * (1 + 1 / (9 * t)) *
        Real.exp ((n : ℝ) * t + 2 * Real.pi ^ 2 / (27 * t)) := by
      calc _ = (Real.exp (2 * t) - 1) * (1 + 1 / (9 * t)) *
                (Real.exp (2 * Real.pi ^ 2 / (27 * t)) * Real.exp ((n : ℝ) * t)) := by ring
        _ = _ := by rw [hcombine]
    linarith
  have hlim_exp : Filter.Tendsto (fun M : ℕ => Real.exp (-2 * (M : ℝ) * t)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M : ℕ => -(2 * t * (M : ℝ))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : (0 : ℝ) < 2 * t))
    have h2 := Real.tendsto_exp_atBot.comp h1
    convert h2 using 1; ext M; congr 1; ring
  have hlim_lhs : Filter.Tendsto (fun M : ℕ => (#(G_le1 n) : ℝ) * (1 - Real.exp (-2 * (M : ℝ) * t)))
      Filter.atTop (nhds (#(G_le1 n) : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_exp).const_mul (#(G_le1 n) : ℝ)
  exact le_of_tendsto hlim_lhs (Filter.Eventually.of_forall hstep_M)

/-! ### Part F: Final asymptotic separation for ALL `n ≥ 5200` -/

theorem asymptotic_ge_5200
    (hbase : ∀ m : ℕ, m < 5200 → (1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt (m : ℝ)) ≤ (q m : ℝ))
    {n : ℕ} (hn : 5200 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have hq_all := q_exp_lower_bound hbase
  have hdist_nat := distinctCount_le_G_le1 (by omega : 3 ≤ n)
  have hodd_nat := q_sub_two_le_oddCount (by omega : 3 ≤ n)
  suffices hreal : ((#(G_le1 n) : ℝ) + (n : ℝ) / 6) ≤ (q (n - 2) : ℝ) by
    have h1 : (distinctCount 3 n : ℝ) ≤ (#(G_le1 n) : ℝ) + (n : ℝ) / 6 := by
      have hcast : (distinctCount 3 n : ℝ) ≤ (#(G_le1 n) : ℝ) + ((if 3 ∣ n then n / 6 else 0 : ℕ) : ℝ) := by
        exact_mod_cast hdist_nat
      have hite : ((if 3 ∣ n then n / 6 else 0 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        split_ifs
        · have hdiv : ((n / 6 : ℕ) : ℝ) * 6 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 6
          linarith
        · simp only [Nat.cast_zero]; positivity
      linarith
    have h2 : (q (n - 2) : ℝ) ≤ (oddCount 3 n : ℝ) := by exact_mod_cast hodd_nat
    exact_mod_cast le_trans (le_trans h1 hreal) h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_ge : (72 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 72)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 72 ^ 2 ≤ n))
  have hsn_ge_exact : (7211 / 100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7211 / 100)]
    exact Real.sqrt_le_sqrt (by
      have h1 : (7211 / 100 : ℝ) ^ 2 ≤ (5200 : ℝ) := by norm_num
      have h2 : (5200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  set t : ℝ := (855 / 1000 : ℝ) / Real.sqrt (n : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 12 / 1000 := by
    dsimp only [t]
    rw [div_le_iff₀ hsn_pos]
    linarith
  have he2t_le : Real.exp (2 * t) - 1 ≤ (2026 / 1000 : ℝ) * t := by
    have h := Real.exp_bound (x := 2 * t) (by rw [abs_of_pos (by linarith)]; linarith) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * t)] at h
    rw [abs_le] at h
    norm_num at h
    have hsq : t ^ 2 ≤ (12 / 1000 : ℝ) * t := by nlinarith
    have hcb : t ^ 3 ≤ (12 / 1000 : ℝ) ^ 2 * t := by nlinarith
    linarith
  have hpref : (Real.exp (2 * t) - 1) * (1 + 1 / (9 * t)) ≤ 2495 / 10000 := by
    have h1 : (Real.exp (2 * t) - 1) * (1 + 1 / (9 * t)) ≤ (2026 / 1000 : ℝ) * t * (1 + 1 / (9 * t)) :=
      mul_le_mul_of_nonneg_right he2t_le (by positivity)
    have h2 : (2026 / 1000 : ℝ) * t * (1 + 1 / (9 * t)) = (2026 / 1000 : ℝ) * t + 2026 / 9000 := by
      field_simp; ring
    linarith
  have hexp_ub : (n : ℝ) * t + 2 * Real.pi ^ 2 / (27 * t) ≤ (17102 / 10000 : ℝ) * Real.sqrt (n : ℝ) := by
    have hnt : (n : ℝ) * t = (855 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by
      dsimp only [t]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
      calc (n : ℝ) * ((855 / 1000 : ℝ) / Real.sqrt (n : ℝ))
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ((855 / 1000 : ℝ) / Real.sqrt (n : ℝ)) := by rw [hsq]
        _ = (855 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by field_simp
    have hpi2 : Real.pi ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d4]) 2
    have h2t : 2 * Real.pi ^ 2 / (27 * t) = (2 * Real.pi ^ 2 / (27 * (855 / 1000 : ℝ))) * Real.sqrt (n : ℝ) := by
      dsimp only [t]; field_simp
    rw [hnt, h2t]
    have hc : 2 * Real.pi ^ 2 / (27 * (855 / 1000 : ℝ)) ≤ 8552 / 10000 := by
      rw [div_le_iff₀ (by norm_num)]; linarith [hpi2]
    have hm := mul_le_mul_of_nonneg_right hc hsn_pos.le
    linarith
  have hdiv6 : (n : ℝ) / 6 ≤ (1 / 360 : ℝ) * Real.exp ((17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) := by
    have hexp3 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp3
    norm_num at hexp3
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hcb : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [pow_succ, hsq]
    have h1 : (n : ℝ) * 60 ≤ ((17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) ^ 3 / 6 := by
      have : ((17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) ^ 3 / 6 =
          (17102 / 10000 : ℝ) ^ 3 / 6 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by rw [mul_pow, hcb]; ring
      rw [this]
      have h72 : (n : ℝ) * 72 ≤ (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hsn_ge hn_pos.le
      have hcoef : (60 : ℝ) ≤ (17102 / 10000 : ℝ) ^ 3 / 6 * 72 := by norm_num
      calc (n : ℝ) * 60 ≤ (n : ℝ) * ((17102 / 10000 : ℝ) ^ 3 / 6 * 72) := mul_le_mul_of_nonneg_left hcoef hn_pos.le
        _ = (17102 / 10000 : ℝ) ^ 3 / 6 * ((n : ℝ) * 72) := by ring
        _ ≤ (17102 / 10000 : ℝ) ^ 3 / 6 * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h72 (by norm_num)
    have hnn1 : 0 ≤ (17102 / 10000 : ℝ) * Real.sqrt (n : ℝ) := by positivity
    have hnn2 : 0 ≤ ((17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 / 2 := by positivity
    linarith
  have hG_ub := G_le1_upper_bound (by omega : 1 ≤ n) ht_pos
  have hRHS_ub : (#(G_le1 n) : ℝ) + (n : ℝ) / 6 ≤
      (2525 / 10000 : ℝ) * Real.exp ((17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) := by
    have hG2 : (#(G_le1 n) : ℝ) ≤ (2495 / 10000 : ℝ) * Real.exp ((17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) :=
      le_trans hG_ub (mul_le_mul hpref (Real.exp_le_exp.mpr hexp_ub) (Real.exp_pos _).le (by norm_num))
    linarith [hdiv6]
  have hq_lb := hq_all (n - 2)
  have hsqrt_gap : Real.sqrt (n : ℝ) - Real.sqrt ((n - 2 : ℕ) : ℝ) ≤ 1 / 70 := by
    have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hsub]
    have hn5200 : (5200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsn2_ge : (70 : ℝ) ≤ Real.sqrt ((n : ℝ) - 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 70)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiff_mul : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 2)) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 2)) = 2 := by
      have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have h2 : Real.sqrt ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 2) = (n : ℝ) - 2 :=
        Real.mul_self_sqrt (by linarith)
      have hring : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 2)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 2)) =
          Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) -
          Real.sqrt ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 2) := by ring
      linarith
    have hsum_ge : (140 : ℝ) ≤ Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 2) := by linarith
    have hdiff_nn : 0 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 2) := by
      have := Real.sqrt_le_sqrt (by linarith : (n : ℝ) - 2 ≤ (n : ℝ))
      linarith
    have hle1 : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 2)) * 140 ≤ 2 := by
      calc (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 2)) * 140
          ≤ (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 2)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 2)) :=
            mul_le_mul_of_nonneg_left hsum_ge hdiff_nn
        _ = 2 := hdiff_mul
    linarith
  have hexp_gap : (428 / 100 : ℝ) ≤
      (177 / 100 : ℝ) * Real.sqrt ((n - 2 : ℕ) : ℝ) - (17102 / 10000 : ℝ) * Real.sqrt (n : ℝ) := by
    linarith [hsn_ge_exact, hsqrt_gap]
  have hexp_428 : (72 : ℝ) ≤ Real.exp (428 / 100) := by
    have hsplit : Real.exp (428 / 100) = (Real.exp (1 / 2)) ^ 8 * Real.exp (28 / 100) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have h1 : ((211 / 128 : ℝ) ^ 8) ≤ (Real.exp (1 / 2)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) exp_half_ge 8
    have h2 : (1 + 28 / 100 + (28 / 100) ^ 2 / 2 + (28 / 100) ^ 3 / 6 : ℝ) ≤ Real.exp (28 / 100) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 28 / 100) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h ⊢
      exact h
    have hmul := mul_le_mul h1 h2 (by norm_num) (by positivity)
    have hnum : (72 : ℝ) ≤ (211 / 128 : ℝ) ^ 8 * (1 + 28 / 100 + (28 / 100) ^ 2 / 2 + (28 / 100) ^ 3 / 6) := by
      norm_num
    linarith
  have hfinal_mul : (2525 / 10000 : ℝ) * Real.exp ((17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) ≤
      (1 / 280 : ℝ) * Real.exp ((177 / 100 : ℝ) * Real.sqrt ((n - 2 : ℕ) : ℝ)) := by
    have h1 : (280 : ℝ) * (2525 / 10000 : ℝ) ≤ Real.exp ((177 / 100 : ℝ) * Real.sqrt ((n - 2 : ℕ) : ℝ) -
        (17102 / 10000 : ℝ) * Real.sqrt (n : ℝ)) :=
      le_trans (by norm_num) (le_trans hexp_428 (Real.exp_le_exp.mpr hexp_gap))
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h1
    linarith
  linarith

end Arxiv240813346
