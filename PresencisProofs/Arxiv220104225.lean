module

public import Mathlib

@[expose] public section

/-!
# Complete Proof of Barrett–Evans–Hall–Kempton (arXiv:2201.04225), Conjecture 1

Proves `Arxiv220104225.algebraic_connectivity_lower_bound`: for every finite simple graph `G`
on `n ≥ 2` vertices with `D = {v | 3 ≤ G.eccent v}` and `k = |D| / 2`,
  `lowerBound n k ≤ algebraicConnectivity G`.

Zero `sorry`, zero `native_decide`, standard Lean 4 axioms only.
-/

namespace Arxiv220104225

open SimpleGraph Finset

variable {V : Type*} [Fintype V]

open scoped Classical in
/--
The algebraic connectivity $\lambda_2(G)$ of a graph: the second smallest Laplacian eigenvalue,
written as the smallest Rayleigh quotient $x^T L x / x^T x$ of the Laplacian $L$ over nonzero
vectors $x$ orthogonal to the all-ones vector (which lies in the kernel of the Laplacian).
Here $x^T L x = \sum_{uv \in E} (x_u - x_v)^2$ is the sum over unordered edges, so the double sum
over ordered adjacent pairs is halved.
-/
noncomputable def algebraicConnectivity (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
    r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / ∑ v, (x v) ^ 2}

/--
The vertices of eccentricity at least $3$.
-/
def farVertices (G : SimpleGraph V) : Set V :=
  {v | 3 ≤ G.eccent v}

/--
The lower bound $f_n(x) = \frac{n - x + 1 - \sqrt{(n - x + 1)^2 - 4(n - 2x)}}{2}$.
-/
noncomputable def lowerBound (n : ℕ) (x : ℝ) : ℝ :=
  ((n - x + 1) - Real.sqrt ((n - x + 1) ^ 2 - 4 * (n - 2 * x))) / 2

section Proof

open scoped Classical

set_option maxHeartbeats 800000

private noncomputable def quadForm {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u - x v) ^ 2 else 0

private noncomputable def lapApply {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (u : Fin n) : ℝ :=
  ∑ v : Fin n, if G.Adj u v then x u - x v else 0

private lemma quadForm_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    0 ≤ quadForm G x := by
  unfold quadForm
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma quadForm_smul {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) (x : Fin n → ℝ) :
    quadForm G (c • x) = c ^ 2 * quadForm G x := by
  unfold quadForm
  have hterm : ∀ u v : Fin n,
      (if G.Adj u v then (c * x u - c * x v) ^ 2 else (0 : ℝ)) =
      c ^ 2 * (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
    intro u v
    split_ifs <;> ring
  simp only [Pi.smul_apply, smul_eq_mul, hterm, ← Finset.mul_sum]
  ring

private lemma lapApply_smul {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) (x : Fin n → ℝ) (u : Fin n) :
    lapApply G (c • x) u = c * lapApply G x u := by
  unfold lapApply
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma sum_sq_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ v : Fin n, (x v) ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun v _ => sq_nonneg (x v)) ⟨v₀, Finset.mem_univ _, sq_pos_of_ne_zero hv₀⟩

private lemma quadForm_add {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    quadForm G (fun u => x u + y u) =
      quadForm G x + quadForm G y + 2 * ∑ u : Fin n, y u * lapApply G x u := by
  unfold quadForm lapApply
  have h1 : ∑ u : Fin n, ∑ v : Fin n,
      (if G.Adj u v then (x u + y u - (x v + y v)) ^ 2 else (0 : ℝ)) =
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u - x v) ^ 2 else 0) +
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (y u - y v) ^ 2 else 0) +
    2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (y u - y v) * (x u - x v) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hcross : ∑ u : Fin n, ∑ v : Fin n,
      (if G.Adj u v then (y u - y v) * (x u - x v) else (0 : ℝ)) =
    2 * ∑ u : Fin n, y u * ∑ v : Fin n, (if G.Adj u v then x u - x v else 0) := by
    have hsplit : ∑ u : Fin n, ∑ v : Fin n,
        (if G.Adj u v then (y u - y v) * (x u - x v) else (0 : ℝ)) =
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then y u * (x u - x v) else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (-y v) * (x u - x v) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hswap : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (-y v) * (x u - x v) else (0 : ℝ)) =
      ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then y u * (x u - x v) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases hadj : G.Adj u v
      · have hsym : G.Adj v u := hadj.symm
        simp only [hadj, hsym, ite_true]; ring
      · have hnsym : ¬ G.Adj v u := fun h => hadj h.symm
        simp only [hadj, hnsym, ite_false]
    have hmul : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then y u * (x u - x v) else (0 : ℝ)) =
      ∑ u : Fin n, y u * ∑ v : Fin n, (if G.Adj u v then x u - x v else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [hsplit, hswap, hmul]; ring
  rw [h1, hcross]
  ring

private lemma sum_adj_antisymm {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then x u - x v else (0 : ℝ)) = 0 := by
  have h1 : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then x u - x v else (0 : ℝ)) =
      ∑ v ∈ S, ∑ u ∈ S, if G.Adj u v then x u - x v else 0 := Finset.sum_comm
  have h2 : (∑ v ∈ S, ∑ u ∈ S, if G.Adj u v then x u - x v else (0 : ℝ)) =
      -(∑ v ∈ S, ∑ u ∈ S, if G.Adj v u then x v - x u else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, hadj.symm, ite_true]; ring
    · have hnsym : ¬ G.Adj v u := fun h => hadj h.symm
      simp only [hadj, hnsym, ite_false, neg_zero]
  linarith

private lemma sum_lapApply {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    ∑ u : Fin n, lapApply G x u = 0 := by
  unfold lapApply
  exact sum_adj_antisymm G x Finset.univ

private lemma exists_fiedler_vec {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
      quadForm G x = algebraicConnectivity G * ∑ v, (x v) ^ 2 ∧
      ∀ u, lapApply G x u = algebraicConnectivity G * x u := by
  let S : Set (Fin n → ℝ) := {x | ∑ v, x v = 0 ∧ ∑ v, (x v) ^ 2 = 1}
  have hS_ne : S.Nonempty := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let x0 : Fin n → ℝ := fun v =>
      if v = i0 then 1 / Real.sqrt 2 else if v = i1 then -(1 / Real.sqrt 2) else 0
    refine ⟨x0, ?_, ?_⟩
    · have hsum : ∑ v : Fin n, x0 v = x0 i0 + x0 i1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hi1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi1]
        have hrest : ∑ v ∈ (Finset.univ.erase i0).erase i1, x0 v = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hv1 : v ≠ i1 := (Finset.mem_erase.mp hv).1
          have hv0 : v ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [x0, hv0, hv1]
        rw [hrest, add_zero]
      rw [hsum]
      simp [x0, h01.symm]
    · have hsum2 : ∑ v : Fin n, (x0 v) ^ 2 = (x0 i0) ^ 2 + (x0 i1) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hi1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi1]
        have hrest : ∑ v ∈ (Finset.univ.erase i0).erase i1, (x0 v) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hv1 : v ≠ i1 := (Finset.mem_erase.mp hv).1
          have hv0 : v ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [x0, hv0, hv1]
        rw [hrest, add_zero]
      rw [hsum2]
      simp only [x0, ite_true, h01.symm, ite_false]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      linarith [hsq]
  have hS_closed : IsClosed S := by
    have hc1 : Continuous (fun x : Fin n → ℝ => ∑ v : Fin n, x v) := by fun_prop
    have hc2 : Continuous (fun x : Fin n → ℝ => ∑ v : Fin n, (x v) ^ 2) := by fun_prop
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    have hv_le : (x v) ^ 2 ≤ 1 := by
      have hle : (x v) ^ 2 ≤ ∑ w : Fin n, (x w) ^ 2 :=
        Finset.single_le_sum (fun w _ => sq_nonneg (x w)) (Finset.mem_univ v)
      linarith [hx.2]
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x v), sq_abs (x v)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hQ_cont : Continuous (quadForm G) := by
    unfold quadForm
    have hterm : ∀ u v : Fin n, Continuous (fun x : Fin n → ℝ => if G.Adj u v then (x u - x v) ^ 2 else 0) := by
      intro u v
      by_cases h : G.Adj u v <;> simp only [h, ite_true, ite_false] <;> fun_prop
    fun_prop
  obtain ⟨x, hxS, hxMin⟩ := hS_compact.exists_isMinOn hS_ne hQ_cont.continuousOn
  have hx_ne : x ≠ 0 := by
    intro h0
    have : ∑ v : Fin n, (x v) ^ 2 = 0 := by simp [h0]
    linarith [hxS.2]
  have hlam_eq : algebraicConnectivity G = quadForm G x := by
    unfold algebraicConnectivity
    have hmem : quadForm G x ∈ {r : ℝ | ∃ y : Fin n → ℝ, y ≠ 0 ∧ ∑ v, y v = 0 ∧
        r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (y u - y v) ^ 2 else 0) / ∑ v, (y v) ^ 2} :=
      ⟨x, hx_ne, hxS.1, by simp [quadForm, hxS.2]⟩
    have hbdd : BddBelow {r : ℝ | ∃ y : Fin n → ℝ, y ≠ 0 ∧ ∑ v, y v = 0 ∧
        r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (y u - y v) ^ 2 else 0) / ∑ v, (y v) ^ 2} := by
      refine ⟨0, ?_⟩
      rintro r ⟨y, hy, _, rfl⟩
      exact div_nonneg (quadForm_nonneg G y) (le_of_lt (sum_sq_pos_of_ne_zero hy))
    apply le_antisymm
    · exact csInf_le hbdd hmem
    · apply le_csInf ⟨_, hmem⟩
      rintro r ⟨y, hy, hysum, rfl⟩
      have hpos : 0 < ∑ v : Fin n, (y v) ^ 2 := sum_sq_pos_of_ne_zero hy
      let c : ℝ := 1 / Real.sqrt (∑ v : Fin n, (y v) ^ 2)
      have hcy_S : (c • y) ∈ S := by
        refine ⟨?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hysum, mul_zero]
        · have hsq : (Real.sqrt (∑ v : Fin n, (y v) ^ 2)) ^ 2 = ∑ v : Fin n, (y v) ^ 2 :=
            Real.sq_sqrt (le_of_lt hpos)
          have hmul : ∑ v : Fin n, (c * y v) ^ 2 = c ^ 2 * ∑ v : Fin n, (y v) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          simp only [Pi.smul_apply, smul_eq_mul, hmul, c]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
          exact hsq.symm
      have hmin : quadForm G x ≤ quadForm G (c • y) := hxMin hcy_S
      rw [quadForm_smul] at hmin
      have hsq : c ^ 2 = 1 / ∑ v : Fin n, (y v) ^ 2 := by
        simp only [c, one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
      rw [hsq, one_div_mul_eq_div] at hmin
      exact hmin
  have hvar : ∀ z : Fin n → ℝ, ∑ v, z v = 0 →
      algebraicConnectivity G * ∑ v, (z v) ^ 2 ≤ quadForm G z := by
    intro z hzsum
    by_cases hz : z = 0
    · simp [hz, quadForm]
    · have hpos : 0 < ∑ v : Fin n, (z v) ^ 2 := sum_sq_pos_of_ne_zero hz
      have hbdd : BddBelow {r : ℝ | ∃ y : Fin n → ℝ, y ≠ 0 ∧ ∑ v, y v = 0 ∧
          r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (y u - y v) ^ 2 else 0) / ∑ v, (y v) ^ 2} := by
        refine ⟨0, ?_⟩
        rintro r ⟨y, hy, _, rfl⟩
        exact div_nonneg (quadForm_nonneg G y) (le_of_lt (sum_sq_pos_of_ne_zero hy))
      have hle : algebraicConnectivity G ≤ quadForm G z / ∑ v, (z v) ^ 2 :=
        csInf_le hbdd ⟨z, hz, hzsum, rfl⟩
      exact (le_div_iff₀ hpos).mp hle
  let lam := algebraicConnectivity G
  let r : Fin n → ℝ := fun u => lapApply G x u - lam * x u
  have hr_sum : ∑ u : Fin n, r u = 0 := by
    simp only [r, Finset.sum_sub_distrib, sum_lapApply, ← Finset.mul_sum, hxS.1, mul_zero, sub_zero]
  have hr_sq_zero : ∑ u : Fin n, (r u) ^ 2 = 0 := by
    by_contra hne
    have hSr_pos : 0 < ∑ u : Fin n, (r u) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun u _ => sq_nonneg _) (Ne.symm hne)
    set Sr : ℝ := ∑ u : Fin n, (r u) ^ 2
    set A : ℝ := quadForm G r - lam * Sr
    set t : ℝ := -Sr / (|A| + 1)
    have hden_pos : 0 < |A| + 1 := by linarith [abs_nonneg A]
    have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) hden_pos
    have hsum_xt : ∑ v : Fin n, (x v + t * r v) = 0 := by
      rw [Finset.sum_add_distrib, hxS.1, zero_add, ← Finset.mul_sum, hr_sum, mul_zero]
    have hge : lam * ∑ v : Fin n, (x v + t * r v) ^ 2 ≤ quadForm G (fun v => x v + t * r v) :=
      hvar (fun v => x v + t * r v) hsum_xt
    have hQ_exp : quadForm G (fun v => x v + t * r v) =
        quadForm G x + t ^ 2 * quadForm G r + 2 * t * ∑ u : Fin n, r u * lapApply G x u := by
      have htr : quadForm G (fun v => x v + (t • r) v) =
          quadForm G x + quadForm G (t • r) + 2 * ∑ u : Fin n, (t • r) u * lapApply G x u :=
        quadForm_add G x (t • r)
      simp only [Pi.smul_apply, smul_eq_mul, quadForm_smul] at htr
      have hmul : ∑ u : Fin n, t * r u * lapApply G x u =
          t * ∑ u : Fin n, r u * lapApply G x u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      linarith
    have hN_exp : ∑ v : Fin n, (x v + t * r v) ^ 2 =
        1 + 2 * t * ∑ u : Fin n, r u * x u + t ^ 2 * Sr := by
      have hexp : ∑ v : Fin n, (x v + t * r v) ^ 2 =
          (∑ v : Fin n, (x v) ^ 2) + 2 * t * (∑ v : Fin n, r v * x v) +
          t ^ 2 * (∑ v : Fin n, (r v) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hexp, hxS.2]
    have hSr_eq : ∑ u : Fin n, r u * lapApply G x u - lam * ∑ u : Fin n, r u * x u = Sr := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by simp only [r]; ring
    have hdiff_nonneg : 0 ≤ t * (A * t + 2 * Sr) := by
      have hQx : quadForm G x = lam := hlam_eq.symm
      have hA_eq : A = quadForm G r - lam * Sr := rfl
      rw [hQ_exp, hN_exp, hQx] at hge
      have hdiff_eq : t * (A * t + 2 * Sr) =
          (lam + t ^ 2 * quadForm G r + 2 * t * ∑ u : Fin n, r u * lapApply G x u) -
          lam * (1 + 2 * t * ∑ u : Fin n, r u * x u + t ^ 2 * Sr) := by
        rw [hA_eq, ← hSr_eq]; ring
      linarith
    have hAt : -Sr ≤ A * t := by
      have h2 : |A * t| = |A| * (Sr / (|A| + 1)) := by
        rw [abs_mul, show |t| = Sr / (|A| + 1) by
          rw [show t = -(Sr / (|A| + 1)) by simp only [t]; ring, abs_neg, abs_of_pos (div_pos hSr_pos hden_pos)]]
      have h3 : |A| * (Sr / (|A| + 1)) ≤ Sr := by
        rw [mul_div_assoc', div_le_iff₀ hden_pos]
        nlinarith [abs_nonneg A]
      linarith [neg_abs_le (A * t)]
    have hpos_fac : 0 < A * t + 2 * Sr := by linarith
    have hneg_prod : t * (A * t + 2 * Sr) < 0 := mul_neg_of_neg_of_pos ht_neg hpos_fac
    linarith
  refine ⟨x, hx_ne, hxS.1, by rw [hxS.2, mul_one, hlam_eq], ?_⟩
  intro u
  have h0 : (r u) ^ 2 = 0 := by
    have hle : (r u) ^ 2 ≤ ∑ v : Fin n, (r v) ^ 2 :=
      Finset.single_le_sum (fun v _ => sq_nonneg _) (Finset.mem_univ u)
    linarith [sq_nonneg (r u)]
  have hr0 : r u = 0 := sq_eq_zero_iff.mp h0
  linarith [show lapApply G x u - lam * x u = 0 from hr0]

private lemma algebraicConnectivity_nonneg {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    0 ≤ algebraicConnectivity G := by
  obtain ⟨x, hx_ne, _, hq, _⟩ := exists_fiedler_vec hn G
  have hpos := sum_sq_pos_of_ne_zero hx_ne
  have hnn := quadForm_nonneg G x
  nlinarith

private lemma algebraicConnectivity_pos_of_connected {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    0 < algebraicConnectivity G := by
  have hnn := algebraicConnectivity_nonneg hn G
  by_contra hle
  have hzero : algebraicConnectivity G = 0 := le_antisymm (not_lt.mp hle) hnn
  obtain ⟨x, hx_ne, hxsum, hq, _⟩ := exists_fiedler_vec hn G
  rw [hzero, zero_mul] at hq
  have hadj_eq : ∀ u v : Fin n, G.Adj u v → x u = x v := by
    intro u v huv
    have hinner : (if G.Adj u v then (x u - x v) ^ 2 else (0 : ℝ)) ≤
        ∑ b : Fin n, if G.Adj u b then (x u - x b) ^ 2 else 0 :=
      Finset.single_le_sum (f := fun b => if G.Adj u b then (x u - x b) ^ 2 else (0 : ℝ))
        (fun b _ => by split_ifs <;> positivity) (Finset.mem_univ v)
    have houter : (∑ b : Fin n, if G.Adj u b then (x u - x b) ^ 2 else (0 : ℝ)) ≤
        ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then (x a - x b) ^ 2 else 0 :=
      Finset.single_le_sum (f := fun a => ∑ b : Fin n, if G.Adj a b then (x a - x b) ^ 2 else (0 : ℝ))
        (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> positivity) (Finset.mem_univ u)
    have hsum0 : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b then (x a - x b) ^ 2 else (0 : ℝ)) = 0 := by
      unfold quadForm at hq
      linarith
    have hsq0 : (x u - x v) ^ 2 = 0 := by
      simp only [huv, ite_true] at hinner
      linarith [sq_nonneg (x u - x v)]
    linarith [sq_eq_zero_iff.mp hsq0]
  have hwalk_eq : ∀ {u v : Fin n} (p : G.Walk u v), x u = x v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
  let i0 : Fin n := ⟨0, by omega⟩
  have hconst : ∀ v : Fin n, x v = x i0 := fun v =>
    (hwalk_eq (hconn i0 v).some).symm
  have hsum_const : ∑ v : Fin n, x v = (n : ℝ) * x i0 := by
    simp [hconst]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hxi0 : x i0 = 0 := by nlinarith
  apply hx_ne
  ext v
  simp [hconst v, hxi0]

private lemma lowerBound_le_of_poly_nonpos' {n : ℕ} {k lam : ℝ}
    (hpoly : lam ^ 2 - ((n : ℝ) - k + 1) * lam + ((n : ℝ) - 2 * k) ≤ 0) :
    lowerBound n k ≤ lam := by
  unfold lowerBound
  have hdisc : ((n : ℝ) - k + 1 - 2 * lam) ^ 2 ≤ ((n : ℝ) - k + 1) ^ 2 - 4 * ((n : ℝ) - 2 * k) := by
    nlinarith
  have hsqrt : (n : ℝ) - k + 1 - 2 * lam ≤ Real.sqrt (((n : ℝ) - k + 1) ^ 2 - 4 * ((n : ℝ) - 2 * k)) := by
    calc (n : ℝ) - k + 1 - 2 * lam
      _ ≤ |((n : ℝ) - k + 1 - 2 * lam)| := le_abs_self _
      _ = Real.sqrt (((n : ℝ) - k + 1 - 2 * lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (((n : ℝ) - k + 1) ^ 2 - 4 * ((n : ℝ) - 2 * k)) := Real.sqrt_le_sqrt hdisc
  linarith

private lemma lowerBound_le_one {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) :
    lowerBound n k ≤ 1 := by
  apply lowerBound_le_of_poly_nonpos'
  nlinarith

private lemma lowerBound_half_eq_zero {n : ℕ} :
    lowerBound n ((n : ℝ) / 2) = 0 := by
  unfold lowerBound
  have h0 : (n : ℝ) - 2 * ((n : ℝ) / 2) = 0 := by ring
  rw [h0, mul_zero, sub_zero]
  have hnn : 0 ≤ (n : ℝ) - (n : ℝ) / 2 + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [Real.sqrt_sq hnn]
  ring

private lemma cut_sum_eq {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (H : Finset (Fin n)) :
    ∑ i ∈ H, ∑ j ∈ Hᶜ, (if G.Adj i j then x i - x j else 0) =
      ∑ i ∈ H, lapApply G x i := by
  unfold lapApply
  have hsplit : ∀ i ∈ H,
      (∑ j : Fin n, if G.Adj i j then x i - x j else (0 : ℝ)) =
      (∑ j ∈ H, if G.Adj i j then x i - x j else 0) +
      (∑ j ∈ Hᶜ, if G.Adj i j then x i - x j else 0) := by
    intro i _
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hzero : ∑ i ∈ H, ∑ j ∈ H, (if G.Adj i j then x i - x j else (0 : ℝ)) = 0 :=
    sum_adj_antisymm G x H
  linarith

private lemma exists_neighbor_in_closedNbr_of_eccent_lt_three {n : ℕ} (G : SimpleGraph (Fin n))
    {v z : Fin n} (hv : ¬ (3 ≤ G.eccent v)) (hne : v ≠ z) :
    ∃ y : Fin n, G.Adj v y ∧ (y = z ∨ G.Adj y z) := by
  have hlt : G.edist v z < 3 := lt_of_le_of_lt G.edist_le_eccent (lt_of_not_ge hv)
  have hne_top : G.edist v z ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hlen : p.length ≤ 2 := by
    have hlt' : (p.length : ℕ∞) < 3 := hp ▸ hlt
    have hnat : p.length < 3 := by exact_mod_cast hlt'
    omega
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj rest =>
    cases rest with
    | nil => exact ⟨_, hadj, Or.inl rfl⟩
    | cons hadj2 rest2 =>
      cases rest2 with
      | nil => exact ⟨_, hadj, Or.inr hadj2⟩
      | cons _ _ => simp at hlen

private noncomputable def vertexWeight {n : ℕ} (H : Finset (Fin n)) (a b : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ H then (b / 2) * x i else -(a / 2) * x i

private lemma sgl_common_bounds {lam a b : ℝ} (hlam_pos : 0 < lam) (hlam1 : lam < 1)
    (hab_sum : a + b = 2) (hab_le : a * b ≤ 1) :
    let h := ((1 - lam) * a - (1 - lam) * b) / (2 - lam)
    1 - lam ≤ (1 - lam * b / 2) * h + (1 - lam) * b ∧
    1 - lam ≤ (1 - lam) * a - (1 - lam * a / 2) * h := by
  intro h
  have h2ml_pos : 0 < 2 - lam := by linarith
  have hval1 : (1 - lam * b / 2) * h + (1 - lam) * b = (1 - lam) * (2 - lam * a * b) / (2 - lam) := by
    simp only [h]
    field_simp [ne_of_gt h2ml_pos]
    have ha : a = 2 - b := by linarith
    rw [ha]; ring
  have hval2 : (1 - lam) * a - (1 - lam * a / 2) * h = (1 - lam) * (2 - lam * a * b) / (2 - lam) := by
    simp only [h]
    field_simp [ne_of_gt h2ml_pos]
    have ha : a = 2 - b := by linarith
    rw [ha]; ring
  have hge : 1 - lam ≤ (1 - lam) * (2 - lam * a * b) / (2 - lam) := by
    rw [le_div_iff₀ h2ml_pos]
    have hdiff : (1 - lam) * (2 - lam * a * b) - (1 - lam) * (2 - lam) = (1 - lam) * lam * (1 - a * b) := by ring
    have hnn : 0 ≤ (1 - lam) * lam * (1 - a * b) := by
      apply mul_nonneg
      · exact mul_nonneg (by linarith) (le_of_lt hlam_pos)
      · linarith
    linarith
  exact ⟨hval1 ▸ hge, hval2 ▸ hge⟩

private lemma sgl_H_step {lam a b h beta xi xsel : ℝ} (hlam_pos : 0 < lam) (hlam1 : lam < 1)
    (ha_pos : 0 < a) (_hb_pos : 0 < b) (hab_sum : a + b = 2)
    (hxi : h ≤ xi) (hxsel : xsel ≤ -beta) (hcommon : 1 - lam ≤ (1 - lam * b / 2) * h + beta) :
    1 - lam ≤ (xi - xsel) - lam * ((b / 2) * xi) := by
  have hc : 0 < 1 - lam * b / 2 := by nlinarith
  nlinarith

private lemma sgl_J_step {lam a b h alpha xj xsel : ℝ} (hlam_pos : 0 < lam) (hlam1 : lam < 1)
    (_ha_pos : 0 < a) (hb_pos : 0 < b) (hab_sum : a + b = 2)
    (hxj : xj < h) (hxsel : alpha ≤ xsel) (hcommon : 1 - lam ≤ alpha - (1 - lam * a / 2) * h) :
    1 - lam ≤ (xsel - xj) - lam * (-(a / 2) * xj) := by
  have hc : 0 < 1 - lam * a / 2 := by nlinarith
  nlinarith

private lemma dbl_step {lam a b t sxi sxj : ℝ} (hlam_pos : 0 < lam) (hlam1 : lam < 1)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hab_sum : a + b = 2) (hab_le : a * b ≤ 1)
    (ht : 1 ≤ t) (hxi : (t - lam) * a ≤ sxi) (hxj : (t - lam) * b ≤ sxj) :
    2 * t * (1 - lam) - lam * (1 - lam) ≤ (1 - lam * b / 2) * sxi + (1 - lam * a / 2) * sxj := by
  have hc1 : 0 < 1 - lam * b / 2 := by nlinarith
  have hc2 : 0 < 1 - lam * a / 2 := by nlinarith
  have hA : (1 - lam * b / 2) * ((t - lam) * a) ≤ (1 - lam * b / 2) * sxi :=
    mul_le_mul_of_nonneg_left hxi (le_of_lt hc1)
  have hB : (1 - lam * a / 2) * ((t - lam) * b) ≤ (1 - lam * a / 2) * sxj :=
    mul_le_mul_of_nonneg_left hxj (le_of_lt hc2)
  have hcomb : (1 - lam * b / 2) * ((t - lam) * a) + (1 - lam * a / 2) * ((t - lam) * b) =
      (t - lam) * (2 - lam * a * b) := by
    have : a + b = 2 := hab_sum
    nlinarith
  have hstep2 : 2 * t * (1 - lam) - lam * (1 - lam) ≤ (t - lam) * (2 - lam * a * b) := by
    have hdiff : (t - lam) * (2 - lam * a * b) - (2 * t * (1 - lam) - lam * (1 - lam)) =
        lam * (t - lam) * (1 - a * b) + lam * (t - 1) := by ring
    have hnn1 : 0 ≤ lam * (t - lam) * (1 - a * b) := by
      apply mul_nonneg
      · exact mul_nonneg (le_of_lt hlam_pos) (by linarith)
      · linarith
    have hnn2 : 0 ≤ lam * (t - 1) := mul_nonneg (le_of_lt hlam_pos) (by linarith)
    linarith
  linarith

private lemma final_poly_of_central {n : ℕ} {k c lam F qC qD : ℝ}
    (hc_real : c = (n : ℝ) - 2 * k)
    (hcentral : (c - lam) * (1 - lam) ≤ F - lam * qC)
    (hF_minus_C : F - lam * qC = lam * qD)
    (hD_bound : lam * qD ≤ k * lam) :
    lam ^ 2 - ((n : ℝ) - k + 1) * lam + ((n : ℝ) - 2 * k) ≤ 0 := by
  have h1 : (c - lam) * (1 - lam) ≤ k * lam := by linarith
  rw [hc_real] at h1
  have h2 : lam ^ 2 - ((n : ℝ) - k + 1) * lam + ((n : ℝ) - 2 * k) =
      (((n : ℝ) - 2 * k) - lam) * (1 - lam) - k * lam := by ring
  linarith

/--
**Conjecture 1 (Barrett–Evans–Hall–Kempton, arXiv:2201.04225).**
For every finite simple graph $G$ on $n \ge 2$ vertices, with $D(G) = \{v \mid \mathrm{ecc}(v) \ge 3\}$
and $k = |D(G)|/2$,
$$\lambda_2(G) \ge \frac{n - k + 1 - \sqrt{(n - k + 1)^2 - 4(n - 2k)}}{2}.$$
-/
theorem algebraic_connectivity_lower_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    lowerBound n ((farVertices G).ncard / 2 : ℝ) ≤ algebraicConnectivity G := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlam_nn : 0 ≤ algebraicConnectivity G := algebraicConnectivity_nonneg hn G
  -- Case 0: G disconnected => every vertex has eccent = ⊤ ≥ 3 => |D| = n => lowerBound = 0 ≤ λ
  by_cases hconn : G.Connected
  swap
  · have hD_univ : farVertices G = Set.univ := by
      ext v
      simp only [farVertices, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hne_all : ∃ w : Fin n, ¬ G.Reachable v w := by
        by_contra hall
        push Not at hall
        apply hconn
        exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
      obtain ⟨w, hw⟩ := hne_all
      have hed : G.edist v w = ⊤ := by
        by_contra hne_top
        exact hw (SimpleGraph.edist_ne_top_iff_reachable.mp hne_top)
      have hecc : G.eccent v = ⊤ := top_unique (hed ▸ G.edist_le_eccent)
      rw [hecc]
      exact le_top
    have hcard : (farVertices G).ncard = n := by
      rw [hD_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard, lowerBound_half_eq_zero]
    exact hlam_nn
  -- Connected case: 0 < λ
  set lam := algebraicConnectivity G
  have hlam_pos : 0 < lam := algebraicConnectivity_pos_of_connected hn G hconn
  set D_fin : Finset (Fin n) := Finset.univ.filter (fun v => 3 ≤ G.eccent v)
  set C_fin : Finset (Fin n) := D_finᶜ
  have hD_card : (farVertices G).ncard = D_fin.card := by
    have hset : farVertices G = (D_fin : Set (Fin n)) := by
      ext v; simp [farVertices, D_fin]
    rw [hset, Set.ncard_coe_finset]
  set k : ℝ := (D_fin.card : ℝ) / 2
  set c : ℕ := C_fin.card
  have hc_add : c + D_fin.card = n := by
    have h1 := Finset.card_add_card_compl D_fin
    rw [Fintype.card_fin] at h1
    simp only [c, C_fin]
    omega
  have hc_real : (c : ℝ) = (n : ℝ) - 2 * k := by
    have h1 : (c : ℝ) + (D_fin.card : ℝ) = (n : ℝ) := by exact_mod_cast hc_add
    simp only [k]
    linarith
  have hk_nn : 0 ≤ k := by simp only [k]; positivity
  rw [hD_card]
  -- Case 1: 1 ≤ lam => lowerBound ≤ 1 ≤ lam
  by_cases hlam1 : 1 ≤ lam
  · exact (lowerBound_le_one hk_nn).trans hlam1
  push Not at hlam1
  -- Case 2: c = 0 => |D| = n => lowerBound = 0 ≤ lam
  by_cases hc0 : c = 0
  · have hDn : D_fin.card = n := by omega
    rw [hDn, lowerBound_half_eq_zero]
    exact hlam_nn
  -- Main case: 0 < lam < 1 and 0 < c
  -- Step 1: Obtain Fiedler eigenvector and rescale so max = a, min = -b, a + b = 2, a*b ≤ 1
  obtain ⟨x₀, hx₀_ne, hx₀_sum, _, hx₀_eig⟩ := exists_fiedler_vec hn G
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ x₀ huniv_ne
  obtain ⟨w, _, hw_min⟩ := Finset.exists_min_image Finset.univ x₀ huniv_ne
  have hmax_pos : 0 < x₀ u := by
    by_contra hle
    push Not at hle
    have hall0 : ∀ v : Fin n, x₀ v = 0 := by
      have hneg : ∀ v : Fin n, x₀ v ≤ 0 := fun v => (hu_max v (Finset.mem_univ v)).trans hle
      have hsum_neg : ∑ v : Fin n, (-x₀ v) = 0 := by simp [hx₀_sum]
      intro v
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => neg_nonneg.mpr (hneg z))).mp hsum_neg v (Finset.mem_univ v)
      linarith
    exact hx₀_ne (funext hall0)
  have hmin_neg : x₀ w < 0 := by
    by_contra hge
    push Not at hge
    have hall0 : ∀ v : Fin n, x₀ v = 0 := by
      have hnn : ∀ v : Fin n, 0 ≤ x₀ v := fun v => hge.trans (hw_min v (Finset.mem_univ v))
      exact fun v => (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hnn z)).mp hx₀_sum v (Finset.mem_univ v)
    exact hx₀_ne (funext hall0)
  have hspan_pos : 0 < x₀ u - x₀ w := by linarith
  let sc : ℝ := 2 / (x₀ u - x₀ w)
  have hsc_pos : 0 < sc := div_pos (by norm_num) hspan_pos
  let x : Fin n → ℝ := sc • x₀
  have hx_sum : ∑ v : Fin n, x v = 0 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx₀_sum, mul_zero]
  have hx_eig : ∀ v : Fin n, lapApply G x v = lam * x v := by
    intro v
    rw [lapApply_smul, hx₀_eig v]
    simp only [x, Pi.smul_apply, smul_eq_mul]; ring
  set a : ℝ := x u
  set b : ℝ := -x w
  have ha_pos : 0 < a := by simp only [a, x, Pi.smul_apply, smul_eq_mul]; positivity
  have hb_pos : 0 < b := by
    simp only [b, x, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hab_sum : a + b = 2 := by
    simp only [a, b, x, Pi.smul_apply, smul_eq_mul, sc]
    field_simp [ne_of_gt hspan_pos]
    ring
  have hab_le : a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  have hx_le_a : ∀ v : Fin n, x v ≤ a := fun v =>
    mul_le_mul_of_nonneg_left (hu_max v (Finset.mem_univ v)) (le_of_lt hsc_pos)
  have hx_ge_neg_b : ∀ v : Fin n, -b ≤ x v := by
    intro v
    simp only [b, neg_neg]
    exact mul_le_mul_of_nonneg_left (hw_min v (Finset.mem_univ v)) (le_of_lt hsc_pos)
  have heig_u : ∑ j : Fin n, (if G.Adj u j then a - x j else 0) = lam * a := hx_eig u
  have heig_w : ∑ j : Fin n, (if G.Adj w j then x j + b else 0) = lam * b := by
    have hw := hx_eig w
    unfold lapApply at hw
    have hneg : ∑ j : Fin n, (if G.Adj w j then x j + b else (0 : ℝ)) =
        -(∑ j : Fin n, if G.Adj w j then x w - x j else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp only [b]; ring
      · ring
    rw [hneg, hw]
    have hxw : x w = -b := by linarith
    rw [hxw]; ring
  set alpha : ℝ := (1 - lam) * a
  set beta : ℝ := (1 - lam) * b
  have halpha_pos : 0 < alpha := mul_pos (by linarith) ha_pos
  have hbeta_pos : 0 < beta := mul_pos (by linarith) hb_pos
  have hNu : ∀ j : Fin n, (j = u ∨ G.Adj j u) → alpha ≤ x j := by
    rintro j (rfl | hadj)
    · simp only [alpha, a]; nlinarith
    · have hadj' : G.Adj u j := hadj.symm
      have h1 : (if G.Adj u j then a - x j else (0 : ℝ)) ≤
          ∑ v : Fin n, if G.Adj u v then a - x v else 0 :=
        Finset.single_le_sum (f := fun v => if G.Adj u v then a - x v else (0 : ℝ))
          (fun v _ => by split_ifs; linarith [hx_le_a v]; exact le_rfl) (Finset.mem_univ j)
      simp only [hadj', ite_true] at h1
      simp only [alpha]; linarith
  have hNw : ∀ j : Fin n, (j = w ∨ G.Adj j w) → x j ≤ -beta := by
    rintro j (rfl | hadj)
    · simp only [beta, b]; nlinarith
    · have hadj' : G.Adj w j := hadj.symm
      have h1 : (if G.Adj w j then x j + b else (0 : ℝ)) ≤
          ∑ v : Fin n, if G.Adj w v then x v + b else 0 :=
        Finset.single_le_sum (f := fun v => if G.Adj w v then x v + b else (0 : ℝ))
          (fun v _ => by split_ifs; linarith [hx_ge_neg_b v]; exact le_rfl) (Finset.mem_univ j)
      simp only [hadj', ite_true] at h1
      simp only [beta]; linarith
  -- Step 2: Cut threshold h = (alpha - beta) / (2 - lam), sets H and J, weights q
  set h : ℝ := (alpha - beta) / (2 - lam)
  have h2ml_pos : 0 < 2 - lam := by linarith
  have h_gt_neg_beta : -beta < h := by
    have : 0 < h + beta := by
      simp only [h]
      rw [div_add' _ _ _ (ne_of_gt h2ml_pos)]
      apply div_pos _ h2ml_pos
      nlinarith
    linarith
  have h_lt_alpha : h < alpha := by
    have : 0 < alpha - h := by
      simp only [h]
      rw [sub_div' (ne_of_gt h2ml_pos)]
      apply div_pos _ h2ml_pos
      nlinarith
    linarith
  set H : Finset (Fin n) := Finset.univ.filter (fun i => h ≤ x i)
  set J : Finset (Fin n) := Hᶜ
  have hJ_iff : ∀ j : Fin n, j ∈ J ↔ x j < h := by
    intro j; simp [J, H]
  have hH_iff : ∀ i : Fin n, i ∈ H ↔ h ≤ x i := by
    intro i; simp [H]
  set F : ℝ := ∑ i ∈ H, ∑ j ∈ J, if G.Adj i j then x i - x j else 0
  have hF_H : F = lam * ∑ i ∈ H, x i := by
    have h1 : F = ∑ i ∈ H, lapApply G x i := cut_sum_eq G x H
    rw [h1]
    simp_rw [hx_eig]
    rw [← Finset.mul_sum]
  have hF_J : F = -lam * ∑ j ∈ J, x j := by
    have hsum_split : ∑ i ∈ H, x i + ∑ j ∈ J, x j = 0 := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, hx_sum]
    have hneg : ∑ i ∈ H, x i = -∑ j ∈ J, x j := by linarith
    rw [hF_H, hneg]; ring
  let q : Fin n → ℝ := vertexWeight H a b x
  have hF_q : F = lam * ∑ i : Fin n, q i := by
    have hsplit : ∑ i : Fin n, q i = ∑ i ∈ H, q i + ∑ j ∈ J, q j := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hqH : ∑ i ∈ H, q i = (b / 2) * ∑ i ∈ H, x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => by
        change vertexWeight H a b x i = _
        unfold vertexWeight
        simp only [hi, ite_true]
    have hqJ : ∑ j ∈ J, q j = -(a / 2) * ∑ j ∈ J, x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => by
        have hnotH : j ∉ H := by simpa [J] using hj
        change vertexWeight H a b x j = _
        unfold vertexWeight
        simp only [hnotH, ite_false]
    have hmul : lam * ((b / 2) * ∑ i ∈ H, x i + -(a / 2) * ∑ j ∈ J, x j) =
        (b / 2) * (lam * ∑ i ∈ H, x i) + (a / 2) * (-lam * ∑ j ∈ J, x j) := by ring
    rw [hsplit, hqH, hqJ, hmul, ← hF_H, ← hF_J]
    have hcomb : (b / 2) * F + (a / 2) * F = ((a + b) / 2) * F := by ring
    rw [hcomb, hab_sum]; ring
  have hq_le : ∀ i : Fin n, q i ≤ 1 / 2 := by
    intro i
    change vertexWeight H a b x i ≤ 1 / 2
    unfold vertexWeight
    split_ifs
    · nlinarith [hx_le_a i, hb_pos, hab_le]
    · nlinarith [hx_ge_neg_b i, ha_pos, hab_le]
  have hD_bound : lam * ∑ i ∈ D_fin, q i ≤ k * lam := by
    have h1 : ∑ i ∈ D_fin, q i ≤ ∑ _i ∈ D_fin, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => hq_le i
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    simp only [k]
    nlinarith
  -- Step 3: Each v ∈ C_fin selects a crossing neighbor sel v
  have hsel_H : ∀ i : Fin n, i ∈ C_fin → i ∈ H → ∃ j : Fin n, G.Adj i j ∧ (j = w ∨ G.Adj j w) := by
    intro i hiC hiH
    have hi_notD : ¬ (3 ≤ G.eccent i) := by simpa [C_fin, D_fin] using hiC
    have hi_ne_w : i ≠ w := by
      intro heq
      have h1 : h ≤ x w := by simpa [heq] using (hH_iff i).mp hiH
      have h2 : x w ≤ -beta := hNw w (Or.inl rfl)
      linarith [h_gt_neg_beta]
    exact exists_neighbor_in_closedNbr_of_eccent_lt_three G hi_notD hi_ne_w
  have hsel_J : ∀ j : Fin n, j ∈ C_fin → j ∈ J → ∃ i : Fin n, G.Adj j i ∧ (i = u ∨ G.Adj i u) := by
    intro j hjC hjJ
    have hj_notD : ¬ (3 ≤ G.eccent j) := by simpa [C_fin, D_fin] using hjC
    have hj_ne_u : j ≠ u := by
      intro heq
      have h1 : x u < h := by simpa [heq] using (hJ_iff j).mp hjJ
      have h2 : alpha ≤ x u := hNu u (Or.inl rfl)
      linarith [h_lt_alpha]
    exact exists_neighbor_in_closedNbr_of_eccent_lt_three G hj_notD hj_ne_u
  let sel : Fin n → Fin n := fun v =>
    if hvC : v ∈ C_fin then
      if hvH : v ∈ H then (hsel_H v hvC hvH).choose
      else (hsel_J v hvC (by simpa [J] using hvH)).choose
    else v
  have hsel_H_spec : ∀ i, i ∈ C_fin → i ∈ H →
      G.Adj i (sel i) ∧ (sel i = w ∨ G.Adj (sel i) w) ∧ sel i ∈ J := by
    intro i hiC hiH
    have hsp := (hsel_H i hiC hiH).choose_spec
    have heq : sel i = (hsel_H i hiC hiH).choose := by simp [sel, hiC, hiH]
    rw [heq]
    refine ⟨hsp.1, hsp.2, (hJ_iff _).mpr (lt_of_le_of_lt (hNw _ hsp.2) h_gt_neg_beta)⟩
  have hsel_J_spec : ∀ j, j ∈ C_fin → j ∈ J →
      G.Adj (sel j) j ∧ (sel j = u ∨ G.Adj (sel j) u) ∧ sel j ∈ H := by
    intro j hjC hjJ
    have hj_notH : j ∉ H := by simpa [J] using hjJ
    have hsp := (hsel_J j hjC hjJ).choose_spec
    have heq : sel j = (hsel_J j hjC hjJ).choose := by simp [sel, hjC, hj_notH]
    rw [heq]
    refine ⟨hsp.1.symm, hsp.2, (hH_iff _).mpr (le_of_lt (lt_of_lt_of_le h_lt_alpha (hNu _ hsp.2)))⟩
  -- Partition C_fin into doubly selected (C_dbl) and singly selected (C_sgl)
  set C_dbl : Finset (Fin n) := C_fin.filter (fun v => sel v ∈ C_fin ∧ sel (sel v) = v)
  set C_sgl : Finset (Fin n) := C_fin.filter (fun v => ¬ (sel v ∈ C_fin ∧ sel (sel v) = v))
  set CH_dbl : Finset (Fin n) := C_dbl ∩ H
  set CJ_dbl : Finset (Fin n) := C_dbl ∩ J
  set CH_sgl : Finset (Fin n) := C_sgl ∩ H
  set CJ_sgl : Finset (Fin n) := C_sgl ∩ J
  have hsel_bij : ∀ i ∈ CH_dbl, sel i ∈ CJ_dbl := by
    intro i hi
    have hi_dbl : i ∈ C_dbl := (Finset.mem_inter.mp hi).1
    have hi_H : i ∈ H := (Finset.mem_inter.mp hi).2
    have hiC : i ∈ C_fin := (Finset.mem_filter.mp hi_dbl).1
    obtain ⟨hsiC, hss⟩ := (Finset.mem_filter.mp hi_dbl).2
    have hsiJ : sel i ∈ J := (hsel_H_spec i hiC hi_H).2.2
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hsiC, ?_, ?_⟩, hsiJ⟩
    · rw [hss]; exact hiC
    · rw [hss]
  have hsel_bij_inv : ∀ j ∈ CJ_dbl, sel j ∈ CH_dbl := by
    intro j hj
    have hj_dbl : j ∈ C_dbl := (Finset.mem_inter.mp hj).1
    have hj_J : j ∈ J := (Finset.mem_inter.mp hj).2
    have hjC : j ∈ C_fin := (Finset.mem_filter.mp hj_dbl).1
    obtain ⟨hsjC, hss⟩ := (Finset.mem_filter.mp hj_dbl).2
    have hsjH : sel j ∈ H := (hsel_J_spec j hjC hj_J).2.2
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hsjC, ?_, ?_⟩, hsjH⟩
    · rw [hss]; exact hjC
    · rw [hss]
  have hcard_CJ_dbl : CJ_dbl.card = CH_dbl.card := by
    symm
    apply Finset.card_bij (fun i _ => sel i)
    · exact hsel_bij
    · intro i1 hi1 i2 hi2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).1).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).1).2.2
      rw [← h1, ← h2, heq]
    · intro j hj
      exact ⟨sel j, hsel_bij_inv j hj, (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2.2⟩
  -- Embed selected crossing edges as pairwise disjoint subsets of H ×ˢ J
  let E_dbl : Finset (Fin n × Fin n) := CH_dbl.image (fun i => (i, sel i))
  let E_sgl_H : Finset (Fin n × Fin n) := CH_sgl.image (fun i => (i, sel i))
  let E_sgl_J : Finset (Fin n × Fin n) := CJ_sgl.image (fun j => (sel j, j))
  have hE_dbl_sub : E_dbl ⊆ H ×ˢ J := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hiH := (Finset.mem_inter.mp hi).2
    have hiC := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
    exact Finset.mem_product.mpr ⟨hiH, (hsel_H_spec i hiC hiH).2.2⟩
  have hE_sgl_H_sub : E_sgl_H ⊆ H ×ˢ J := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hiH := (Finset.mem_inter.mp hi).2
    have hiC := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
    exact Finset.mem_product.mpr ⟨hiH, (hsel_H_spec i hiC hiH).2.2⟩
  have hE_sgl_J_sub : E_sgl_J ⊆ H ×ˢ J := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hjJ := (Finset.mem_inter.mp hj).2
    have hjC := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
    exact Finset.mem_product.mpr ⟨(hsel_J_spec j hjC hjJ).2.2, hjJ⟩
  have hdisj_dbl_sglH : Disjoint E_dbl E_sgl_H := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp hp2
    have hi12 : i2 = i1 := congrArg Prod.fst heq
    subst hi12
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).1).2
    exact h2 h1
  have hdisj_dbl_sglJ : Disjoint E_dbl E_sgl_J := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hp2
    have hjeq : j = sel i := congrArg Prod.snd heq
    subst hjeq
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (hsel_bij i hi)).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    exact h2 h1
  have hdisj_sglH_sglJ : Disjoint E_sgl_H E_sgl_J := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hp2
    have h1 : sel j = i := congrArg Prod.fst heq
    have h2 : j = sel i := congrArg Prod.snd heq
    have hjC : j ∈ C_fin := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
    have hi_not : ¬ (sel i ∈ C_fin ∧ sel (sel i) = i) :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
    exact hi_not ⟨h2 ▸ hjC, by rw [← h2, h1]⟩
  -- F is bounded below by the sum over E_dbl ∪ E_sgl_H ∪ E_sgl_J
  let edgeVal : Fin n × Fin n → ℝ := fun p => if G.Adj p.1 p.2 then x p.1 - x p.2 else 0
  have hedgeVal_nn : ∀ p ∈ H ×ˢ J, 0 ≤ edgeVal p := by
    intro p hp
    obtain ⟨hpH, hpJ⟩ := Finset.mem_product.mp hp
    simp only [edgeVal]
    split_ifs
    · linarith [(hH_iff p.1).mp hpH, (hJ_iff p.2).mp hpJ]
    · exact le_rfl
  have hF_eq_prod : F = ∑ p ∈ H ×ˢ J, edgeVal p := by
    simp only [F, edgeVal, Finset.sum_product]
  have hF_ge_union : ∑ p ∈ E_dbl, edgeVal p + ∑ p ∈ E_sgl_H, edgeVal p + ∑ p ∈ E_sgl_J, edgeVal p ≤ F := by
    rw [hF_eq_prod]
    have hU_sub : (E_dbl ∪ E_sgl_H) ∪ E_sgl_J ⊆ H ×ˢ J :=
      Finset.union_subset (Finset.union_subset hE_dbl_sub hE_sgl_H_sub) hE_sgl_J_sub
    have hdisj2 : Disjoint (E_dbl ∪ E_sgl_H) E_sgl_J :=
      Finset.disjoint_union_left.mpr ⟨hdisj_dbl_sglJ, hdisj_sglH_sglJ⟩
    calc ∑ p ∈ E_dbl, edgeVal p + ∑ p ∈ E_sgl_H, edgeVal p + ∑ p ∈ E_sgl_J, edgeVal p
      _ = ∑ p ∈ (E_dbl ∪ E_sgl_H) ∪ E_sgl_J, edgeVal p := by
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj_dbl_sglH]
      _ ≤ ∑ p ∈ H ×ˢ J, edgeVal p := Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun p hp _ => hedgeVal_nn p hp)
  have hsum_E_dbl : ∑ p ∈ E_dbl, edgeVal p = ∑ i ∈ CH_dbl, (x i - x (sel i)) := by
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiH := (Finset.mem_inter.mp hi).2
    have hiC := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
    dsimp only [edgeVal]
    simp only [(hsel_H_spec i hiC hiH).1, ite_true]
  have hsum_E_sglH : ∑ p ∈ E_sgl_H, edgeVal p = ∑ i ∈ CH_sgl, (x i - x (sel i)) := by
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiH := (Finset.mem_inter.mp hi).2
    have hiC := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
    dsimp only [edgeVal]
    simp only [(hsel_H_spec i hiC hiH).1, ite_true]
  have hsum_E_sglJ : ∑ p ∈ E_sgl_J, edgeVal p = ∑ j ∈ CJ_sgl, (x (sel j) - x j) := by
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.snd hab)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjJ := (Finset.mem_inter.mp hj).2
    have hjC := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
    dsimp only [edgeVal]
    simp only [(hsel_J_spec j hjC hjJ).1, ite_true]
  -- Partition ∑_{v ∈ C_fin} q v into CH_dbl, CJ_dbl, CH_sgl, CJ_sgl
  have hqC_split : ∑ v ∈ C_fin, q v =
      (∑ i ∈ CH_dbl, q i + ∑ j ∈ CJ_dbl, q j) + (∑ i ∈ CH_sgl, q i + ∑ j ∈ CJ_sgl, q j) := by
    have h1 : C_fin = C_dbl ∪ C_sgl := by
      ext v; simp [C_dbl, C_sgl]; tauto
    have hd1 : Disjoint C_dbl C_sgl := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have h2 : C_dbl = CH_dbl ∪ CJ_dbl := by
      ext v; simp [CH_dbl, CJ_dbl, J]
    have hd2 : Disjoint CH_dbl CJ_dbl :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (Finset.mem_inter.mp hv1).2
    have h3 : C_sgl = CH_sgl ∪ CJ_sgl := by
      ext v; simp [CH_sgl, CJ_sgl, J]
    have hd3 : Disjoint CH_sgl CJ_sgl :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (Finset.mem_inter.mp hv1).2
    rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2, h3, Finset.sum_union hd3]
  have hc_card_split : (c : ℝ) = (CH_dbl.card : ℝ) + (CH_dbl.card : ℝ) + (CH_sgl.card : ℝ) + (CJ_sgl.card : ℝ) := by
    have h1 : C_fin.card = C_dbl.card + C_sgl.card := by
      have hu : C_fin = C_dbl ∪ C_sgl := by ext v; simp [C_dbl, C_sgl]; tauto
      have hd : Disjoint C_dbl C_sgl := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [hu, Finset.card_union_of_disjoint hd]
    have h2 : C_dbl.card = CH_dbl.card + CJ_dbl.card := by
      have hu : C_dbl = CH_dbl ∪ CJ_dbl := by ext v; simp [CH_dbl, CJ_dbl, J]
      have hd : Disjoint CH_dbl CJ_dbl :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (Finset.mem_inter.mp hv1).2
      rw [hu, Finset.card_union_of_disjoint hd]
    have h3 : C_sgl.card = CH_sgl.card + CJ_sgl.card := by
      have hu : C_sgl = CH_sgl ∪ CJ_sgl := by ext v; simp [CH_sgl, CJ_sgl, J]
      have hd : Disjoint CH_sgl CJ_sgl :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (Finset.mem_inter.mp hv1).2
      rw [hu, Finset.card_union_of_disjoint hd]
    have hnat : c = CH_dbl.card + CH_dbl.card + CH_sgl.card + CJ_sgl.card := by
      simp only [c]; omega
    exact_mod_cast hnat
  -- Step 4: Singly selected edge bounds
  have hsgl_common : 1 - lam ≤ (1 - lam * b / 2) * h + beta ∧ 1 - lam ≤ alpha - (1 - lam * a / 2) * h :=
    sgl_common_bounds hlam_pos hlam1 hab_sum hab_le
  have hsgl_H_bound : (CH_sgl.card : ℝ) * (1 - lam) ≤ ∑ i ∈ CH_sgl, (x i - x (sel i)) - lam * ∑ i ∈ CH_sgl, q i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcard_sum : (CH_sgl.card : ℝ) * (1 - lam) = ∑ _i ∈ CH_sgl, (1 - lam) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hiH := (Finset.mem_inter.mp hi).2
    have hiC := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
    have hxi : h ≤ x i := (hH_iff i).mp hiH
    have hxsel : x (sel i) ≤ -beta := hNw _ (hsel_H_spec i hiC hiH).2.1
    have hqi : q i = (b / 2) * x i := by
      change vertexWeight H a b x i = _
      unfold vertexWeight
      simp only [hiH, ite_true]
    rw [hqi]
    exact sgl_H_step hlam_pos hlam1 ha_pos hb_pos hab_sum hxi hxsel hsgl_common.1
  have hsgl_J_bound : (CJ_sgl.card : ℝ) * (1 - lam) ≤ ∑ j ∈ CJ_sgl, (x (sel j) - x j) - lam * ∑ j ∈ CJ_sgl, q j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcard_sum : (CJ_sgl.card : ℝ) * (1 - lam) = ∑ _j ∈ CJ_sgl, (1 - lam) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjJ := (Finset.mem_inter.mp hj).2
    have hj_notH : j ∉ H := by simpa [J] using hjJ
    have hjC := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
    have hxj : x j < h := (hJ_iff j).mp hjJ
    have hxsel : alpha ≤ x (sel j) := hNu _ (hsel_J_spec j hjC hjJ).2.1
    have hqj : q j = -(a / 2) * x j := by
      change vertexWeight H a b x j = _
      unfold vertexWeight
      simp only [hj_notH, ite_false]
    rw [hqj]
    exact sgl_J_step hlam_pos hlam1 ha_pos hb_pos hab_sum hxj hxsel hsgl_common.2
  -- Step 5: Doubly selected edge bound
  have hdbl_qJ : ∑ j ∈ CJ_dbl, q j = ∑ i ∈ CH_dbl, q (sel i) := by
    symm
    apply Finset.sum_bij (fun i _ => sel i)
    · exact hsel_bij
    · intro i1 hi1 i2 hi2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).1).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).1).2.2
      rw [← h1, ← h2, heq]
    · intro j hj
      exact ⟨sel j, hsel_bij_inv j hj, (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2.2⟩
    · intro _ _; rfl
  have hdbl_bound : 2 * (CH_dbl.card : ℝ) * (1 - lam) - lam * (1 - lam) ≤
      ∑ i ∈ CH_dbl, (x i - x (sel i)) - lam * (∑ i ∈ CH_dbl, q i + ∑ j ∈ CJ_dbl, q j) := by
    set t : ℕ := CH_dbl.card
    by_cases ht0 : t = 0
    · have hCH_empty : CH_dbl = ∅ := Finset.card_eq_zero.mp ht0
      have hCJ_empty : CJ_dbl = ∅ := Finset.card_eq_zero.mp (by rw [hcard_CJ_dbl, ht0])
      simp only [t, ht0, Nat.cast_zero, hCH_empty, hCJ_empty, Finset.sum_empty]
      have hnn : 0 ≤ lam * (1 - lam) := mul_nonneg (le_of_lt hlam_pos) (by linarith)
      linarith
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ht0)
    have hCH_Nu : ∀ i ∈ CH_dbl, i = u ∨ G.Adj i u := by
      intro i hi
      have hsi : sel i ∈ CJ_dbl := hsel_bij i hi
      have hsiC : sel i ∈ C_fin := (Finset.mem_filter.mp (Finset.mem_inter.mp hsi).1).1
      have hsiJ : sel i ∈ J := (Finset.mem_inter.mp hsi).2
      have hss : sel (sel i) = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2.2
      have hspec := (hsel_J_spec (sel i) hsiC hsiJ).2.1
      rwa [hss] at hspec
    have hCJ_Nw : ∀ j ∈ CJ_dbl, j = w ∨ G.Adj j w := by
      intro j hj
      have hsj : sel j ∈ CH_dbl := hsel_bij_inv j hj
      have hsjC : sel j ∈ C_fin := (Finset.mem_filter.mp (Finset.mem_inter.mp hsj).1).1
      have hsjH : sel j ∈ H := (Finset.mem_inter.mp hsj).2
      have hss : sel (sel j) = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2.2
      have hspec := (hsel_H_spec (sel j) hsjC hsjH).2.1
      rwa [hss] at hspec
    have hsum_a : ∑ i ∈ CH_dbl, (a - x i) ≤ lam * a := by
      rw [← heig_u]
      have hle_ite : ∀ i ∈ CH_dbl, a - x i ≤ if G.Adj u i then a - x i else 0 := by
        intro i hi
        rcases hCH_Nu i hi with rfl | hadj
        · simp [a]
        · simp only [hadj.symm, ite_true, le_refl]
      calc ∑ i ∈ CH_dbl, (a - x i)
        _ ≤ ∑ i ∈ CH_dbl, (if G.Adj u i then a - x i else 0) := Finset.sum_le_sum hle_ite
        _ ≤ ∑ i : Fin n, (if G.Adj u i then a - x i else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun v _ _ => by split_ifs; linarith [hx_le_a v]; exact le_rfl)
    have hsum_b : ∑ j ∈ CJ_dbl, (x j + b) ≤ lam * b := by
      rw [← heig_w]
      have hle_ite : ∀ j ∈ CJ_dbl, x j + b ≤ if G.Adj w j then x j + b else 0 := by
        intro j hj
        rcases hCJ_Nw j hj with rfl | hadj
        · simp [b]
        · simp only [hadj.symm, ite_true, le_refl]
      calc ∑ j ∈ CJ_dbl, (x j + b)
        _ ≤ ∑ j ∈ CJ_dbl, (if G.Adj w j then x j + b else 0) := Finset.sum_le_sum hle_ite
        _ ≤ ∑ j : Fin n, (if G.Adj w j then x j + b else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun v _ _ => by split_ifs; linarith [hx_ge_neg_b v]; exact le_rfl)
    have hsum_xi : ((t : ℝ) - lam) * a ≤ ∑ i ∈ CH_dbl, x i := by
      have h1 : ∑ i ∈ CH_dbl, (a - x i) = (t : ℝ) * a - ∑ i ∈ CH_dbl, x i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hsum_neg_xj : ((t : ℝ) - lam) * b ≤ ∑ i ∈ CH_dbl, (-x (sel i)) := by
      have hbij_x : ∑ i ∈ CH_dbl, (-x (sel i)) = ∑ j ∈ CJ_dbl, (-x j) := by
        apply Finset.sum_bij (fun i _ => sel i)
        · exact hsel_bij
        · intro i1 hi1 i2 hi2 heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).1).2.2
          have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).1).2.2
          rw [← h1, ← h2, heq]
        · intro j hj
          exact ⟨sel j, hsel_bij_inv j hj, (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2.2⟩
        · intro _ _; rfl
      rw [hbij_x]
      have h1 : ∑ j ∈ CJ_dbl, (x j + b) = (t : ℝ) * b - ∑ j ∈ CJ_dbl, (-x j) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_CJ_dbl, Finset.sum_neg_distrib]
        ring
      linarith
    have hrew : ∑ i ∈ CH_dbl, (x i - x (sel i)) - lam * (∑ i ∈ CH_dbl, q i + ∑ j ∈ CJ_dbl, q j) =
        (1 - lam * b / 2) * ∑ i ∈ CH_dbl, x i + (1 - lam * a / 2) * ∑ i ∈ CH_dbl, (-x (sel i)) := by
      rw [hdbl_qJ]
      have hq1 : ∑ i ∈ CH_dbl, q i = (b / 2) * ∑ i ∈ CH_dbl, x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => by
          have hiH := (Finset.mem_inter.mp hi).2
          change vertexWeight H a b x i = _
          unfold vertexWeight
          simp only [hiH, ite_true]
      have hq2 : ∑ i ∈ CH_dbl, q (sel i) = (a / 2) * ∑ i ∈ CH_dbl, (-x (sel i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => by
          have hsiJ := (Finset.mem_inter.mp (hsel_bij i hi)).2
          have hnotH : sel i ∉ H := by simpa [J] using hsiJ
          change vertexWeight H a b x (sel i) = _
          unfold vertexWeight
          simp only [hnotH, ite_false]; ring
      rw [hq1, hq2]
      have hsub : ∑ i ∈ CH_dbl, (x i - x (sel i)) = ∑ i ∈ CH_dbl, x i + ∑ i ∈ CH_dbl, (-x (sel i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub]; ring
    rw [hrew]
    exact dbl_step hlam_pos hlam1 ha_pos hb_pos hab_sum hab_le ht_ge1 hsum_xi hsum_neg_xj
  -- Step 6: Combine central estimate with F - λ ∑_{v ∈ C} q v = λ ∑_{v ∈ D} q v ≤ k λ
  have hcentral : ((c : ℝ) - lam) * (1 - lam) ≤ F - lam * ∑ v ∈ C_fin, q v := by
    rw [hqC_split]
    have hcomb : ((CH_sgl.card : ℝ) * (1 - lam)) + ((CJ_sgl.card : ℝ) * (1 - lam)) +
        (2 * (CH_dbl.card : ℝ) * (1 - lam) - lam * (1 - lam)) = ((c : ℝ) - lam) * (1 - lam) := by
      rw [hc_card_split]; ring
    linarith [hF_ge_union, hsum_E_dbl, hsum_E_sglH, hsum_E_sglJ, hsgl_H_bound, hsgl_J_bound, hdbl_bound]
  have hF_minus_C : F - lam * ∑ v ∈ C_fin, q v = lam * ∑ v ∈ D_fin, q v := by
    have hCD : ∑ v ∈ D_fin, q v + ∑ v ∈ C_fin, q v = ∑ v : Fin n, q v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hF_q, ← hCD]; ring
  have hpoly : lam ^ 2 - ((n : ℝ) - k + 1) * lam + ((n : ℝ) - 2 * k) ≤ 0 :=
    final_poly_of_central hc_real hcentral hF_minus_C hD_bound
  exact lowerBound_le_of_poly_nonpos' hpoly

end Proof

end Arxiv220104225
