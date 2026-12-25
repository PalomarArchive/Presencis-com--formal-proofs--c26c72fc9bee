module

public import PresencisProofs.Erdos811Cliques.Blowup9Cert

@[expose] public section

/-!
# Erdős Problem 811: Blow-Up Proofs for `q = 8` (`K_{57} = 3 × K_{19}`) and `q = 9` (`K_{217} = 7 × K_{31}`)

1. **`q = 8` (`K_{57} = Fin 3 × ZMod 19`):**
   - 9 internal colors (within each `K_{19}`): circulant distance `min(d, 19 - d) - 1 ∈ Fin 9` (degree 2).
   - 19 cross colors (between distinct parts): `9 + (x + y).val ∈ Fin 28` (degree 2: 1 in each other part).
   - Any rainbow `K_8` must have part sizes `(4, 3, 1)` (`a(a-1)/2 + b(b-1)/2 + c(c-1)/2 = 9`),
     pairwise disjoint in `ZMod 19`. By translation + `ZMod 19` scaling, WLOG `C = {0}` and `1 ∈ A`.
   - Certified empty by pure-kernel GMP bitmask search (`searchQ8 = false`, ~1,332 nodes).

2. **`q = 9` (`K_{217} = Fin 7 × ZMod 31`):**
   - 5 internal colors (within each `K_{31}`): coset of `H = {1, 5, 25, 30, 26, 6} ≤ (ZMod 31)ˣ`
     of `x - y` (degree 6, closed under negation and multiplicative scaling!).
   - 31 cross colors (between distinct parts): `5 + (x + y).val ∈ Fin 36` (degree 6: 1 in each of 6 other parts).
   - Any rainbow `K_9` must have part sizes `(3, 2, 2, 1, 1, 0, 0)` (`∑ a_i.choose 2 = 5`),
     pairwise disjoint in `ZMod 31`. By translation + `(ZMod 31)ˣ` scaling + reflection `x ↦ 1 - x`
     + swapping the two size-2 parts, WLOG `P4 = {0}`, `P3 = {1}`, `min(P0) ≤ 15`, `min(P1) < min(P2)`.
   - Certified empty by 14 split pure-kernel GMP bitmask lemmas (`searchQ9For 2..15 = false`).
-/

namespace Erdos811

private instance : Fact (Nat.Prime 19) := ⟨by decide⟩
private instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- Linear-time `Nodup` certificate via a strictly increasing `ℕ`-valued key. -/
def isStrictlyInc : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ isStrictlyInc (b :: t)

lemma pairwise_lt_of_isStrictlyInc : ∀ L : List ℕ, isStrictlyInc L → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, ⟨hab, hrest⟩ => by
    have ih := pairwise_lt_of_isStrictlyInc (b :: t) hrest
    rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih⟩
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hab
    · exact lt_trans hab ((List.pairwise_cons.mp ih).1 x hx)

lemma nodup_of_map_strictlyInc {α : Type*} (k : α → ℕ) (L : List α)
    (h : isStrictlyInc (L.map k)) : L.Nodup :=
  List.Nodup.of_map k ((pairwise_lt_of_isStrictlyInc (L.map k) h).imp fun h' => Nat.ne_of_lt h')

/-! ## Case 7a: `q = 8` on `Fin 3 × ZMod 19` (`K_{57}`) -/

/-- Circulant distance in `ZMod 19` mapped to `0..8` for nonzero elements (`0 ↦ 0`). -/
def d19Nat (z : ℕ) : ℕ :=
  let m := z % 19
  if m == 0 then 0 else (min m (19 - m)) - 1

lemma d19Nat_lt (z : ZMod 19) : d19Nat z.val < 9 := by
  revert z; decide

lemma d19Nat_neg (z : ZMod 19) : d19Nat (-z).val = d19Nat z.val := by
  revert z; decide

lemma d19Nat_eq_iff (x y : ZMod 19) (hx : x ≠ 0) (hy : y ≠ 0) :
    d19Nat x.val = d19Nat y.val ↔ x = y ∨ x = -y := by
  revert x y; decide

lemma d19Nat_mul_eq_iff (lam x y : ZMod 19) (hlam : lam ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    d19Nat (lam * x).val = d19Nat (lam * y).val ↔ d19Nat x.val = d19Nat y.val := by
  have hlx : lam * x ≠ 0 := mul_ne_zero hlam hx
  have hly : lam * y ≠ 0 := mul_ne_zero hlam hy
  rw [d19Nat_eq_iff (lam * x) (lam * y) hlx hly, d19Nat_eq_iff x y hx hy]
  constructor
  · rintro (h | h)
    · left; exact mul_left_cancel₀ hlam h
    · right; exact mul_left_cancel₀ hlam (by simpa [mul_neg] using h)
  · rintro (rfl | rfl)
    · left; rfl
    · right; ring

lemma d19Nat_card_fiber (i : Fin 9) :
    (Finset.univ.filter fun z : ZMod 19 => z ≠ 0 ∧ d19Nat z.val = i.val).card = 2 := by
  revert i; decide

/-- Balanced 28-coloring of `K_{57}` on `Fin 3 × ZMod 19`. -/
def blowup8Coloring : SymColoring (Fin 3 × ZMod 19) (Nat.choose 8 2) where
  col u v :=
    if u.1 = v.1 then ⟨d19Nat (u.2 - v.2).val, by
      have h1 := d19Nat_lt (u.2 - v.2)
      have h2 : Nat.choose 8 2 = 28 := by decide
      omega⟩
    else ⟨9 + (u.2 + v.2).val, by
      have h1 := ZMod.val_lt (u.2 + v.2)
      have h2 : Nat.choose 8 2 = 28 := by decide
      omega⟩
  symm u v _ := by
    by_cases h : u.1 = v.1
    · rw [if_pos h, if_pos h.symm]
      ext; dsimp only
      have hneg : v.2 - u.2 = -(u.2 - v.2) := by ring
      rw [hneg, d19Nat_neg]
    · have h' : v.1 ≠ u.1 := Ne.symm h
      rw [if_neg h, if_neg h']
      ext; dsimp only; rw [add_comm u.2 v.2]

lemma blowup8Coloring_isRegular : blowup8Coloring.IsRegular 2 := by
  intro i ⟨p, x⟩
  have hch8 : Nat.choose 8 2 = 28 := by decide
  by_cases hi : i.val < 9
  · -- Internal color: neighbors must have same part `p` and `d19Nat (x - y).val = i.val`
    have hbij : (Finset.univ.filter fun u : Fin 3 × ZMod 19 =>
        u ≠ (p, x) ∧ blowup8Coloring.col (p, x) u = i).card =
        (Finset.univ.filter fun z : ZMod 19 => z ≠ 0 ∧ d19Nat z.val = i.val).card := by
      refine Finset.card_bij (fun u _ => x - u.2) ?_ ?_ ?_
      · rintro ⟨q, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup8Coloring] at hu ⊢
        rcases hu with ⟨hne, hcol⟩
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte] at hcol
          have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hne (Prod.ext rfl h.symm))
          exact ⟨hxy, congrArg Fin.val hcol⟩
        · simp only [hpq, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol
          dsimp at hv; omega
      · rintro ⟨q₁, y₁⟩ h1 ⟨q₂, y₂⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup8Coloring] at h1 h2
        have hq1 : p = q₁ := by
          by_contra hne; simp only [hne, ↓reduceIte] at h1
          have hv := congrArg Fin.val h1.2; dsimp at hv; omega
        have hq2 : p = q₂ := by
          by_contra hne; simp only [hne, ↓reduceIte] at h2
          have hv := congrArg Fin.val h2.2; dsimp at hv; omega
        exact Prod.ext (hq1.symm.trans hq2) (by linear_combination -heq)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨(p, x - z), ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup8Coloring, ↓reduceIte]
        refine ⟨fun h => hz.1 (by have := (Prod.mk.inj h).2; linear_combination -this), ?_⟩
        ext; simpa [sub_sub_cancel] using hz.2
    rw [hbij]
    exact d19Nat_card_fiber ⟨i.val, hi⟩
  · -- Cross color `i.val = 9 + c`: unique neighbor `(q, c - x)` in each of the 2 parts `q ≠ p`
    let c : ZMod 19 := ((i.val - 9 : ℕ) : ZMod 19)
    have hc_val : c.val = i.val - 9 := by
      simp only [c, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    have hbij : (Finset.univ.filter fun u : Fin 3 × ZMod 19 =>
        u ≠ (p, x) ∧ blowup8Coloring.col (p, x) u = i).card =
        ((Finset.univ : Finset (Fin 3)).erase p).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · rintro ⟨q, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup8Coloring] at hu
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ q⟩
        intro hqp
        subst hqp
        simp only [↓reduceIte] at hu
        have hv := congrArg Fin.val hu.2
        have hlt := d19Nat_lt (x - y)
        dsimp at hv; omega
      · rintro ⟨q₁, y₁⟩ h1 ⟨q₂, y₂⟩ h2 hq
        dsimp at hq; subst hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup8Coloring] at h1 h2
        have hpq : p ≠ q₁ := by
          intro h'; subst h'; simp only [↓reduceIte] at h1
          have hv := congrArg Fin.val h1.2; have := d19Nat_lt (x - y₁); dsimp at hv; omega
        simp only [hpq, ↓reduceIte] at h1 h2
        have hv1 : (x + y₁).val = (x + y₂).val := by
          have := congrArg Fin.val (h1.2.trans h2.2.symm); dsimp at this; omega
        have hxy : x + y₁ = x + y₂ := ZMod.val_injective 19 hv1
        exact Prod.ext rfl (by linear_combination hxy)
      · intro q hq
        rw [Finset.mem_erase] at hq
        have hpq : p ≠ q := Ne.symm hq.1
        refine ⟨(q, c - x), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup8Coloring, if_neg hpq]
        refine ⟨fun h => hpq (Prod.mk.inj h).1.symm, ?_⟩
        ext; dsimp; rw [add_sub_cancel, hc_val]; omega
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]

/-- Pure-kernel GMP bitmask searcher for `q = 8` (`A = {1, a1, a2, a3}`, `B = {b0, b1, b2}`, `C = {0}`). -/
def searchQ8B (a1 a2 a3 : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, start, pickedB, uc, ui =>
    if start + rem < 19 then
      searchLoop
        (fun y =>
          match tryAddBits [y, (y + 1) % 19, (y + a1) % 19, (y + a2) % 19, (y + a3) % 19] uc with
          | none => false
          | some uc' =>
            match tryAddBits (pickedB.map (fun b => d19Nat (y - b))) ui with
            | none => false
            | some ui' => searchQ8B a1 a2 a3 rem (y + 1) (y :: pickedB) uc' ui')
        start (19 - rem - start)
    else false

def searchQ8 : Bool :=
  searchLoop
    (fun a1 =>
      match tryAddBits [a1] (pow2Small 1) with
      | none => false
      | some uc1 =>
        let ui1 := pow2Small (d19Nat (a1 - 1))
        searchLoop
          (fun a2 =>
            match tryAddBits [a2] uc1 with
            | none => false
            | some uc2 =>
              match tryAddBits [d19Nat (a2 - 1), d19Nat (a2 - a1)] ui1 with
              | none => false
              | some ui2 =>
                searchLoop
                  (fun a3 =>
                    match tryAddBits [a3] uc2 with
                    | none => false
                    | some uc3 =>
                      match tryAddBits [d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)] ui2 with
                      | none => false
                      | some ui3 => searchQ8B a1 a2 a3 3 1 [] uc3 ui3)
                  (a2 + 1) (19 - (a2 + 1)))
          (a1 + 1) (18 - (a1 + 1)))
    2 15

lemma searchQ8_eq_false : searchQ8 = false := by decide

/-- Helper: partition of 8 into 3 parts with sum of `choose 2` equal to 9 must be a permutation of `(4, 3, 1)`. -/
lemma partition_8_three (a b c : ℕ) (hsum : a + b + c = 8)
    (hedges : a.choose 2 + b.choose 2 + c.choose 2 = 9) :
    (a = 4 ∧ b = 3 ∧ c = 1) ∨ (a = 4 ∧ b = 1 ∧ c = 3) ∨
    (a = 3 ∧ b = 4 ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 4) ∨
    (a = 1 ∧ b = 4 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 4) := by
  have hfin : ∀ x y z : Fin 9, x.val + y.val + z.val = 8 →
      x.val.choose 2 + y.val.choose 2 + z.val.choose 2 = 9 →
      (x.val = 4 ∧ y.val = 3 ∧ z.val = 1) ∨ (x.val = 4 ∧ y.val = 1 ∧ z.val = 3) ∨
      (x.val = 3 ∧ y.val = 4 ∧ z.val = 1) ∨ (x.val = 3 ∧ y.val = 1 ∧ z.val = 4) ∨
      (x.val = 1 ∧ y.val = 4 ∧ z.val = 3) ∨ (x.val = 1 ∧ y.val = 3 ∧ z.val = 4) := by
    decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hsum hedges

/-- Helper: extract sorted 3-element list from a `Finset ℕ` of card 3. -/
lemma finset_card_three_sorted (S : Finset ℕ) (hcard : S.card = 3) :
    ∃ x y z : ℕ, x < y ∧ y < z ∧ S = {x, y, z} := by
  let L := S.sort (· ≤ ·)
  have hlen : L.length = 3 := by rw [Finset.length_sort, hcard]
  have hpw : L.Pairwise (· < ·) := by
    have h1 := S.pairwise_sort (· ≤ ·)
    have h2 := S.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq =>
        Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h2) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      omega
  match hL : L with
  | [x, y, z] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
    refine ⟨x, y, z, hpw.1.1, hpw.2.1, ?_⟩
    ext u
    rw [← Finset.mem_sort (· ≤ ·)]
    change u ∈ L ↔ _
    rw [hL]; simp
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hL] at hlen

/-- Helper: extract sorted 2-element list from a `Finset ℕ` of card 2. -/
lemma finset_card_two_sorted (S : Finset ℕ) (hcard : S.card = 2) :
    ∃ x y : ℕ, x < y ∧ S = {x, y} := by
  let L := S.sort (· ≤ ·)
  have hlen : L.length = 2 := by rw [Finset.length_sort, hcard]
  have hpw : L.Pairwise (· < ·) := by
    have h1 := S.pairwise_sort (· ≤ ·)
    have h2 := S.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq =>
        Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h2) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      omega
  match hL : L with
  | [x, y] =>
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true] at hpw
    refine ⟨x, y, hpw.1, ?_⟩
    ext u
    rw [← Finset.mem_sort (· ≤ ·)]
    change u ∈ L ↔ _
    rw [hL]; simp
  | [] | [_] | _ :: _ :: _ :: _ => simp [hL] at hlen

/-- Soundness for `searchQ8B` given `b0 < b1 < b2 < 19`. -/
lemma searchQ8B_true_of_valid {a1 a2 a3 b0 b1 b2 uc ui : ℕ} {seenC seenI : List ℕ}
    (hb0 : 1 ≤ b0) (hb01 : b0 < b1) (hb12 : b1 < b2) (hb2 : b2 < 19)
    (hmC : MaskEq uc seenC) (hmI : MaskEq ui seenI)
    (hC_nodup : ([b0, (b0+1)%19, (b0+a1)%19, (b0+a2)%19, (b0+a3)%19] ++
                 [b1, (b1+1)%19, (b1+a1)%19, (b1+a2)%19, (b1+a3)%19] ++
                 [b2, (b2+1)%19, (b2+a1)%19, (b2+a2)%19, (b2+a3)%19]).Nodup)
    (hC_disj : ∀ c ∈ ([b0, (b0+1)%19, (b0+a1)%19, (b0+a2)%19, (b0+a3)%19] ++
                      [b1, (b1+1)%19, (b1+a1)%19, (b1+a2)%19, (b1+a3)%19] ++
                      [b2, (b2+1)%19, (b2+a1)%19, (b2+a2)%19, (b2+a3)%19]), c ∉ seenC)
    (hI_nodup : ([d19Nat (b1 - b0), d19Nat (b2 - b1), d19Nat (b2 - b0)]).Nodup)
    (hI_disj : ∀ c ∈ [d19Nat (b1 - b0), d19Nat (b2 - b1), d19Nat (b2 - b0)], c ∉ seenI) :
    searchQ8B a1 a2 a3 3 1 [] uc ui = true := by
  let L0 := [b0, (b0+1)%19, (b0+a1)%19, (b0+a2)%19, (b0+a3)%19]
  let L1 := [b1, (b1+1)%19, (b1+a1)%19, (b1+a2)%19, (b1+a3)%19]
  let L2 := [b2, (b2+1)%19, (b2+a1)%19, (b2+a2)%19, (b2+a3)%19]
  have hnd01 : (L0 ++ L1).Nodup := (List.nodup_append.mp hC_nodup).1
  have hnd0 : L0.Nodup := (List.nodup_append.mp hnd01).1
  have hnd1 : L1.Nodup := (List.nodup_append.mp hnd01).2.1
  have hdisj01 : ∀ x ∈ L0, ∀ y ∈ L1, x ≠ y := (List.nodup_append.mp hnd01).2.2
  have hnd2 : L2.Nodup := (List.nodup_append.mp hC_nodup).2.1
  have hdisj01_2 : ∀ x ∈ L0 ++ L1, ∀ y ∈ L2, x ≠ y := (List.nodup_append.mp hC_nodup).2.2
  -- Step 1: b0
  rw [searchQ8B, if_pos (by omega)]
  refine searchLoop_true_of_mem 1 (19 - 2 - 1) b0 hb0 (by omega) ?_
  obtain ⟨uc1, htryC0, hmC1⟩ := tryAddBits_of_disjoint_nodup L0 uc seenC hmC hnd0
    (fun c hc => hC_disj c (List.mem_append_left L2 (List.mem_append_left L1 hc)))
  change (match tryAddBits L0 uc with | none => false | some uc' => _) = true
  rw [htryC0]
  change (match tryAddBits [] ui with | none => false | some ui' => _) = true
  change searchQ8B a1 a2 a3 2 (b0 + 1) [b0] uc1 ui = true
  -- Step 2: b1
  rw [searchQ8B, if_pos (by omega)]
  refine searchLoop_true_of_mem (b0 + 1) (19 - 1 - (b0 + 1)) b1 (by omega) (by omega) ?_
  obtain ⟨uc2, htryC1, hmC2⟩ := tryAddBits_of_disjoint_nodup L1 uc1 (L0.reverse ++ seenC) hmC1 hnd1
    (fun c hc hmem => by
      simp only [List.mem_append, List.mem_reverse] at hmem
      rcases hmem with h0 | hs
      · exact hdisj01 c h0 c hc rfl
      · exact hC_disj c (List.mem_append_left L2 (List.mem_append_right L0 hc)) hs)
  change (match tryAddBits L1 uc1 with | none => false | some uc' => _) = true
  rw [htryC1]
  have hI0_nd : ([d19Nat (b1 - b0)]).Nodup := List.nodup_singleton _
  obtain ⟨ui1, htryI1, hmI1⟩ := tryAddBits_of_disjoint_nodup [d19Nat (b1 - b0)] ui seenI hmI hI0_nd
    (fun c hc => hI_disj c (by simp at hc; simp [hc]))
  change (match tryAddBits [d19Nat (b1 - b0)] ui with | none => false | some ui' => _) = true
  rw [htryI1]
  change searchQ8B a1 a2 a3 1 (b1 + 1) [b1, b0] uc2 ui1 = true
  -- Step 3: b2
  rw [searchQ8B, if_pos (by omega)]
  refine searchLoop_true_of_mem (b1 + 1) (19 - 0 - (b1 + 1)) b2 (by omega) (by omega) ?_
  obtain ⟨uc3, htryC2, _⟩ := tryAddBits_of_disjoint_nodup L2 uc2 (L1.reverse ++ (L0.reverse ++ seenC)) hmC2 hnd2
    (fun c hc hmem => by
      simp only [List.mem_append, List.mem_reverse] at hmem
      rcases hmem with h1 | h0 | hs
      · exact hdisj01_2 c (List.mem_append_right _ h1) c hc rfl
      · exact hdisj01_2 c (List.mem_append_left _ h0) c hc rfl
      · exact hC_disj c (List.mem_append_right (L0 ++ L1) hc) hs)
  change (match tryAddBits L2 uc2 with | none => false | some uc' => _) = true
  rw [htryC2]
  have hI2_nd : ([d19Nat (b2 - b1), d19Nat (b2 - b0)]).Nodup := (List.nodup_cons.mp hI_nodup).2
  have hI2_disj : ∀ c ∈ [d19Nat (b2 - b1), d19Nat (b2 - b0)], c ∉ [d19Nat (b1 - b0)].reverse ++ seenI := by
    intro c hc hmem
    simp only [List.reverse_singleton, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with rfl | hs
    · exact (List.nodup_cons.mp hI_nodup).1 hc
    · exact hI_disj c (List.mem_cons_of_mem _ hc) hs
  obtain ⟨ui2, htryI2, _⟩ := tryAddBits_of_disjoint_nodup [d19Nat (b2 - b1), d19Nat (b2 - b0)]
    ui1 ([d19Nat (b1 - b0)].reverse ++ seenI) hmI1 hI2_nd hI2_disj
  change (match tryAddBits [d19Nat (b2 - b1), d19Nat (b2 - b0)] ui1 with | none => false | some ui' => _) = true
  rw [htryI2]
  rfl

set_option maxHeartbeats 800000 in
/-- **Case 7a (`q = 8`):** `K_8` does not have the rainbow property. -/
theorem not_hasRainbowProperty_8 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 8)) := by
  apply no_rainbow_property_of_base (V := Fin 3 × ZMod 19) (C := blowup8Coloring) (by omega)
  · simp [Fintype.card_prod, ZMod.card]
  · decide
  · have hdiv : (Fintype.card (Fin 3 × ZMod 19) - 1) / Nat.choose 8 2 = 2 := by decide
    rw [hdiv]
    exact blowup8Coloring_isRegular
  · intro S hS
    by_contra hrb
    push Not at hrb
    -- Partition S by Fin 3 coordinate
    let P : Fin 3 → Finset (ZMod 19) := fun i => Finset.univ.filter (fun x => (i, x) ∈ S)
    have hmemP : ∀ i x, x ∈ P i ↔ (i, x) ∈ S := by intro i x; simp [P]
    have hsum_card : (P 0).card + (P 1).card + (P 2).card = 8 := by
      have htot : S.card = ∑ i : Fin 3, (P i).card := by
        have hbi : S = Finset.univ.biUnion (fun i : Fin 3 => (P i).image (fun x => (i, x))) := by
          ext ⟨i, x⟩
          constructor
          · intro h; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x, (hmemP i x).mpr h, rfl⟩⟩
          · intro h
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
            rcases Finset.mem_image.mp hj with ⟨y, hy, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (hmemP j y).mp hy
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro i _
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
          exact hij (Prod.mk.inj heq).1.symm
      rw [Fin.sum_univ_three] at htot
      omega
    -- Count internal edges (≤ 9) and cross edges (≤ 19)
    -- All internal unordered pairs inside S map injectively to Fin 9; all cross pairs map injectively to Fin 19!
    let E_all := S.powersetCard 2
    let E_in := E_all.filter (fun e => ∃ i : Fin 3, ∀ u ∈ e, u.1 = i)
    let E_out := E_all.filter (fun e => ¬ ∃ i : Fin 3, ∀ u ∈ e, u.1 = i)
    have hE_all_card : E_all.card = 28 := by rw [Finset.card_powersetCard, hS]; decide
    have hE_split : E_in.card + E_out.card = 28 := by
      rw [← Finset.card_union_of_disjoint, ← hE_all_card]
      · congr 1; ext e; simp only [E_in, E_out, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_filter]; intro e _ h1 h2; exact h2 h1
    have hE_in_eq : E_in.card = (P 0).card.choose 2 + (P 1).card.choose 2 + (P 2).card.choose 2 := by
      have hbi : E_in = Finset.univ.biUnion (fun i : Fin 3 =>
          ((P i).powersetCard 2).image (fun t => t.image (fun x => (i, x)))) := by
        ext e
        simp only [E_in, E_all, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨hesub, hecard⟩, i, hi⟩
          refine ⟨i, e.image Prod.snd, ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨⟨j, y⟩, hmem, rfl⟩
            have hj : j = i := hi (j, y) hmem
            subst hj; exact (hmemP j y).mpr (hesub hmem)
          · rw [Finset.card_image_of_injOn]
            · exact hecard
            · intro u hu v hv huv
              exact Prod.ext ((hi u hu).trans (hi v hv).symm) huv
          · ext ⟨j, y⟩
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨x, ⟨u, hu, rfl⟩, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              have hiu : (i, u.2) = u := Prod.ext (hi u hu).symm rfl
              rwa [hiu]
            · intro hmem
              refine ⟨y, ⟨(j, y), hmem, rfl⟩, ?_⟩
              exact Prod.ext (hi (j, y) hmem).symm rfl
        · rintro ⟨i, t, ⟨htsub, htcard⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, i, ?_⟩
          · intro u hu
            rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
            exact (hmemP i x).mp (htsub hx)
          · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), htcard]
          · intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; rfl
      rw [hbi, Finset.card_biUnion, Fin.sum_univ_three]
      · congr 1; congr 1
        · rw [Finset.card_image_of_injective, Finset.card_powersetCard]
          intro t₁ t₂ h; dsimp only at h
          ext x
          have hx : ((0 : Fin 3), x) ∈ t₁.image (fun y => ((0 : Fin 3), y)) ↔
              ((0 : Fin 3), x) ∈ t₂.image (fun y => ((0 : Fin 3), y)) := by rw [h]
          simpa using hx
        · rw [Finset.card_image_of_injective, Finset.card_powersetCard]
          intro t₁ t₂ h; dsimp only at h
          ext x
          have hx : ((1 : Fin 3), x) ∈ t₁.image (fun y => ((1 : Fin 3), y)) ↔
              ((1 : Fin 3), x) ∈ t₂.image (fun y => ((1 : Fin 3), y)) := by rw [h]
          simpa using hx
        · rw [Finset.card_image_of_injective, Finset.card_powersetCard]
          intro t₁ t₂ h; dsimp only at h
          ext x
          have hx : ((2 : Fin 3), x) ∈ t₁.image (fun y => ((2 : Fin 3), y)) ↔
              ((2 : Fin 3), x) ∈ t₂.image (fun y => ((2 : Fin 3), y)) := by rw [h]
          simpa using hx
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨t₁, ht1, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨t₂, ht2, heq⟩
        have hne : t₁.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht1).2]; omega)
        obtain ⟨x, hx⟩ := hne
        have hmem : (i, x) ∈ t₂.image (fun y => (j, y)) := by rw [heq]; exact Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨_, _, h'⟩
        exact hij (Prod.mk.inj h').1.symm
    -- Map each 2-element Finset e ∈ E_all to its unique color in Fin 28
    have edgeCol : ∀ e : Finset (Fin 3 × ZMod 19), e ∈ E_all →
        ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ e = {u, v} := by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
      exact ⟨u, by simp, v, by simp, huv, rfl⟩
    let colE : Finset (Fin 3 × ZMod 19) → Fin (Nat.choose 8 2) := fun e =>
      if h : e ∈ E_all then
        blowup8Coloring.col (edgeCol e h).choose (edgeCol e h).choose_spec.2.choose
      else ⟨0, by decide⟩
    have hcolE_spec : ∀ e (he : e ∈ E_all) u v, u ≠ v → e = {u, v} →
        colE e = blowup8Coloring.col u v := by
      intro e he u v huv heq
      dsimp only [colE]
      rw [dite_eq_left_of_eq_true (eq_true he)]
      set u' := (edgeCol e he).choose
      set v' := (edgeCol e he).choose_spec.2.choose
      change blowup8Coloring.col u' v' = blowup8Coloring.col u v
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
      · rw [hu', hv']; exact blowup8Coloring.symm v u huv.symm
      · exact absurd (hu'.trans hv'.symm) hspec.2.1
    have hcolE_inj : Set.InjOn colE (E_all : Set _) := by
      intro e₁ he₁ e₂ he₂ hceq
      obtain ⟨u₁, _, v₁, _, h1, heq1⟩ := edgeCol e₁ he₁
      obtain ⟨u₂, _, v₂, _, h2, heq2⟩ := edgeCol e₂ he₂
      have hu1S : u₁ ∈ S := (Finset.mem_powersetCard.mp he₁).1 (by rw [heq1]; simp)
      have hv1S : v₁ ∈ S := (Finset.mem_powersetCard.mp he₁).1 (by rw [heq1]; simp)
      have hu2S : u₂ ∈ S := (Finset.mem_powersetCard.mp he₂).1 (by rw [heq2]; simp)
      have hv2S : v₂ ∈ S := (Finset.mem_powersetCard.mp he₂).1 (by rw [heq2]; simp)
      rw [hcolE_spec e₁ he₁ u₁ v₁ h1 heq1, hcolE_spec e₂ he₂ u₂ v₂ h2 heq2] at hceq
      by_contra hne_e
      have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := by
        intro hs; apply hne_e; rw [heq1, heq2]
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      exact hrb u₁ hu1S v₁ hv1S u₂ hu2S v₂ hv2S h1 h2 hne_s hceq
    have hE_in_le9 : E_in.card ≤ 9 := by
      have hsub : E_in.image (fun e => (colE e).val) ⊆ Finset.range 9 := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
        have he_all : e ∈ E_all := (Finset.mem_filter.mp he).1
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨u, hu, v, hv, huv, heq⟩ := edgeCol e he_all
        rw [hcolE_spec e he_all u v huv heq]
        have hu1 : u.1 = i := hi u hu
        have hv1 : v.1 = i := hi v hv
        rw [Finset.mem_range]
        simp only [blowup8Coloring, hu1, hv1, ↓reduceIte]
        exact d19Nat_lt (u.2 - v.2)
      have hinj : Set.InjOn (fun e => (colE e).val) (E_in : Set _) := by
        intro e₁ h1 e₂ h2 hval
        exact hcolE_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (Fin.ext hval)
      calc E_in.card = (E_in.image (fun e => (colE e).val)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 9).card := Finset.card_le_card hsub
        _ = 9 := Finset.card_range 9
    have hE_out_le19 : E_out.card ≤ 19 := by
      have hsub : E_out.image (fun e => (colE e).val - 9) ⊆ Finset.range 19 := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
        rw [Finset.mem_range]
        have h28 : Nat.choose 8 2 = 28 := by decide
        have := (colE e).isLt; omega
      have hinj : Set.InjOn (fun e => (colE e).val - 9) (E_out : Set _) := by
        intro e₁ h1 e₂ h2 hval
        have hge : ∀ e ∈ E_out, 9 ≤ (colE e).val := by
          intro e he
          have he_all := (Finset.mem_filter.mp he).1
          have hnot := (Finset.mem_filter.mp he).2
          obtain ⟨u, hu, v, hv, huv, heq⟩ := edgeCol e he_all
          have hne1 : u.1 ≠ v.1 := by
            intro h12; apply hnot; refine ⟨u.1, fun w hw => ?_⟩
            rw [heq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · rfl
            · exact h12.symm
          rw [hcolE_spec e he_all u v huv heq]
          simp only [blowup8Coloring, hne1, ↓reduceIte]; omega
        have hge1 := hge e₁ h1; have hge2 := hge e₂ h2
        dsimp only at hval
        exact hcolE_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (Fin.ext (by omega))
      calc E_out.card = (E_out.image (fun e => (colE e).val - 9)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 19).card := Finset.card_le_card hsub
        _ = 19 := Finset.card_range 19
    have hE_in_eq9 : (P 0).card.choose 2 + (P 1).card.choose 2 + (P 2).card.choose 2 = 9 := by omega
    -- Extract permutation (i0, i1, i2) of Fin 3 with sizes (4, 3, 1)!
    have hperm : ∃ i0 i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
        (P i0).card = 4 ∧ (P i1).card = 3 ∧ (P i2).card = 1 := by
      rcases partition_8_three _ _ _ hsum_card hE_in_eq9 with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h2, h1⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h1, h0, h2⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h2, h0, h1⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h1, h2, h0⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h2, h1, h0⟩
    obtain ⟨i0, i1, i2, hi01, hi02, hi12, hc0, hc1, hc2⟩ := hperm
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc2
    have hz_mem : z ∈ P i2 := by rw [hz_eq]; simp
    -- P i0, P i1, P i2 are pairwise disjoint in ZMod 19!
    have hdisj_parts : ∀ j1 j2 j3 : Fin 3, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
        (P j3).Nonempty → Disjoint (P j1) (P j2) := by
      intro j1 j2 j3 h12 h13 h23 ⟨w, hw⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hrb (j1, x) ((hmemP j1 x).mp hx1) (j3, w) ((hmemP j3 w).mp hw)
        (j2, x) ((hmemP j2 x).mp hx2) (j3, w) ((hmemP j3 w).mp hw)
        (by simp [h13]) (by simp [h23])
        (by intro hs; rw [Sym2.eq_iff] at hs; rcases hs with ⟨h', _⟩ | ⟨h', _⟩
            · exact h12 (Prod.mk.inj h').1
            · exact h13 (Prod.mk.inj h').1)
        (by simp [blowup8Coloring, h13, h23])
    have hD01 : Disjoint (P i0) (P i1) := hdisj_parts i0 i1 i2 hi01 hi02 hi12 ⟨z, hz_mem⟩
    have hD02 : Disjoint (P i0) (P i2) := hdisj_parts i0 i2 i1 hi02 hi01 hi12.symm
      (Finset.card_pos.mp (by omega))
    have hD12 : Disjoint (P i1) (P i2) := hdisj_parts i1 i2 i0 hi12 hi01.symm hi02.symm
      (Finset.card_pos.mp (by omega))
    -- Pick a0 ∈ P i0; normalize via affine map f(x) = (a0 - z)⁻¹ * (x - z)!
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < (P i0).card)
    have ha0z : a0 - z ≠ 0 := sub_ne_zero.mpr (fun h => Finset.disjoint_left.mp hD02 ha0 (h ▸ hz_mem))
    let lam : ZMod 19 := (a0 - z)⁻¹
    have hlam : lam ≠ 0 := inv_ne_zero ha0z
    let aff : ZMod 19 → ZMod 19 := fun x => lam * (x - z)
    have haff_inj : Function.Injective aff := by
      intro x y hxy
      have := mul_left_cancel₀ hlam hxy
      linear_combination this
    let A := (P i0).image aff
    let B := (P i1).image aff
    have hA_card : A.card = 4 := by rw [Finset.card_image_of_injective _ haff_inj, hc0]
    have hB_card : B.card = 3 := by rw [Finset.card_image_of_injective _ haff_inj, hc1]
    have h1A : (1 : ZMod 19) ∈ A := Finset.mem_image.mpr ⟨a0, ha0, by simp [aff, lam, inv_mul_cancel₀ ha0z]⟩
    have h0_not_A : (0 : ZMod 19) ∉ A := by
      intro h0
      rcases Finset.mem_image.mp h0 with ⟨x, hx, hfx⟩
      have hxz : x = z := by
        have := mul_eq_zero.mp hfx
        rcases this with h' | h'
        · exact absurd h' hlam
        · linear_combination h'
      exact Finset.disjoint_left.mp hD02 hx (hxz ▸ hz_mem)
    have h0_not_B : (0 : ZMod 19) ∉ B := by
      intro h0
      rcases Finset.mem_image.mp h0 with ⟨x, hx, hfx⟩
      have hxz : x = z := by
        have := mul_eq_zero.mp hfx
        rcases this with h' | h'
        · exact absurd h' hlam
        · linear_combination h'
      exact Finset.disjoint_left.mp hD12 hx (hxz ▸ hz_mem)
    -- Extract sorted Nat values of A \ {1} (3 elems in 2..18) and B (3 elems in 1..18)
    have hA'_card : ((A.erase 1).image ZMod.val).card = 3 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective 19), Finset.card_erase_of_mem h1A, hA_card]
    have hB'_card : (B.image ZMod.val).card = 3 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective 19), hB_card]
    obtain ⟨a1, a2, a3, ha12, ha23, hA'_eq⟩ := finset_card_three_sorted _ hA'_card
    obtain ⟨b0, b1, b2, hb01, hb12, hB'_eq⟩ := finset_card_three_sorted _ hB'_card
    -- Helper: lift any u ∈ [1, a1, a2, a3] back to x ∈ P i0 with (aff x).val = u, and similarly for B
    have liftA : ∀ u, u ∈ ([1, a1, a2, a3] : List ℕ) → ∃ x ∈ P i0, (aff x).val = u := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨a0, ha0, by rw [show aff a0 = 1 by simp [aff, lam, inv_mul_cancel₀ ha0z]]; rfl⟩
      · have : u ∈ (A.erase 1).image ZMod.val := by rw [hA'_eq]; simp
        rcases Finset.mem_image.mp this with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_erase.mp hy).2 with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · have : u ∈ (A.erase 1).image ZMod.val := by rw [hA'_eq]; simp
        rcases Finset.mem_image.mp this with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_erase.mp hy).2 with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · have : u ∈ (A.erase 1).image ZMod.val := by rw [hA'_eq]; simp
        rcases Finset.mem_image.mp this with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_erase.mp hy).2 with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    have liftB : ∀ u, u ∈ ([b0, b1, b2] : List ℕ) → ∃ y ∈ P i1, (aff y).val = u := by
      intro u hu
      have : u ∈ B.image ZMod.val := by
        rw [hB'_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; simp [hu]
      rcases Finset.mem_image.mp this with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    -- Bounds on a1, a2, a3, b0, b1, b2
    have ha1_ge2 : 2 ≤ a1 := by
      have hm : a1 ∈ (A.erase 1).image ZMod.val := by rw [hA'_eq]; simp
      rcases Finset.mem_image.mp hm with ⟨w, hw, rfl⟩
      have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
      have hw0 : w ≠ 0 := fun h => h0_not_A (h ▸ (Finset.mem_erase.mp hw).2)
      have hv0 : w.val ≠ 0 := fun h => hw0 (ZMod.val_injective 19 (by rw [ZMod.val_zero]; exact h))
      have hv1 : w.val ≠ 1 := fun h => hw1 (ZMod.val_injective 19 (by rw [ZMod.val_one]; exact h))
      omega
    have ha3_lt : a3 < 19 := by
      obtain ⟨x, _, hx⟩ := liftA a3 (by simp)
      rw [← hx]; exact ZMod.val_lt _
    have hb0_ge1 : 1 ≤ b0 := by
      have hm : b0 ∈ B.image ZMod.val := by rw [hB'_eq]; simp
      rcases Finset.mem_image.mp hm with ⟨w, hw, rfl⟩
      have hw0 : w ≠ 0 := fun h => h0_not_B (h ▸ hw)
      have hv0 : w.val ≠ 0 := fun h => hw0 (ZMod.val_injective 19 (by rw [ZMod.val_zero]; exact h))
      omega
    have hb2_lt : b2 < 19 := by
      obtain ⟨y, _, hy⟩ := liftB b2 (by simp)
      rw [← hy]; exact ZMod.val_lt _
    -- Map the 19 cross colors and 9 internal colors back to original edges in S to prove Nodup!
    obtain ⟨xa1, hxa1, hval_a1⟩ := liftA a1 (by simp)
    obtain ⟨xa2, hxa2, hval_a2⟩ := liftA a2 (by simp)
    obtain ⟨xa3, hxa3, hval_a3⟩ := liftA a3 (by simp)
    obtain ⟨yb0, hyb0, hval_b0⟩ := liftB b0 (by simp)
    obtain ⟨yb1, hyb1, hval_b1⟩ := liftB b1 (by simp)
    obtain ⟨yb2, hyb2, hval_b2⟩ := liftB b2 (by simp)
    have hval_a0 : (aff a0).val = 1 := by
      rw [show aff a0 = 1 by simp [aff, lam, inv_mul_cancel₀ ha0z]]; rfl
    -- Helper: distinct cross edges in S have distinct affine sum values `(aff u + aff v).val`!
    have hcross_inj : ∀ (p₁ q₁ p₂ q₂ : Fin 3) (u₁ v₁ u₂ v₂ : ZMod 19),
        p₁ ≠ q₁ → p₂ ≠ q₂ →
        u₁ ∈ P p₁ → v₁ ∈ P q₁ → u₂ ∈ P p₂ → v₂ ∈ P q₂ →
        s((p₁, u₁), (q₁, v₁)) ≠ s((p₂, u₂), (q₂, v₂)) →
        (aff u₁ + aff v₁).val ≠ (aff u₂ + aff v₂).val := by
      intro p₁ q₁ p₂ q₂ u₁ v₁ u₂ v₂ hpq1 hpq2 hu1 hv1 hu2 hv2 hne_s hveq
      have hzeq : aff u₁ + aff v₁ = aff u₂ + aff v₂ := ZMod.val_injective 19 hveq
      have hsum : u₁ + v₁ = u₂ + v₂ := by
        have h1 : lam * ((u₁ + v₁) - (z + z)) = lam * ((u₂ + v₂) - (z + z)) := by
          simp only [aff] at hzeq; linear_combination hzeq
        have h2 := mul_left_cancel₀ hlam h1
        linear_combination h2
      exact hrb (p₁, u₁) ((hmemP p₁ u₁).mp hu1) (q₁, v₁) ((hmemP q₁ v₁).mp hv1)
        (p₂, u₂) ((hmemP p₂ u₂).mp hu2) (q₂, v₂) ((hmemP q₂ v₂).mp hv2)
        (by simp [hpq1]) (by simp [hpq2]) hne_s
        (by simp [blowup8Coloring, hpq1, hpq2, hsum])
    -- Helper: distinct internal edges in S have distinct `d19Nat (aff u - aff v).val`!
    have hint_inj : ∀ (p₁ p₂ : Fin 3) (u₁ v₁ u₂ v₂ : ZMod 19),
        u₁ ≠ v₁ → u₂ ≠ v₂ →
        u₁ ∈ P p₁ → v₁ ∈ P p₁ → u₂ ∈ P p₂ → v₂ ∈ P p₂ →
        s((p₁, u₁), (p₁, v₁)) ≠ s((p₂, u₂), (p₂, v₂)) →
        d19Nat (aff u₁ - aff v₁).val ≠ d19Nat (aff u₂ - aff v₂).val := by
      intro p₁ p₂ u₁ v₁ u₂ v₂ h1 h2 hu1 hv1 hu2 hv2 hne_s hdeq
      have hsub1 : aff u₁ - aff v₁ = lam * (u₁ - v₁) := by simp [aff]; ring
      have hsub2 : aff u₂ - aff v₂ = lam * (u₂ - v₂) := by simp [aff]; ring
      rw [hsub1, hsub2, d19Nat_mul_eq_iff lam (u₁ - v₁) (u₂ - v₂) hlam
        (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)] at hdeq
      exact hrb (p₁, u₁) ((hmemP p₁ u₁).mp hu1) (p₁, v₁) ((hmemP p₁ v₁).mp hv1)
        (p₂, u₂) ((hmemP p₂ u₂).mp hu2) (p₂, v₂) ((hmemP p₂ v₂).mp hv2)
        (by simp [h1]) (by simp [h2]) hne_s
        (by simp only [blowup8Coloring, ↓reduceIte]; ext; exact hdeq)
    -- Show the 19 cross-edge sums list is Nodup!
    have haff_z : aff z = 0 := by simp [aff]
    let crossEdges : List ((Fin 3 × ZMod 19) × (Fin 3 × ZMod 19)) :=
      [((i0, a0), (i2, z)), ((i0, xa1), (i2, z)), ((i0, xa2), (i2, z)), ((i0, xa3), (i2, z)),
       ((i1, yb0), (i2, z)), ((i1, yb0), (i0, a0)), ((i1, yb0), (i0, xa1)), ((i1, yb0), (i0, xa2)), ((i1, yb0), (i0, xa3)),
       ((i1, yb1), (i2, z)), ((i1, yb1), (i0, a0)), ((i1, yb1), (i0, xa1)), ((i1, yb1), (i0, xa2)), ((i1, yb1), (i0, xa3)),
       ((i1, yb2), (i2, z)), ((i1, yb2), (i0, a0)), ((i1, yb2), (i0, xa1)), ((i1, yb2), (i0, xa2)), ((i1, yb2), (i0, xa3))]
    have hval_add_mod : ∀ u v : ZMod 19, (u + v).val = (u.val + v.val) % 19 := fun u v => ZMod.val_add u v
    have hcross_vals : crossEdges.map (fun e => (aff e.1.2 + aff e.2.2).val) =
        [1, a1, a2, a3] ++
        ([b0, (b0+1)%19, (b0+a1)%19, (b0+a2)%19, (b0+a3)%19] ++
         [b1, (b1+1)%19, (b1+a1)%19, (b1+a2)%19, (b1+a3)%19] ++
         [b2, (b2+1)%19, (b2+a1)%19, (b2+a2)%19, (b2+a3)%19]) := by
      simp only [crossEdges, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        haff_z, add_zero]
      simp only [hval_add_mod, hval_a0, hval_a1, hval_a2, hval_a3, hval_b0, hval_b1, hval_b2]
    have hcross_nodup : (crossEdges.map (fun e => (aff e.1.2 + aff e.2.2).val)).Nodup := by
      -- Pairwise distinctness of the 19 Sym2 edges implies Nodup of their colors via hcross_inj!
      have hne_a01 : a0 ≠ xa1 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a02 : a0 ≠ xa2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a03 : a0 ≠ xa3 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a12 : xa1 ≠ xa2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a13 : xa1 ≠ xa3 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a23 : xa2 ≠ xa3 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_b01 : yb0 ≠ yb1 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_b02 : yb0 ≠ yb2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_b12 : yb1 ≠ yb2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      rw [List.nodup_map_iff_inj_on]
      · intro e₁ he₁ e₂ he₂ hceq
        by_contra hne
        -- Every entry in crossEdges is a valid cross edge in S, and distinct entries give distinct Sym2 edges
        have hvalid : ∀ e ∈ crossEdges, e.1.1 ≠ e.2.1 ∧ e.1.2 ∈ P e.1.1 ∧ e.2.2 ∈ P e.2.1 := by
          intro e he
          simp only [crossEdges, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨?_, ?_, ?_⟩ <;> first | exact hi02 | exact hi12 | exact hi01.symm | assumption
        obtain ⟨hp1, hu1, hv1⟩ := hvalid e₁ he₁
        obtain ⟨hp2, hu2, hv2⟩ := hvalid e₂ he₂
        have hne_sym : s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2) := by
          intro hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hne (Prod.ext h1' h2')
          · -- Every pair in crossEdges has rank3 e.2.1 < rank3 e.1.1 (i2 < i0 < i1)
            let rank3 : Fin 3 → ℕ := fun p => if p = i2 then 0 else if p = i0 then 1 else 2
            have hr_i2 : rank3 i2 = 0 := by simp [rank3]
            have hr_i0 : rank3 i0 = 1 := by simp [rank3, hi02]
            have hr_i1 : rank3 i1 = 2 := by simp [rank3, hi12, hi01.symm]
            have hdir : ∀ e ∈ crossEdges, rank3 e.2.1 < rank3 e.1.1 := by
              intro e he
              simp only [crossEdges, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                             rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hr_i0, hr_i1, hr_i2] <;> omega
            have hr1 := hdir e₁ he₁
            have hr2 := hdir e₂ he₂
            rw [h1', h2'] at hr1; omega
        exact hcross_inj e₁.1.1 e₁.2.1 e₂.1.1 e₂.2.1 e₁.1.2 e₁.2.2 e₂.1.2 e₂.2.2
          hp1 hp2 hu1 hv1 hu2 hv2 hne_sym hceq
      · -- crossEdges itself is Nodup via O(n) strictly increasing key
        let rank3 : Fin 3 → ℕ := fun p => if p = i2 then 0 else if p = i0 then 1 else 2
        let key : (Fin 3 × ZMod 19) × (Fin 3 × ZMod 19) → ℕ := fun e =>
          ((rank3 e.1.1 * 20 + (aff e.1.2).val) * 4 + rank3 e.2.1) * 20 + (aff e.2.2).val
        have hr_i2 : rank3 i2 = 0 := by simp [rank3]
        have hr_i0 : rank3 i0 = 1 := by simp [rank3, hi02]
        have hr_i1 : rank3 i1 = 2 := by simp [rank3, hi12, hi01.symm]
        have hval_z : (aff z).val = 0 := by rw [haff_z]; rfl
        refine nodup_of_map_strictlyInc key crossEdges ?_
        simp only [crossEdges, List.map_cons, List.map_nil, key, hr_i0, hr_i1, hr_i2,
          hval_z, hval_a0, hval_a1, hval_a2, hval_a3, hval_b0, hval_b1, hval_b2, isStrictlyInc]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                by omega, by omega, trivial⟩
    rw [hcross_vals] at hcross_nodup
    -- Similarly, show the 9 internal colors list is Nodup!
    have hd19_sub : ∀ u v : ZMod 19, v.val < u.val → d19Nat (u - v).val = d19Nat (u.val - v.val) := by
      intro u v hlt
      have h1 : (u - v).val = u.val - v.val := by
        have hv : ((u.val - v.val : ℕ) : ZMod 19) = u - v := by
          rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [← hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt u; omega)]
      rw [h1]
    let intEdges : List ((Fin 3 × ZMod 19) × (Fin 3 × ZMod 19)) :=
      [((i0, xa1), (i0, a0)), ((i0, xa2), (i0, a0)), ((i0, xa2), (i0, xa1)),
       ((i0, xa3), (i0, a0)), ((i0, xa3), (i0, xa1)), ((i0, xa3), (i0, xa2)),
       ((i1, yb1), (i1, yb0)), ((i1, yb2), (i1, yb1)), ((i1, yb2), (i1, yb0))]
    have hint_vals : intEdges.map (fun e => d19Nat (aff e.1.2 - aff e.2.2).val) =
        [d19Nat (a1 - 1), d19Nat (a2 - 1), d19Nat (a2 - a1),
         d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2),
         d19Nat (b1 - b0), d19Nat (b2 - b1), d19Nat (b2 - b0)] := by
      simp only [intEdges, List.map_cons, List.map_nil]
      rw [hd19_sub _ _ (by omega), hd19_sub _ _ (by omega), hd19_sub _ _ (by omega),
          hd19_sub _ _ (by omega), hd19_sub _ _ (by omega), hd19_sub _ _ (by omega),
          hd19_sub _ _ (by omega), hd19_sub _ _ (by omega), hd19_sub _ _ (by omega)]
      simp only [hval_a0, hval_a1, hval_a2, hval_a3, hval_b0, hval_b1, hval_b2]
    have hint_nodup : (intEdges.map (fun e => d19Nat (aff e.1.2 - aff e.2.2).val)).Nodup := by
      have hne_a01 : a0 ≠ xa1 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a02 : a0 ≠ xa2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a03 : a0 ≠ xa3 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a12 : xa1 ≠ xa2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a13 : xa1 ≠ xa3 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_a23 : xa2 ≠ xa3 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_b01 : yb0 ≠ yb1 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_b02 : yb0 ≠ yb2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      have hne_b12 : yb1 ≠ yb2 := fun h => by have := congrArg (fun t => (aff t).val) h; omega
      rw [List.nodup_map_iff_inj_on]
      · intro e₁ he₁ e₂ he₂ hceq
        by_contra hne
        have hvalid : ∀ e ∈ intEdges, e.1.1 = e.2.1 ∧ (aff e.2.2).val < (aff e.1.2).val ∧
            e.1.2 ∈ P e.1.1 ∧ e.2.2 ∈ P e.1.1 := by
          intro e he
          simp only [intEdges, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨rfl, by simp only [hval_a0, hval_a1, hval_a2, hval_a3, hval_b0, hval_b1, hval_b2]; omega, ?_, ?_⟩ <;> assumption
        obtain ⟨hp1, hlt1, hu1, hv1⟩ := hvalid e₁ he₁
        obtain ⟨hp2, hlt2, hu2, hv2⟩ := hvalid e₂ he₂
        have hu1v1 : e₁.1.2 ≠ e₁.2.2 := fun h => by rw [h] at hlt1; omega
        have hu2v2 : e₂.1.2 ≠ e₂.2.2 := fun h => by rw [h] at hlt2; omega
        have hne_sym : s((e₁.1.1, e₁.1.2), (e₁.1.1, e₁.2.2)) ≠ s((e₂.1.1, e₂.1.2), (e₂.1.1, e₂.2.2)) := by
          intro hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hne (Prod.ext (Prod.ext (Prod.mk.inj h1').1 (Prod.mk.inj h1').2)
              (Prod.ext (hp1.symm.trans ((Prod.mk.inj h2').1.trans hp2)) (Prod.mk.inj h2').2))
          · have h1'' := (Prod.mk.inj h1').2
            have h2'' := (Prod.mk.inj h2').2
            rw [h1'', h2''] at hlt1; omega
        exact hint_inj e₁.1.1 e₂.1.1 e₁.1.2 e₁.2.2 e₂.1.2 e₂.2.2 hu1v1 hu2v2 hu1 hv1 hu2 hv2 hne_sym hceq
      · -- intEdges itself is Nodup via O(n) strictly increasing key
        let key : (Fin 3 × ZMod 19) × (Fin 3 × ZMod 19) → ℕ := fun e =>
          if e.1.1 = i0 then (aff e.1.2).val * 20 + (aff e.2.2).val
          else 400 + (aff e.1.2).val * 20 + (20 - (aff e.2.2).val)
        refine nodup_of_map_strictlyInc key intEdges ?_
        simp only [intEdges, List.map_cons, List.map_nil, key, hi01.symm, ↓reduceIte,
          hval_a0, hval_a1, hval_a2, hval_a3, hval_b0, hval_b1, hval_b2, isStrictlyInc]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
    rw [hint_vals] at hint_nodup
    -- Now walk `searchQ8` along (a1, a2, a3, b0, b1, b2) to get `searchQ8 = true`, contradicting `searchQ8_eq_false`!
    have htrue : searchQ8 = true := by
      have hC_A := (List.nodup_append.mp hcross_nodup).1
      have hC_B := (List.nodup_append.mp hcross_nodup).2.1
      have hC_AB := (List.nodup_append.mp hcross_nodup).2.2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_or, not_false_eq_true] at hC_A
      simp only [searchQ8]
      refine searchLoop_true_of_mem 2 15 a1 ha1_ge2 (by omega) ?_
      have hm0 : MaskEq (pow2Small 1) [1] := by
        simpa using (maskEq_add maskEq_zero (c := 1) (by simp)).2
      obtain ⟨uc1, htryA1, hmC1⟩ := tryAddBits_of_disjoint_nodup [a1] (pow2Small 1) [1] hm0
        (List.nodup_singleton _) (by intro c hc h1; simp at hc h1; exact hC_A.1.1 (hc ▸ h1).symm)
      rw [htryA1]
      refine searchLoop_true_of_mem (a1 + 1) (18 - (a1 + 1)) a2 (by omega) (by omega) ?_
      obtain ⟨uc2, htryA2, hmC2⟩ := tryAddBits_of_disjoint_nodup [a2] uc1 ([a1].reverse ++ [1]) hmC1
        (List.nodup_singleton _) (by
          intro c hc hmem; simp at hc hmem; subst hc
          rcases hmem with rfl | rfl
          · exact hC_A.2.1.1 rfl
          · exact hC_A.1.2.1 rfl)
      rw [htryA2]
      have hmI1 : MaskEq (pow2Small (d19Nat (a1 - 1))) [d19Nat (a1 - 1)] := by
        simpa using (maskEq_add maskEq_zero (c := d19Nat (a1 - 1)) (by simp)).2
      have hI_split1 : ([d19Nat (a2 - 1), d19Nat (a2 - a1)]).Nodup ∧
          ∀ c ∈ [d19Nat (a2 - 1), d19Nat (a2 - a1)], c ∉ [d19Nat (a1 - 1)] := by
        have hI_raw : ([d19Nat (a1 - 1)] ++ [d19Nat (a2 - 1), d19Nat (a2 - a1)] ++
            [d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2),
             d19Nat (b1 - b0), d19Nat (b2 - b1), d19Nat (b2 - b0)]).Nodup := hint_nodup
        have h12 := (List.nodup_append.mp hI_raw).1
        rcases List.nodup_append.mp h12 with ⟨_, hnd2, hdisj⟩
        exact ⟨hnd2, fun c hc h1 => hdisj c h1 c hc rfl⟩
      obtain ⟨ui2, htryIA2, hmI2⟩ := tryAddBits_of_disjoint_nodup [d19Nat (a2 - 1), d19Nat (a2 - a1)]
        (pow2Small (d19Nat (a1 - 1))) [d19Nat (a1 - 1)] hmI1 hI_split1.1 hI_split1.2
      rw [htryIA2]
      refine searchLoop_true_of_mem (a2 + 1) (19 - (a2 + 1)) a3 (by omega) (by omega) ?_
      obtain ⟨uc3, htryA3, hmC3⟩ := tryAddBits_of_disjoint_nodup [a3] uc2 ([a2].reverse ++ ([a1].reverse ++ [1])) hmC2
        (List.nodup_singleton _) (by
          intro c hc hmem; simp at hc hmem; subst hc
          rcases hmem with rfl | rfl | rfl
          · exact hC_A.2.2 rfl
          · exact hC_A.2.1.2 rfl
          · exact hC_A.1.2.2 rfl)
      rw [htryA3]
      have hI_split2 : ([d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)]).Nodup ∧
          ∀ c ∈ [d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)],
            c ∉ [d19Nat (a2 - 1), d19Nat (a2 - a1)].reverse ++ [d19Nat (a1 - 1)] := by
        have hI_raw : ([d19Nat (a1 - 1), d19Nat (a2 - 1), d19Nat (a2 - a1)] ++
            [d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)] ++
            [d19Nat (b1 - b0), d19Nat (b2 - b1), d19Nat (b2 - b0)]).Nodup := hint_nodup
        have h123 := (List.nodup_append.mp hI_raw).1
        rcases List.nodup_append.mp h123 with ⟨_, hnd3, hdisj⟩
        refine ⟨hnd3, fun c hc hmem => ?_⟩
        have hc12 : c ∈ [d19Nat (a1 - 1), d19Nat (a2 - 1), d19Nat (a2 - a1)] := by
          simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
          rcases hmem with (h | h) | h <;> simp [h]
        exact hdisj c hc12 c hc rfl
      obtain ⟨ui3, htryIA3, hmI3⟩ := tryAddBits_of_disjoint_nodup
        [d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)]
        ui2 ([d19Nat (a2 - 1), d19Nat (a2 - a1)].reverse ++ [d19Nat (a1 - 1)]) hmI2 hI_split2.1 hI_split2.2
      rw [htryIA3]
      refine searchQ8B_true_of_valid hb0_ge1 hb01 hb12 hb2_lt hmC3 hmI3 hC_B ?_ ?_ ?_
      · intro c hc hmem
        simp only [List.reverse_singleton, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h | h | h <;> exact hC_AB c (by simp [h]) c hc rfl
      · have hI_split_all : ([d19Nat (a1 - 1), d19Nat (a2 - 1), d19Nat (a2 - a1),
            d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)] ++
            [d19Nat (b1 - b0), d19Nat (b2 - b1), d19Nat (b2 - b0)]).Nodup := hint_nodup
        exact (List.nodup_append.mp hI_split_all).2.1
      · intro c hc hmem
        have hI_split_all : ([d19Nat (a1 - 1), d19Nat (a2 - 1), d19Nat (a2 - a1),
            d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)] ++
            [d19Nat (b1 - b0), d19Nat (b2 - b1), d19Nat (b2 - b0)]).Nodup := hint_nodup
        have hI_AB := (List.nodup_append.mp hI_split_all).2.2
        have hcA : c ∈ [d19Nat (a1 - 1), d19Nat (a2 - 1), d19Nat (a2 - a1),
            d19Nat (a3 - 1), d19Nat (a3 - a1), d19Nat (a3 - a2)] := by
          simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
          rcases hmem with (rfl | rfl | rfl) | (rfl | rfl) | rfl <;> simp
        exact hI_AB c hcA c hc rfl
    rw [searchQ8_eq_false] at htrue
    exact Bool.false_ne_true htrue

/-! ## Case 7b: `q = 9` on `Fin 7 × ZMod 31` (`K_{217}`) -/

lemma coset31_lt (z : ZMod 31) : coset31 z.val < 5 := by
  revert z; decide

lemma coset31_mul (a b : ZMod 31) (ha : a ≠ 0) (hb : b ≠ 0) :
    coset31 (a * b).val = (coset31 a.val + coset31 b.val) % 5 := by
  revert a b; decide

lemma coset31_neg (z : ZMod 31) : coset31 (-z).val = coset31 z.val := by
  revert z; decide

lemma coset31_mul_eq_iff (lam x y : ZMod 31) (hlam : lam ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    coset31 (lam * x).val = coset31 (lam * y).val ↔ coset31 x.val = coset31 y.val := by
  rw [coset31_mul lam x hlam hx, coset31_mul lam y hlam hy]
  have hxlt := coset31_lt x
  have hylt := coset31_lt y
  omega

lemma coset31_card_fiber (i : Fin 5) :
    (Finset.univ.filter fun z : ZMod 31 => z ≠ 0 ∧ coset31 z.val = i.val).card = 6 := by
  revert i; decide

/-- Balanced 36-coloring of `K_{217}` on `Fin 7 × ZMod 31`. -/
def blowup9Coloring : SymColoring (Fin 7 × ZMod 31) (Nat.choose 9 2) where
  col u v :=
    if u.1 = v.1 then ⟨coset31 (u.2 - v.2).val, by
      have h1 := coset31_lt (u.2 - v.2)
      have h2 : Nat.choose 9 2 = 36 := by decide
      omega⟩
    else ⟨5 + (u.2 + v.2).val, by
      have h1 := ZMod.val_lt (u.2 + v.2)
      have h2 : Nat.choose 9 2 = 36 := by decide
      omega⟩
  symm u v _ := by
    by_cases h : u.1 = v.1
    · rw [if_pos h, if_pos h.symm]
      ext; dsimp only
      have hneg : v.2 - u.2 = -(u.2 - v.2) := by ring
      rw [hneg, coset31_neg]
    · have h' : v.1 ≠ u.1 := Ne.symm h
      rw [if_neg h, if_neg h']
      ext; dsimp only; rw [add_comm u.2 v.2]

lemma blowup9Coloring_isRegular : blowup9Coloring.IsRegular 6 := by
  intro i ⟨p, x⟩
  have hch9 : Nat.choose 9 2 = 36 := by decide
  by_cases hi : i.val < 5
  · have hbij : (Finset.univ.filter fun u : Fin 7 × ZMod 31 =>
        u ≠ (p, x) ∧ blowup9Coloring.col (p, x) u = i).card =
        (Finset.univ.filter fun z : ZMod 31 => z ≠ 0 ∧ coset31 z.val = i.val).card := by
      refine Finset.card_bij (fun u _ => x - u.2) ?_ ?_ ?_
      · rintro ⟨q, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup9Coloring] at hu ⊢
        rcases hu with ⟨hne, hcol⟩
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte] at hcol
          exact ⟨sub_ne_zero.mpr (fun h => hne (Prod.ext rfl h.symm)), congrArg Fin.val hcol⟩
        · simp only [hpq, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol; dsimp at hv; omega
      · rintro ⟨q₁, y₁⟩ h1 ⟨q₂, y₂⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup9Coloring] at h1 h2
        have hq1 : p = q₁ := by
          by_contra hne; simp only [hne, ↓reduceIte] at h1
          have hv := congrArg Fin.val h1.2; dsimp at hv; omega
        have hq2 : p = q₂ := by
          by_contra hne; simp only [hne, ↓reduceIte] at h2
          have hv := congrArg Fin.val h2.2; dsimp at hv; omega
        exact Prod.ext (hq1.symm.trans hq2) (by linear_combination -heq)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨(p, x - z), ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup9Coloring, ↓reduceIte]
        refine ⟨fun h => hz.1 (by have := (Prod.mk.inj h).2; linear_combination -this), ?_⟩
        ext; simpa [sub_sub_cancel] using hz.2
    rw [hbij]
    exact coset31_card_fiber ⟨i.val, hi⟩
  · let c : ZMod 31 := ((i.val - 5 : ℕ) : ZMod 31)
    have hc_val : c.val = i.val - 5 := by
      simp only [c, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    have hbij : (Finset.univ.filter fun u : Fin 7 × ZMod 31 =>
        u ≠ (p, x) ∧ blowup9Coloring.col (p, x) u = i).card =
        ((Finset.univ : Finset (Fin 7)).erase p).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · rintro ⟨q, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup9Coloring] at hu
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ q⟩
        intro hqp; subst hqp; simp only [↓reduceIte] at hu
        have hv := congrArg Fin.val hu.2; have := coset31_lt (x - y); dsimp at hv; omega
      · rintro ⟨q₁, y₁⟩ h1 ⟨q₂, y₂⟩ h2 hq
        dsimp at hq; subst hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup9Coloring] at h1 h2
        have hpq : p ≠ q₁ := by
          intro h'; subst h'; simp only [↓reduceIte] at h1
          have hv := congrArg Fin.val h1.2; have := coset31_lt (x - y₁); dsimp at hv; omega
        simp only [hpq, ↓reduceIte] at h1 h2
        have hv1 : (x + y₁).val = (x + y₂).val := by
          have := congrArg Fin.val (h1.2.trans h2.2.symm); dsimp at this; omega
        exact Prod.ext rfl (by linear_combination ZMod.val_injective 31 hv1)
      · intro q hq
        rw [Finset.mem_erase] at hq
        have hpq : p ≠ q := Ne.symm hq.1
        refine ⟨(q, c - x), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowup9Coloring, if_neg hpq]
        refine ⟨fun h => hpq (Prod.mk.inj h).1.symm, ?_⟩
        ext; dsimp; rw [add_sub_cancel, hc_val]; omega
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]

/-! ### Soundness helpers for `searchQ9For` -/

lemma filterCandsQ9_spec (a b c m3 : ℕ) :
    ∀ (xs : List ℕ) (x m : ℕ),
      x ∈ xs → tryAddBits [x, (x + 1) % 31, (x + a) % 31, (x + b) % 31, (x + c) % 31] m3 = some m →
      (x, m) ∈ filterCandsQ9 a b c m3 xs
  | [], _, _, hx, _ => by simp at hx
  | y :: ys, x, m, hx, htry => by
    simp only [filterCandsQ9]
    rw [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · rw [htry]; simp
    · cases hy : tryAddBits [y, (y + 1) % 31, (y + a) % 31, (y + b) % 31, (y + c) % 31] m3 with
      | none => exact filterCandsQ9_spec a b c m3 ys x m hmem htry
      | some my => exact List.mem_cons_of_mem _ (filterCandsQ9_spec a b c m3 ys x m hmem htry)

lemma filterCandsQ9_fst_sublist (a b c m3 : ℕ) :
    ∀ (xs : List ℕ), ((filterCandsQ9 a b c m3 xs).map Prod.fst).Sublist xs
  | [] => List.Sublist.slnil
  | y :: ys => by
    simp only [filterCandsQ9]
    cases tryAddBits [y, (y + 1) % 31, (y + a) % 31, (y + b) % 31, (y + c) % 31] m3 with
    | none => exact List.Sublist.cons y (filterCandsQ9_fst_sublist a b c m3 ys)
    | some _ => exact List.Sublist.cons₂ y (filterCandsQ9_fst_sublist a b c m3 ys)

lemma filterCandsQ9_order (a b c m3 : ℕ) :
    ∀ (xs : List ℕ), xs.Pairwise (· < ·) →
      ∀ x₁ m₁ x₂ m₂, (x₁, m₁) ∈ filterCandsQ9 a b c m3 xs →
        (x₂, m₂) ∈ filterCandsQ9 a b c m3 xs → x₁ < x₂ →
        ∃ pre suf, filterCandsQ9 a b c m3 xs = pre ++ (x₁, m₁) :: suf ∧ (x₂, m₂) ∈ suf := by
  intro xs hpw x₁ m₁ x₂ m₂ h1 h2 hlt
  have hsub := filterCandsQ9_fst_sublist a b c m3 xs
  have hpw_f : ((filterCandsQ9 a b c m3 xs).map Prod.fst).Pairwise (· < ·) := hpw.sublist hsub
  -- Any Pairwise (<) list containing (x₁, m₁) and (x₂, m₂) with x₁ < x₂ has (x₂, m₂) strictly after (x₁, m₁)
  have hgen : ∀ (L : List (ℕ × ℕ)), (L.map Prod.fst).Pairwise (· < ·) →
      (x₁, m₁) ∈ L → (x₂, m₂) ∈ L → x₁ < x₂ →
      ∃ pre suf, L = pre ++ (x₁, m₁) :: suf ∧ (x₂, m₂) ∈ suf := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons hd tl ih =>
      intro hpwL h1L h2L hlt'
      rw [List.map_cons, List.pairwise_cons] at hpwL
      rw [List.mem_cons] at h1L h2L
      rcases h1L with rfl | h1tl
      · rcases h2L with heq | h2tl
        · have : x₁ = x₂ := congrArg Prod.fst heq.symm; omega
        · exact ⟨[], tl, rfl, h2tl⟩
      · rcases h2L with rfl | h2tl
        · have hgt : x₂ < x₁ := hpwL.1 x₁ (List.mem_map_of_mem h1tl)
          omega
        · obtain ⟨pre, suf, heq, hm⟩ := ih hpwL.2 h1tl h2tl hlt'
          exact ⟨hd :: pre, suf, by simp [heq], hm⟩
  exact hgen _ hpw_f h1 h2 hlt

lemma filterQCandsQ9_spec (a b c p1 p2 m5 : ℕ) :
    ∀ (qs : List (ℕ × ℕ)) (q mq : ℕ),
      (∃ m0, (q, m0) ∈ qs) → q ≠ p2 →
      tryAddBits [q, (q + 1) % 31, (q + a) % 31, (q + b) % 31, (q + c) % 31,
          (q + p1) % 31, (q + p2) % 31] m5 = some mq →
      (q, mq) ∈ filterQCandsQ9 a b c p1 p2 m5 qs
  | [], _, _, ⟨_, h⟩, _, _ => by simp at h
  | (r, mr) :: rest, q, mq, ⟨m0, hmem⟩, hne, htry => by
    simp only [filterQCandsQ9]
    rw [List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · have hrq : r = q := congrArg Prod.fst heq.symm
      subst hrq
      have hbeq : (r == p2) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, htry, List.mem_cons, true_or]
    · split_ifs
      · exact filterQCandsQ9_spec a b c p1 p2 m5 rest q mq ⟨m0, hrest⟩ hne htry
      · cases tryAddBits [r, (r + 1) % 31, (r + a) % 31, (r + b) % 31, (r + c) % 31,
            (r + p1) % 31, (r + p2) % 31] m5 with
        | none => exact filterQCandsQ9_spec a b c p1 p2 m5 rest q mq ⟨m0, hrest⟩ hne htry
        | some _ => exact List.mem_cons_of_mem _ (filterQCandsQ9_spec a b c p1 p2 m5 rest q mq ⟨m0, hrest⟩ hne htry)

lemma filterQCandsQ9_fst_sublist (a b c p1 p2 m5 : ℕ) :
    ∀ (qs : List (ℕ × ℕ)), ((filterQCandsQ9 a b c p1 p2 m5 qs).map Prod.fst).Sublist (qs.map Prod.fst)
  | [] => List.Sublist.slnil
  | (r, _) :: rest => by
    simp only [filterQCandsQ9, List.map_cons]
    split_ifs
    · exact List.Sublist.cons r (filterQCandsQ9_fst_sublist a b c p1 p2 m5 rest)
    · cases tryAddBits [r, (r + 1) % 31, (r + a) % 31, (r + b) % 31, (r + c) % 31,
          (r + p1) % 31, (r + p2) % 31] m5 with
      | none => exact List.Sublist.cons r (filterQCandsQ9_fst_sublist a b c p1 p2 m5 rest)
      | some _ => exact List.Sublist.cons₂ r (filterQCandsQ9_fst_sublist a b c p1 p2 m5 rest)

lemma checkQ2List_true (a b c p1 p2 q1 cab cac cbc cp m6 : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (q2 m0 m7 : ℕ),
      (q2, m0) ∈ L →
      coset31 (q2 - q1) ≠ cab → coset31 (q2 - q1) ≠ cac →
      coset31 (q2 - q1) ≠ cbc → coset31 (q2 - q1) ≠ cp →
      tryAddBits [q2, (q2 + 1) % 31, (q2 + a) % 31, (q2 + b) % 31, (q2 + c) % 31,
          (q2 + p1) % 31, (q2 + p2) % 31] m6 = some m7 →
      checkQ2List a b c p1 p2 q1 cab cac cbc cp m6 L = true
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | (r, mr) :: rest, q2, m0, m7, hmem, h1, h2, h3, h4, htry => by
    simp only [checkQ2List]
    rw [List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
      have hcond : (coset31 (r - q1) != cab && coset31 (r - q1) != cac &&
          coset31 (r - q1) != cbc && coset31 (r - q1) != cp) = true := by
        simp [bne_iff_ne, h1, h2, h3, h4]
      rw [if_pos hcond, htry]
    · split_ifs
      · cases tryAddBits [r, (r + 1) % 31, (r + a) % 31, (r + b) % 31, (r + c) % 31,
            (r + p1) % 31, (r + p2) % 31] m6 with
        | some _ => rfl
        | none => exact checkQ2List_true a b c p1 p2 q1 cab cac cbc cp m6 rest q2 m0 m7 hrest h1 h2 h3 h4 htry
      · exact checkQ2List_true a b c p1 p2 q1 cab cac cbc cp m6 rest q2 m0 m7 hrest h1 h2 h3 h4 htry

lemma checkQ1List_true (a b c p1 p2 cab cac cbc cp : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (pre suf : List (ℕ × ℕ)) (q1 m6 : ℕ),
      L = pre ++ (q1, m6) :: suf →
      checkQ2List a b c p1 p2 q1 cab cac cbc cp m6 suf = true →
      checkQ1List a b c p1 p2 cab cac cbc cp L = true
  | _, [], suf, q1, m6, rfl, hq2 => by simp [checkQ1List, hq2]
  | _, (r, mr) :: pre', suf, q1, m6, rfl, hq2 => by
    simp only [List.cons_append, checkQ1List]
    split_ifs
    · rfl
    · exact checkQ1List_true a b c p1 p2 cab cac cbc cp _ pre' suf q1 m6 rfl hq2

lemma checkP2List_true (a b c p1 cab cac cbc : ℕ) (remAll : List (ℕ × ℕ)) :
    ∀ (L : List (ℕ × ℕ)) (p2 m5 : ℕ),
      (p2, m5) ∈ L →
      coset31 (p2 - p1) ≠ cab → coset31 (p2 - p1) ≠ cac → coset31 (p2 - p1) ≠ cbc →
      (let qcands := filterQCandsQ9 a b c p1 p2 m5 remAll
       2 ≤ qcands.length ∧ checkQ1List a b c p1 p2 cab cac cbc (coset31 (p2 - p1)) qcands = true) →
      checkP2List a b c p1 cab cac cbc remAll L = true
  | [], _, _, h, _, _, _, _ => by simp at h
  | (r, mr) :: rest, p2, m5, hmem, h1, h2, h3, ⟨hlen, hq1⟩ => by
    simp only [checkP2List]
    rw [List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
      have hcond : (coset31 (r - p1) != cab && coset31 (r - p1) != cac && coset31 (r - p1) != cbc) = true := by
        simp [bne_iff_ne, h1, h2, h3]
      have hnotlt : ¬ (filterQCandsQ9 a b c p1 r mr remAll).length < 2 := by omega
      simp [hcond, hnotlt, hq1]
    · split_ifs <;>
        (first | rfl | exact checkP2List_true a b c p1 cab cac cbc remAll rest p2 m5 hrest h1 h2 h3 ⟨hlen, hq1⟩)

lemma checkP1List_true (a b c cab cac cbc : ℕ) :
    ∀ (L pre suf : List (ℕ × ℕ)) (p1 m4 : ℕ),
      L = pre ++ (p1, m4) :: suf →
      (let rem := filterCandsQ9 a b c m4 (suf.map Prod.fst)
       3 ≤ rem.length ∧ checkP2List a b c p1 cab cac cbc rem rem = true) →
      checkP1List a b c cab cac cbc L = true
  | _, [], suf, p1, m4, rfl, ⟨hlen, hp2⟩ => by
    have hnotlt : ¬ (filterCandsQ9 a b c m4 (suf.map Prod.fst)).length < 3 := by omega
    simp [checkP1List, hnotlt, hp2]
  | _, (r, mr) :: pre', suf, p1, m4, rfl, ⟨hlen, hp2⟩ => by
    simp only [List.cons_append, checkP1List]
    split_ifs <;>
      (first | rfl | exact checkP1List_true a b c cab cac cbc _ pre' suf p1 m4 rfl ⟨hlen, hp2⟩)

/-- Partition of 9 across 7 parts with `∑ a_i.choose 2 = 5` must have 5 distinct parts of sizes `(3, 2, 2, 1, 1)`. -/
lemma partition_9_seven (f : Fin 7 → ℕ) (hsum : ∑ i : Fin 7, f i = 9)
    (hedges : ∑ i : Fin 7, (f i).choose 2 = 5) :
    ∃ i0 i1 i2 i3 i4 : Fin 7,
      [i0, i1, i2, i3, i4].Nodup ∧
      f i0 = 3 ∧ f i1 = 2 ∧ f i2 = 2 ∧ f i3 = 1 ∧ f i4 = 1 := by
  -- Every f i ≤ 3 (since 4.choose 2 = 6 > 5)
  have hle3 : ∀ i : Fin 7, f i ≤ 3 := by
    intro i
    have hle : (f i).choose 2 ≤ 5 := by
      calc (f i).choose 2 ≤ ∑ j : Fin 7, (f j).choose 2 :=
            Finset.single_le_sum (f := fun j => (f j).choose 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = 5 := hedges
    by_contra hgt
    have hge4 : 4 ≤ f i := by omega
    have : 6 ≤ (f i).choose 2 :=
      le_trans (by decide : 6 ≤ Nat.choose 4 2) (Nat.choose_le_choose 2 hge4)
    omega
  let S3 := Finset.univ.filter (fun i : Fin 7 => f i = 3)
  let S2 := Finset.univ.filter (fun i : Fin 7 => f i = 2)
  let S1 := Finset.univ.filter (fun i : Fin 7 => f i = 1)
  have hsum_eq : 3 * S3.card + 2 * S2.card + S1.card = 9 := by
    have hpart : ∑ i : Fin 7, f i =
        (∑ i ∈ S3, f i) + (∑ i ∈ S2, f i) + (∑ i ∈ S1, f i) := by
      have hunion : Finset.univ = (S3 ∪ S2 ∪ S1) ∪ (Finset.univ.filter fun i : Fin 7 => f i = 0) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S3, S2, S1]
        have := hle3 i; omega
      have h0sum : ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => f i = 0), f i = 0 := by
        apply Finset.sum_eq_zero; intro i hi; exact (Finset.mem_filter.mp hi).2
      rw [hunion, Finset.sum_union, h0sum, add_zero, Finset.sum_union, Finset.sum_union]
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S3, S2, S1, Finset.mem_union, Finset.mem_filter] at hi1 hi2; omega
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S3, S2, S1, Finset.mem_union, Finset.mem_filter] at hi1 hi2; omega
    have h3 : ∑ i ∈ S3, f i = 3 * S3.card := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ i ∈ S2, f i = 2 * S2.card := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have h1 : ∑ i ∈ S1, f i = S1.card := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hedges_eq : 3 * S3.card + S2.card = 5 := by
    have hpart : ∑ i : Fin 7, (f i).choose 2 =
        (∑ i ∈ S3, (f i).choose 2) + (∑ i ∈ S2, (f i).choose 2) := by
      have hunion : Finset.univ = (S3 ∪ S2) ∪ (Finset.univ.filter fun i : Fin 7 => f i ≤ 1) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S3, S2]
        have := hle3 i; omega
      have h0sum : ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => f i ≤ 1), (f i).choose 2 = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hle := (Finset.mem_filter.mp hi).2
        interval_cases (f i) <;> rfl
      rw [hunion, Finset.sum_union, h0sum, add_zero, Finset.sum_union]
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S3, S2, Finset.mem_union, Finset.mem_filter] at hi1 hi2; omega
    have h3 : ∑ i ∈ S3, (f i).choose 2 = 3 * S3.card := by
      rw [Finset.sum_congr rfl (fun i hi => show (f i).choose 2 = 3 by rw [(Finset.mem_filter.mp hi).2]; decide),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ i ∈ S2, (f i).choose 2 = S2.card := by
      rw [Finset.sum_congr rfl (fun i hi => show (f i).choose 2 = 1 by rw [(Finset.mem_filter.mp hi).2]; decide),
          Finset.sum_const, smul_eq_mul, mul_one]
    omega
  -- From 3*c3 + c2 = 5 and 3*c3 + 2*c2 + c1 = 9: c3 = 1, c2 = 2, c1 = 2!
  have hc3 : S3.card = 1 := by omega
  have hc2 : S2.card = 2 := by omega
  have hc1 : S1.card = 2 := by omega
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc3
  obtain ⟨i1, i2, hi12, hi12_eq⟩ := Finset.card_eq_two.mp hc2
  obtain ⟨i3, i4, hi34, hi34_eq⟩ := Finset.card_eq_two.mp hc1
  have hf0 : f i0 = 3 := (Finset.mem_filter.mp (show i0 ∈ S3 by rw [hi0]; simp)).2
  have hf1 : f i1 = 2 := (Finset.mem_filter.mp (show i1 ∈ S2 by rw [hi12_eq]; simp)).2
  have hf2 : f i2 = 2 := (Finset.mem_filter.mp (show i2 ∈ S2 by rw [hi12_eq]; simp)).2
  have hf3 : f i3 = 1 := (Finset.mem_filter.mp (show i3 ∈ S1 by rw [hi34_eq]; simp)).2
  have hf4 : f i4 = 1 := (Finset.mem_filter.mp (show i4 ∈ S1 by rw [hi34_eq]; simp)).2
  refine ⟨i0, i1, i2, i3, i4, ?_, hf0, hf1, hf2, hf3, hf4⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or, not_false_eq_true]
  refine ⟨⟨fun h => by rw [h] at hf0; omega, fun h => by rw [h] at hf0; omega,
           fun h => by rw [h] at hf0; omega, fun h => by rw [h] at hf0; omega⟩,
          ⟨hi12, fun h => by rw [h] at hf1; omega, fun h => by rw [h] at hf1; omega⟩,
          ⟨fun h => by rw [h] at hf2; omega, fun h => by rw [h] at hf2; omega⟩, hi34⟩

set_option maxHeartbeats 800000 in
/-- **Case 7b (`q = 9`):** `K_9` does not have the rainbow property. -/
theorem not_hasRainbowProperty_9 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 9)) := by
  apply no_rainbow_property_of_base (V := Fin 7 × ZMod 31) (C := blowup9Coloring) (by omega)
  · simp [Fintype.card_prod, ZMod.card]
  · rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]; decide
  · have hdiv : (Fintype.card (Fin 7 × ZMod 31) - 1) / Nat.choose 9 2 = 6 := by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]; decide
    rw [hdiv]
    exact blowup9Coloring_isRegular
  · intro S hS
    by_contra hrb
    push Not at hrb
    let P : Fin 7 → Finset (ZMod 31) := fun i => Finset.univ.filter (fun x => (i, x) ∈ S)
    have hmemP : ∀ i x, x ∈ P i ↔ (i, x) ∈ S := by intro i x; simp [P]
    have hsum_card : ∑ i : Fin 7, (P i).card = 9 := by
      have hbi : S = Finset.univ.biUnion (fun i : Fin 7 => (P i).image (fun x => (i, x))) := by
        ext ⟨i, x⟩
        constructor
        · intro h; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x, (hmemP i x).mpr h, rfl⟩⟩
        · intro h
          rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp hj with ⟨y, hy, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact (hmemP j y).mp hy
      rw [← hS, hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro i _
        exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hij (Prod.mk.inj heq).1.symm
    -- Count internal edges (≤ 5) and cross edges (≤ 31), total = 36 => internal = 5!
    let E_all := S.powersetCard 2
    let E_in := E_all.filter (fun e => ∃ i : Fin 7, ∀ u ∈ e, u.1 = i)
    let E_out := E_all.filter (fun e => ¬ ∃ i : Fin 7, ∀ u ∈ e, u.1 = i)
    have hE_all_card : E_all.card = 36 := by rw [Finset.card_powersetCard, hS]; decide
    have hE_split : E_in.card + E_out.card = 36 := by
      rw [← Finset.card_union_of_disjoint, ← hE_all_card]
      · congr 1; ext e; simp only [E_in, E_out, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_filter]; intro e _ h1 h2; exact h2 h1
    have hE_in_eq : E_in.card = ∑ i : Fin 7, (P i).card.choose 2 := by
      have hbi : E_in = Finset.univ.biUnion (fun i : Fin 7 =>
          ((P i).powersetCard 2).image (fun t => t.image (fun x => (i, x)))) := by
        ext e
        simp only [E_in, E_all, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨hesub, hecard⟩, i, hi⟩
          refine ⟨i, e.image Prod.snd, ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨⟨j, y⟩, hmem, rfl⟩
            have hj : j = i := hi (j, y) hmem
            subst hj; exact (hmemP j y).mpr (hesub hmem)
          · rw [Finset.card_image_of_injOn]
            · exact hecard
            · intro u hu v hv huv; exact Prod.ext ((hi u hu).trans (hi v hv).symm) huv
          · ext ⟨j, y⟩
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨x, ⟨u, hu, rfl⟩, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              have hiu : (i, u.2) = u := Prod.ext (hi u hu).symm rfl
              rwa [hiu]
            · intro hmem
              refine ⟨y, ⟨(j, y), hmem, rfl⟩, Prod.ext (hi (j, y) hmem).symm rfl⟩
        · rintro ⟨i, t, ⟨htsub, htcard⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, i, ?_⟩
          · intro u hu; rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; exact (hmemP i x).mp (htsub hx)
          · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), htcard]
          · intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; rfl
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro i _
        rw [Finset.card_image_of_injective, Finset.card_powersetCard]
        intro t₁ t₂ h; dsimp only at h; ext x
        have hx : (i, x) ∈ t₁.image (fun y => (i, y)) ↔ (i, x) ∈ t₂.image (fun y => (i, y)) := by rw [h]
        simpa using hx
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨t₁, ht1, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨t₂, ht2, heq⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht1).2]; omega)
        have hmem : (i, x) ∈ t₂.image (fun y => (j, y)) := by rw [heq]; exact Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨_, _, h'⟩
        exact hij (Prod.mk.inj h').1.symm
    have edgeCol : ∀ e : Finset (Fin 7 × ZMod 31), e ∈ E_all →
        ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ e = {u, v} := by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
      exact ⟨u, by simp, v, by simp, huv, rfl⟩
    let colE : Finset (Fin 7 × ZMod 31) → Fin (Nat.choose 9 2) := fun e =>
      if h : e ∈ E_all then
        blowup9Coloring.col (edgeCol e h).choose (edgeCol e h).choose_spec.2.choose
      else ⟨0, by decide⟩
    have hcolE_spec : ∀ e (he : e ∈ E_all) u v, u ≠ v → e = {u, v} →
        colE e = blowup9Coloring.col u v := by
      intro e he u v huv heq
      dsimp only [colE]
      rw [dite_eq_left_of_eq_true (eq_true he)]
      set u' := (edgeCol e he).choose
      set v' := (edgeCol e he).choose_spec.2.choose
      change blowup9Coloring.col u' v' = blowup9Coloring.col u v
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
      · rw [hu', hv']; exact blowup9Coloring.symm v u huv.symm
      · exact absurd (hu'.trans hv'.symm) hspec.2.1
    have hcolE_inj : Set.InjOn colE (E_all : Set _) := by
      intro e₁ he₁ e₂ he₂ hceq
      obtain ⟨u₁, _, v₁, _, h1, heq1⟩ := edgeCol e₁ he₁
      obtain ⟨u₂, _, v₂, _, h2, heq2⟩ := edgeCol e₂ he₂
      rw [hcolE_spec e₁ he₁ u₁ v₁ h1 heq1, hcolE_spec e₂ he₂ u₂ v₂ h2 heq2] at hceq
      by_contra hne_e
      have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := by
        intro hs; apply hne_e; rw [heq1, heq2]; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      exact hrb u₁ ((Finset.mem_powersetCard.mp he₁).1 (by rw [heq1]; simp))
        v₁ ((Finset.mem_powersetCard.mp he₁).1 (by rw [heq1]; simp))
        u₂ ((Finset.mem_powersetCard.mp he₂).1 (by rw [heq2]; simp))
        v₂ ((Finset.mem_powersetCard.mp he₂).1 (by rw [heq2]; simp))
        h1 h2 hne_s hceq
    have hE_in_le5 : E_in.card ≤ 5 := by
      have hsub : E_in.image (fun e => (colE e).val) ⊆ Finset.range 5 := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
        have he_all := (Finset.mem_filter.mp he).1
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨u, hu, v, hv, huv, heq⟩ := edgeCol e he_all
        rw [hcolE_spec e he_all u v huv heq, Finset.mem_range]
        simp only [blowup9Coloring, hi u hu, hi v hv, ↓reduceIte]
        exact coset31_lt (u.2 - v.2)
      have hinj : Set.InjOn (fun e => (colE e).val) (E_in : Set _) :=
        fun e₁ h1 e₂ h2 hval => hcolE_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (Fin.ext hval)
      calc E_in.card = (E_in.image (fun e => (colE e).val)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 5).card := Finset.card_le_card hsub
        _ = 5 := Finset.card_range 5
    have hE_out_le31 : E_out.card ≤ 31 := by
      have hsub : E_out.image (fun e => (colE e).val - 5) ⊆ Finset.range 31 := by
        intro c hc; rcases Finset.mem_image.mp hc with ⟨e, _, rfl⟩
        have h36 : Nat.choose 9 2 = 36 := by decide
        rw [Finset.mem_range]; have := (colE e).isLt; omega
      have hinj : Set.InjOn (fun e => (colE e).val - 5) (E_out : Set _) := by
        intro e₁ h1 e₂ h2 hval
        have hge : ∀ e ∈ E_out, 5 ≤ (colE e).val := by
          intro e he
          have he_all := (Finset.mem_filter.mp he).1
          have hnot := (Finset.mem_filter.mp he).2
          obtain ⟨u, hu, v, hv, huv, heq⟩ := edgeCol e he_all
          have hne1 : u.1 ≠ v.1 := by
            intro h12; apply hnot; refine ⟨u.1, fun w hw => ?_⟩
            rw [heq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · rfl
            · exact h12.symm
          rw [hcolE_spec e he_all u v huv heq]; simp only [blowup9Coloring, hne1, ↓reduceIte]; omega
        have h1' := hge e₁ h1; have h2' := hge e₂ h2
        dsimp only at hval
        exact hcolE_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (Fin.ext (by omega))
      calc E_out.card = (E_out.image (fun e => (colE e).val - 5)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 31).card := Finset.card_le_card hsub
        _ = 31 := Finset.card_range 31
    have hE_in_eq5 : ∑ i : Fin 7, (P i).card.choose 2 = 5 := by omega
    obtain ⟨i0, i1, i2, i3, i4, hnd5, hc0, hc1, hc2, hc3, hc4⟩ :=
      partition_9_seven (fun i => (P i).card) hsum_card hE_in_eq5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true, ← ne_eq] at hnd5
    obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd5
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc3
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc4
    have hw_mem : w ∈ P i3 := by rw [hw_eq]; simp
    have hz_mem : z ∈ P i4 := by rw [hz_eq]; simp
    -- Any two distinct nonempty parts among {i0, i1, i2, i3, i4} are disjoint in ZMod 31!
    have hdisj_parts : ∀ j1 j2 j3 : Fin 7, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
        (P j3).Nonempty → Disjoint (P j1) (P j2) := by
      intro j1 j2 j3 hij12 hij13 hij23 ⟨u, hu⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hrb (j1, x) ((hmemP j1 x).mp hx1) (j3, u) ((hmemP j3 u).mp hu)
        (j2, x) ((hmemP j2 x).mp hx2) (j3, u) ((hmemP j3 u).mp hu)
        (by simp [hij13]) (by simp [hij23])
        (by intro hs; rw [Sym2.eq_iff] at hs; rcases hs with ⟨h', _⟩ | ⟨h', _⟩
            · exact hij12 (Prod.mk.inj h').1
            · exact hij13 (Prod.mk.inj h').1)
        (by simp [blowup9Coloring, hij13, hij23])
    have hwz : w ≠ z := fun h =>
      Finset.disjoint_left.mp (hdisj_parts i3 i4 i0 h34 h03.symm h04.symm (Finset.card_pos.mp (by omega)))
        hw_mem (h ▸ hz_mem)
    -- Affine normalization `aff₀(x) = (w - z)⁻¹ * (x - z)`, possibly followed by reflection `1 - x`!
    let lam0 : ZMod 31 := (w - z)⁻¹
    have hlam0 : lam0 ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hwz)
    let aff0 : ZMod 31 → ZMod 31 := fun x => lam0 * (x - z)
    have haff0_inj : Function.Injective aff0 := fun x y hxy => by
      have := mul_left_cancel₀ hlam0 hxy; linear_combination this
    let A0 := (P i0).image aff0
    -- Decide whether to reflect by `x ↦ 1 - x` so min(A) ≤ 15!
    have hreflect : ∃ (lam t : ZMod 31) (j3 j4 : Fin 7),
        lam ≠ 0 ∧ ((j3 = i3 ∧ j4 = i4) ∨ (j3 = i4 ∧ j4 = i3)) ∧
        (∀ x ∈ P j4, lam * x + t = 0) ∧ (∀ x ∈ P j3, lam * x + t = 1) ∧
        ∃ a ∈ (P i0).image (fun x => lam * x + t), 2 ≤ a.val ∧ a.val ≤ 15 := by
      have hA0_ne01 : ∀ y ∈ A0, y ≠ 0 ∧ y ≠ 1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        constructor
        · intro h0
          have hxz : x = z := by
            rcases mul_eq_zero.mp h0 with h' | h'
            · exact absurd h' hlam0
            · linear_combination h'
          exact Finset.disjoint_left.mp (hdisj_parts i0 i4 i1 h04 h01 h14.symm (Finset.card_pos.mp (by omega)))
            hx (hxz ▸ hz_mem)
        · intro h1
          have hxw : x = w := by
            dsimp only [aff0] at h1
            have hmul : lam0 * (x - z) = lam0 * (w - z) := by
              rw [h1]; exact (inv_mul_cancel₀ (sub_ne_zero.mpr hwz)).symm
            have := mul_left_cancel₀ hlam0 hmul
            linear_combination this
          exact Finset.disjoint_left.mp (hdisj_parts i0 i3 i1 h03 h01 h13.symm (Finset.card_pos.mp (by omega)))
            hx (hxw ▸ hw_mem)
      by_cases hex : ∃ y ∈ A0, y.val ≤ 15
      · obtain ⟨y, hy, hyle⟩ := hex
        have ⟨hy0, hy1⟩ := hA0_ne01 y hy
        have hy_ge2 : 2 ≤ y.val := by
          have hv0 : y.val ≠ 0 := fun h => hy0 (ZMod.val_injective 31 (by rw [ZMod.val_zero]; exact h))
          have hv1 : y.val ≠ 1 := fun h => hy1 (ZMod.val_injective 31 (by rw [ZMod.val_one]; exact h))
          omega
        refine ⟨lam0, -(lam0 * z), i3, i4, hlam0, Or.inl ⟨rfl, rfl⟩, ?_, ?_, y, ?_, hy_ge2, hyle⟩
        · intro x hx; rw [hz_eq] at hx; simp only [Finset.mem_singleton] at hx; subst x; ring
        · intro x hx; rw [hw_eq] at hx; simp only [Finset.mem_singleton] at hx; subst x
          have : lam0 * w + -(lam0 * z) = lam0 * (w - z) := by ring
          rw [this]; exact inv_mul_cancel₀ (sub_ne_zero.mpr hwz)
        · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨x, hx, by simp [aff0]; ring⟩
      · -- All 3 elements of A0 have .val ≥ 16, so max has .val ≥ 18, hence (1 - max).val ≤ 14 ≤ 15!
        push_neg at hex
        have hA0_card : (A0.image ZMod.val).card = 3 := by
          rw [Finset.card_image_of_injective _ (ZMod.val_injective 31),
              Finset.card_image_of_injective _ haff0_inj, hc0]
        obtain ⟨u1, u2, u3, hu12, hu23, hu_eq⟩ := finset_card_three_sorted _ hA0_card
        have hu1_mem : u1 ∈ A0.image ZMod.val := by rw [hu_eq]; simp
        have hu3_mem : u3 ∈ A0.image ZMod.val := by rw [hu_eq]; simp
        rcases Finset.mem_image.mp hu1_mem with ⟨y1, hy1, rfl⟩
        rcases Finset.mem_image.mp hu3_mem with ⟨y3, hy3, rfl⟩
        have hy1_gt : 15 < y1.val := hex y1 hy1
        have hy3_ge18 : 18 ≤ y3.val := by omega
        have hy3_lt31 : y3.val < 31 := ZMod.val_lt y3
        have h1my3_val : (1 - y3).val = 32 - y3.val := by
          have hv : ((32 - y3.val : ℕ) : ZMod 31) = 1 - y3 := by
            have h32 : ((32 : ℕ) : ZMod 31) = 1 := by decide
            rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, h32]
          rw [← hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        refine ⟨-lam0, 1 + lam0 * z, i4, i3, neg_ne_zero.mpr hlam0, Or.inr ⟨rfl, rfl⟩, ?_, ?_,
          1 - y3, ?_, by omega, by omega⟩
        · intro x hx; rw [hw_eq] at hx; simp only [Finset.mem_singleton] at hx; subst x
          have : -lam0 * w + (1 + lam0 * z) = 1 - lam0 * (w - z) := by ring
          rw [this, inv_mul_cancel₀ (sub_ne_zero.mpr hwz), sub_self]
        · intro x hx; rw [hz_eq] at hx; simp only [Finset.mem_singleton] at hx; subst x; ring
        · rcases Finset.mem_image.mp hy3 with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨x, hx, by simp [aff0]; ring⟩
    obtain ⟨lam, t, j3, j4, hlam, hj34, hP4_0, hP3_1, am, ham_mem, ham_ge2, ham_le15⟩ := hreflect
    let aff : ZMod 31 → ZMod 31 := fun x => lam * x + t
    have haff_inj : Function.Injective aff := fun x y hxy => by
      have h1 : lam * x = lam * y := by linear_combination hxy
      exact mul_left_cancel₀ hlam h1
    -- Extract the unique elements x3 ∈ P j3 (aff x3 = 1) and x4 ∈ P j4 (aff x4 = 0)
    have hne_all : ∀ a b : Fin 7, a ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)) →
        b ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)) → a ≠ b → Disjoint (P a) (P b) := by
      intro a b ha hb hab
      -- Pick a third distinct element c from {i0, i1, i2} (or j3, j4)
      have hcard_pos : ∀ k ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)), (P k).Nonempty := by
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · exact Finset.card_pos.mp (by omega)
        · exact Finset.card_pos.mp (by omega)
        · exact Finset.card_pos.mp (by omega)
        · rcases hj34 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Finset.card_pos.mp (by omega)
        · rcases hj34 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Finset.card_pos.mp (by omega)
      -- At least one of i0, i1, i2 differs from both a and b!
      by_cases hc : i0 ≠ a ∧ i0 ≠ b
      · exact hdisj_parts a b i0 hab hc.1.symm hc.2.symm (hcard_pos i0 (by simp))
      · by_cases hc1' : i1 ≠ a ∧ i1 ≠ b
        · exact hdisj_parts a b i1 hab hc1'.1.symm hc1'.2.symm (hcard_pos i1 (by simp))
        · have h0_ab : i0 = a ∨ i0 = b := by
            by_contra h; exact hc ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
          have h1_ab : i1 = a ∨ i1 = b := by
            by_contra h; exact hc1' ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
          exact hdisj_parts a b i2 hab
            (by intro h; rcases h0_ab with h' | h' <;> rcases h1_ab with h'' | h'' <;>
                first | exact h02 (h'.trans h) | exact h12 (h''.trans h) | exact h01 (h'.trans h''.symm))
            (by intro h; rcases h0_ab with h' | h' <;> rcases h1_ab with h'' | h'' <;>
                first | exact h02 (h'.trans h) | exact h12 (h''.trans h) | exact h01 (h'.trans h''.symm))
            (hcard_pos i2 (by simp))
    have hj3_card : (P j3).card = 1 := by rcases hj34 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hj4_card : (P j4).card = 1 := by rcases hj34 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    obtain ⟨x3, hx3_eq⟩ := Finset.card_eq_one.mp hj3_card
    obtain ⟨x4, hx4_eq⟩ := Finset.card_eq_one.mp hj4_card
    have hx3 : x3 ∈ P j3 := by rw [hx3_eq]; simp
    have hx4 : x4 ∈ P j4 := by rw [hx4_eq]; simp
    have haff_x3 : aff x3 = 1 := hP3_1 x3 hx3
    have haff_x4 : aff x4 = 0 := hP4_0 x4 hx4
    have hj03 : i0 ≠ j3 := by rcases hj34 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hj04 : i0 ≠ j4 := by rcases hj34 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hj13 : i1 ≠ j3 := by rcases hj34 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hj14 : i1 ≠ j4 := by rcases hj34 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hj23 : i2 ≠ j3 := by rcases hj34 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hj24 : i2 ≠ j4 := by rcases hj34 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hj34_ne : j3 ≠ j4 := by rcases hj34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h34; exact h34.symm]
    -- Extract sorted values of A = aff(P i0), B = aff(P i1), C = aff(P i2); swap B ↔ C if needed so p1 < q1!
    have hA_card : (((P i0).image aff).image ZMod.val).card = 3 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective 31),
          Finset.card_image_of_injective _ haff_inj, hc0]
    obtain ⟨a, b, c, hab, hbc, hA_eq⟩ := finset_card_three_sorted _ hA_card
    have h1_card : (((P i1).image aff).image ZMod.val).card = 2 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective 31),
          Finset.card_image_of_injective _ haff_inj, hc1]
    have h2_card : (((P i2).image aff).image ZMod.val).card = 2 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective 31),
          Finset.card_image_of_injective _ haff_inj, hc2]
    obtain ⟨r1, r2, hr12, hR_eq⟩ := finset_card_two_sorted _ h1_card
    obtain ⟨s1, s2, hs12, hS_eq⟩ := finset_card_two_sorted _ h2_card
    have hrs_ne : r1 ≠ s1 := by
      intro heq
      have hm1 : r1 ∈ ((P i1).image aff).image ZMod.val := by rw [hR_eq]; simp
      have hm2 : r1 ∈ ((P i2).image aff).image ZMod.val := by rw [heq, hS_eq]; simp
      rcases Finset.mem_image.mp hm1 with ⟨w1, hw1, hv1⟩
      rcases Finset.mem_image.mp hm2 with ⟨w2, hw2, hv2⟩
      have hw12 : w1 = w2 := ZMod.val_injective 31 (hv1.trans hv2.symm)
      rcases Finset.mem_image.mp hw1 with ⟨u1, hu1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨u2, hu2, h2'⟩
      have hu12 : u1 = u2 := haff_inj (hw12.trans h2'.symm)
      exact Finset.disjoint_left.mp (hne_all i1 i2 (by simp) (by simp) h12) hu1 (hu12 ▸ hu2)
    -- Pick ordered (j1, j2) as (i1, i2) or (i2, i1) so p1 < q1!
    have hordBC : ∃ (j1 j2 : Fin 7) (p1 p2 q1 q2 : ℕ),
        ((j1 = i1 ∧ j2 = i2) ∨ (j1 = i2 ∧ j2 = i1)) ∧
        p1 < p2 ∧ q1 < q2 ∧ p1 < q1 ∧
        ((P j1).image aff).image ZMod.val = {p1, p2} ∧
        ((P j2).image aff).image ZMod.val = {q1, q2} := by
      rcases lt_or_gt_of_ne hrs_ne with hlt | hgt
      · exact ⟨i1, i2, r1, r2, s1, s2, Or.inl ⟨rfl, rfl⟩, hr12, hs12, hlt, hR_eq, hS_eq⟩
      · exact ⟨i2, i1, s1, s2, r1, r2, Or.inr ⟨rfl, rfl⟩, hs12, hr12, hgt, hS_eq, hR_eq⟩
    obtain ⟨j1, j2, p1, p2, q1, q2, hj12_eq, hp12, hq12, hpq1, hP1_eq, hP2_eq⟩ := hordBC
    have hj01 : i0 ≠ j1 := by rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hj02 : i0 ≠ j2 := by rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hj12 : j1 ≠ j2 := by rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12; exact h12.symm]
    have hj13' : j1 ≠ j3 := by rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hj14' : j1 ≠ j4 := by rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hj23' : j2 ≠ j3 := by rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hj24' : j2 ≠ j4 := by rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    -- Lift all 7 vertices (xa, xb, xc ∈ P i0; yp1, yp2 ∈ P j1; zq1, zq2 ∈ P j2)
    have liftPart : ∀ (j : Fin 7) (u : ℕ), u ∈ ((P j).image aff).image ZMod.val →
        ∃ x ∈ P j, (aff x).val = u := by
      intro j u hu
      rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    obtain ⟨xa, hxa, hva⟩ := liftPart i0 a (by rw [hA_eq]; simp)
    obtain ⟨xb, hxb, hvb⟩ := liftPart i0 b (by rw [hA_eq]; simp)
    obtain ⟨xc, hxc, hvc⟩ := liftPart i0 c (by rw [hA_eq]; simp)
    obtain ⟨yp1, hyp1, hvp1⟩ := liftPart j1 p1 (by rw [hP1_eq]; simp)
    obtain ⟨yp2, hyp2, hvp2⟩ := liftPart j1 p2 (by rw [hP1_eq]; simp)
    obtain ⟨zq1, hzq1, hvq1⟩ := liftPart j2 q1 (by rw [hP2_eq]; simp)
    obtain ⟨zq2, hzq2, hvq2⟩ := liftPart j2 q2 (by rw [hP2_eq]; simp)
    -- Every u ∈ {a, b, c, p1, p2, q1, q2} lies in [2, 30], and 2 ≤ a ≤ 15!
    have hge2_of_part : ∀ (j : Fin 7) (x : ZMod 31), j ∈ ([i0, j1, j2] : List (Fin 7)) → x ∈ P j →
        2 ≤ (aff x).val ∧ (aff x).val ≤ 30 := by
      intro j x hj hx
      have hlt31 := ZMod.val_lt (aff x)
      have hj_in5 : j ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
        rcases hj with rfl | rfl | rfl <;> rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hne3 : j ≠ j3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      have hne4 : j ≠ j4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      have hne0 : aff x ≠ 0 := fun h0 =>
        Finset.disjoint_left.mp (hne_all j j4 hj_in5 (by simp) hne4) hx (haff_inj (h0.trans haff_x4.symm) ▸ hx4)
      have hne1 : aff x ≠ 1 := fun h1 =>
        Finset.disjoint_left.mp (hne_all j j3 hj_in5 (by simp) hne3) hx (haff_inj (h1.trans haff_x3.symm) ▸ hx3)
      have hv0 : (aff x).val ≠ 0 := fun h => hne0 (ZMod.val_injective 31 (by rw [ZMod.val_zero]; exact h))
      have hv1 : (aff x).val ≠ 1 := fun h => hne1 (ZMod.val_injective 31 (by rw [ZMod.val_one]; exact h))
      omega
    have ha_bounds := hge2_of_part i0 xa (by simp) hxa; rw [hva] at ha_bounds
    have hb_bounds := hge2_of_part i0 xb (by simp) hxb; rw [hvb] at hb_bounds
    have hc_bounds := hge2_of_part i0 xc (by simp) hxc; rw [hvc] at hc_bounds
    have hp1_bounds := hge2_of_part j1 yp1 (by simp) hyp1; rw [hvp1] at hp1_bounds
    have hp2_bounds := hge2_of_part j1 yp2 (by simp) hyp2; rw [hvp2] at hp2_bounds
    have hq1_bounds := hge2_of_part j2 zq1 (by simp) hzq1; rw [hvq1] at hq1_bounds
    have hq2_bounds := hge2_of_part j2 zq2 (by simp) hzq2; rw [hvq2] at hq2_bounds
    have ha_le15 : a ≤ 15 := by
      have hm : am.val ∈ ((P i0).image aff).image ZMod.val := Finset.mem_image_of_mem _ ham_mem
      rw [hA_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h' | h' <;> omega
    -- Also p2 ≠ q1, p2 ≠ q2 (since P j1 and P j2 are disjoint!)
    have hp2_ne_q1 : p2 ≠ q1 := fun heq => by
      have : yp2 = zq1 := haff_inj (ZMod.val_injective 31 (by rw [hvp2, hvq1, heq]))
      have hj1_in5 : j1 ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)) := by
        rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hj2_in5 : j2 ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)) := by
        rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact Finset.disjoint_left.mp (hne_all j1 j2 hj1_in5 hj2_in5 hj12) hyp2 (this ▸ hzq1)
    have hp2_ne_q2 : p2 ≠ q2 := fun heq => by
      have : yp2 = zq2 := haff_inj (ZMod.val_injective 31 (by rw [hvp2, hvq2, heq]))
      have hj1_in5 : j1 ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)) := by
        rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hj2_in5 : j2 ∈ ([i0, i1, i2, j3, j4] : List (Fin 7)) := by
        rcases hj12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact Finset.disjoint_left.mp (hne_all j1 j2 hj1_in5 hj2_in5 hj12) hyp2 (this ▸ hzq2)
    -- Cross-color and internal-color injectivity under `aff`
    have hcross_inj : ∀ (u₁ v₁ u₂ v₂ : Fin 7 × ZMod 31),
        u₁.1 ≠ v₁.1 → u₂.1 ≠ v₂.1 →
        u₁ ∈ S → v₁ ∈ S → u₂ ∈ S → v₂ ∈ S →
        s(u₁, v₁) ≠ s(u₂, v₂) →
        (aff u₁.2 + aff v₁.2).val ≠ (aff u₂.2 + aff v₂.2).val := by
      intro u₁ v₁ u₂ v₂ hp1 hp2 hu1 hv1 hu2 hv2 hne_s hveq
      have hzeq : aff u₁.2 + aff v₁.2 = aff u₂.2 + aff v₂.2 := ZMod.val_injective 31 hveq
      have hsum : u₁.2 + v₁.2 = u₂.2 + v₂.2 := by
        have h1 : lam * (u₁.2 + v₁.2) = lam * (u₂.2 + v₂.2) := by
          simp only [aff] at hzeq; linear_combination hzeq
        exact mul_left_cancel₀ hlam h1
      exact hrb u₁ hu1 v₁ hv1 u₂ hu2 v₂ hv2 (by intro h; exact hp1 (congrArg Prod.fst h))
        (by intro h; exact hp2 (congrArg Prod.fst h)) hne_s
        (by simp [blowup9Coloring, hp1, hp2, hsum])
    have hint_inj : ∀ (p₁ p₂ : Fin 7) (u₁ v₁ u₂ v₂ : ZMod 31),
        u₁ ≠ v₁ → u₂ ≠ v₂ →
        u₁ ∈ P p₁ → v₁ ∈ P p₁ → u₂ ∈ P p₂ → v₂ ∈ P p₂ →
        s((p₁, u₁), (p₁, v₁)) ≠ s((p₂, u₂), (p₂, v₂)) →
        coset31 (aff u₁ - aff v₁).val ≠ coset31 (aff u₂ - aff v₂).val := by
      intro p₁ p₂ u₁ v₁ u₂ v₂ h1 h2 hu1 hv1 hu2 hv2 hne_s hceq
      have hsub1 : aff u₁ - aff v₁ = lam * (u₁ - v₁) := by simp [aff]; ring
      have hsub2 : aff u₂ - aff v₂ = lam * (u₂ - v₂) := by simp [aff]; ring
      rw [hsub1, hsub2, coset31_mul_eq_iff lam (u₁ - v₁) (u₂ - v₂) hlam
        (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)] at hceq
      exact hrb (p₁, u₁) ((hmemP p₁ u₁).mp hu1) (p₁, v₁) ((hmemP p₁ v₁).mp hv1)
        (p₂, u₂) ((hmemP p₂ u₂).mp hu2) (p₂, v₂) ((hmemP p₂ v₂).mp hv2)
        (by simp [h1]) (by simp [h2]) hne_s
        (by simp only [blowup9Coloring, ↓reduceIte]; ext; exact hceq)
    -- 5 internal colors are pairwise distinct!
    have hcos_sub : ∀ u v : ZMod 31, v.val < u.val → coset31 (u - v).val = coset31 (u.val - v.val) := by
      intro u v hlt
      have h1 : (u - v).val = u.val - v.val := by
        have hv : ((u.val - v.val : ℕ) : ZMod 31) = u - v := by
          rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [← hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt u; omega)]
      rw [h1]
    have hne_ab : xb ≠ xa := fun h => by have := congrArg (fun u => (aff u).val) h; omega
    have hne_ac : xc ≠ xa := fun h => by have := congrArg (fun u => (aff u).val) h; omega
    have hne_bc : xc ≠ xb := fun h => by have := congrArg (fun u => (aff u).val) h; omega
    have hne_p12 : yp2 ≠ yp1 := fun h => by have := congrArg (fun u => (aff u).val) h; omega
    have hne_q12 : zq2 ≠ zq1 := fun h => by have := congrArg (fun u => (aff u).val) h; omega
    have h5_int : ([coset31 (b - a), coset31 (c - a), coset31 (c - b),
                    coset31 (p2 - p1), coset31 (q2 - q1)]).Nodup := by
      let iE : List ((Fin 7 × ZMod 31) × (Fin 7 × ZMod 31)) :=
        [((i0, xb), (i0, xa)), ((i0, xc), (i0, xa)), ((i0, xc), (i0, xb)),
         ((j1, yp2), (j1, yp1)), ((j2, zq2), (j2, zq1))]
      have hvals : iE.map (fun e => coset31 (aff e.1.2 - aff e.2.2).val) =
          [coset31 (b - a), coset31 (c - a), coset31 (c - b),
           coset31 (p2 - p1), coset31 (q2 - q1)] := by
        simp only [iE, List.map_cons, List.map_nil]
        rw [hcos_sub _ _ (by omega), hcos_sub _ _ (by omega), hcos_sub _ _ (by omega),
            hcos_sub _ _ (by omega), hcos_sub _ _ (by omega)]
        simp only [hva, hvb, hvc, hvp1, hvp2, hvq1, hvq2]
      rw [← hvals, List.nodup_map_iff_inj_on]
      · intro e₁ h1 e₂ h2 hceq
        by_contra hne
        have hvalid : ∀ e ∈ iE, e.1.1 = e.2.1 ∧ (aff e.2.2).val < (aff e.1.2).val ∧
            e.1.2 ∈ P e.1.1 ∧ e.2.2 ∈ P e.1.1 := by
          intro e he
          simp only [iE, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨rfl, by simp only [hva, hvb, hvc, hvp1, hvp2, hvq1, hvq2]; omega, ?_, ?_⟩ <;> assumption
        obtain ⟨hp1', hlt1, hu1, hv1⟩ := hvalid e₁ h1
        obtain ⟨hp2', hlt2, hu2, hv2⟩ := hvalid e₂ h2
        have hne_sym : s((e₁.1.1, e₁.1.2), (e₁.1.1, e₁.2.2)) ≠ s((e₂.1.1, e₂.1.2), (e₂.1.1, e₂.2.2)) := by
          intro hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hne (Prod.ext (Prod.ext (Prod.mk.inj h1').1 (Prod.mk.inj h1').2)
              (Prod.ext (hp1'.symm.trans ((Prod.mk.inj h2').1.trans hp2')) (Prod.mk.inj h2').2))
          · have h1'' := (Prod.mk.inj h1').2; have h2'' := (Prod.mk.inj h2').2
            rw [h1'', h2''] at hlt1; omega
        exact hint_inj e₁.1.1 e₂.1.1 e₁.1.2 e₁.2.2 e₂.1.2 e₂.2.2
          (fun h => by rw [h] at hlt1; omega) (fun h => by rw [h] at hlt2; omega)
          hu1 hv1 hu2 hv2 hne_sym hceq
      · let rk : Fin 7 → ℕ := fun k => if k = i0 then 0 else if k = j1 then 1 else 2
        let key : (Fin 7 × ZMod 31) × (Fin 7 × ZMod 31) → ℕ := fun e =>
          (rk e.1.1 * 32 + (aff e.1.2).val) * 32 + (aff e.2.2).val
        have hr0 : rk i0 = 0 := by simp [rk]
        have hr1 : rk j1 = 1 := by simp [rk, hj01.symm]
        have hr2 : rk j2 = 2 := by simp [rk, hj02.symm, hj12.symm]
        refine nodup_of_map_strictlyInc key iE ?_
        simp only [iE, List.map_cons, List.map_nil, key, hr0, hr1, hr2,
          hva, hvb, hvc, hvp1, hvp2, hvq1, hvq2, isStrictlyInc]
        refine ⟨by omega, by omega, by omega, by omega, trivial⟩
    -- All 31 cross-edge sums list is Nodup!
    let cE : List ((Fin 7 × ZMod 31) × (Fin 7 × ZMod 31)) :=
      [((j3, x3), (j4, x4)),
       ((i0, xa), (j4, x4)), ((i0, xa), (j3, x3)),
       ((i0, xb), (j4, x4)), ((i0, xb), (j3, x3)),
       ((i0, xc), (j4, x4)), ((i0, xc), (j3, x3)),
       ((j1, yp1), (j4, x4)), ((j1, yp1), (j3, x3)), ((j1, yp1), (i0, xa)), ((j1, yp1), (i0, xb)), ((j1, yp1), (i0, xc)),
       ((j1, yp2), (j4, x4)), ((j1, yp2), (j3, x3)), ((j1, yp2), (i0, xa)), ((j1, yp2), (i0, xb)), ((j1, yp2), (i0, xc)),
       ((j2, zq1), (j4, x4)), ((j2, zq1), (j3, x3)), ((j2, zq1), (i0, xa)), ((j2, zq1), (i0, xb)), ((j2, zq1), (i0, xc)),
       ((j2, zq1), (j1, yp1)), ((j2, zq1), (j1, yp2)),
       ((j2, zq2), (j4, x4)), ((j2, zq2), (j3, x3)), ((j2, zq2), (i0, xa)), ((j2, zq2), (i0, xb)), ((j2, zq2), (i0, xc)),
       ((j2, zq2), (j1, yp1)), ((j2, zq2), (j1, yp2))]
    -- Order on the 5 parts: j4 < j3 < i0 < j1 < j2; every pair in cE has left part > right part!
    let rank5 : Fin 7 → ℕ := fun k =>
      if k = j4 then 0 else if k = j3 then 1 else if k = i0 then 2 else if k = j1 then 3 else 4
    have hrank_gt : ∀ e ∈ cE, rank5 e.2.1 < rank5 e.1.1 := by
      intro e he
      simp only [cE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [rank5, hj34_ne, hj34_ne.symm, hj04, hj03, hj14', hj13', hj01.symm,
          hj24', hj23', hj02.symm, hj12.symm, ↓reduceIte] <;> omega
    have hcE_nodup_vals : (cE.map (fun e => (aff e.1.2 + aff e.2.2).val)).Nodup := by
      rw [List.nodup_map_iff_inj_on]
      · intro e₁ h1 e₂ h2 hceq
        by_contra hne
        have hvalid : ∀ e ∈ cE, e.1.1 ≠ e.2.1 ∧ e.1 ∈ S ∧ e.2 ∈ S := by
          intro e he
          have hr := hrank_gt e he
          have hne12 : e.1.1 ≠ e.2.1 := fun h => by rw [h] at hr; omega
          simp only [cE, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨hne12, (hmemP _ _).mp (by assumption), (hmemP _ _).mp (by assumption)⟩
        obtain ⟨hp1', hu1, hv1⟩ := hvalid e₁ h1
        obtain ⟨hp2', hu2, hv2⟩ := hvalid e₂ h2
        have hne_sym : s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2) := by
          intro hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hne (Prod.ext h1' h2')
          · have hr1 := hrank_gt e₁ h1
            have hr2 := hrank_gt e₂ h2
            rw [h1', h2'] at hr1; omega
        exact hcross_inj e₁.1 e₁.2 e₂.1 e₂.2 hp1' hp2' hu1 hv1 hu2 hv2 hne_sym hceq
      · -- cE itself is Nodup via O(n) strictly increasing key
        let key : (Fin 7 × ZMod 31) × (Fin 7 × ZMod 31) → ℕ := fun e =>
          ((rank5 e.1.1 * 32 + (aff e.1.2).val) * 8 + rank5 e.2.1) * 32 + (aff e.2.2).val
        have hr4 : rank5 j4 = 0 := by simp [rank5]
        have hr3 : rank5 j3 = 1 := by simp [rank5, hj34_ne]
        have hr0 : rank5 i0 = 2 := by simp [rank5, hj04, hj03]
        have hr1 : rank5 j1 = 3 := by simp [rank5, hj14', hj13', hj01.symm]
        have hr2 : rank5 j2 = 4 := by simp [rank5, hj24', hj23', hj02.symm, hj12.symm]
        have hvx4 : (aff x4).val = 0 := by rw [haff_x4]; rfl
        have hvx3 : (aff x3).val = 1 := by rw [haff_x3]; rfl
        refine nodup_of_map_strictlyInc key cE ?_
        simp only [cE, List.map_cons, List.map_nil, key, hr4, hr3, hr0, hr1, hr2,
          hvx4, hvx3, hva, hvb, hvc, hvp1, hvp2, hvq1, hvq2, isStrictlyInc]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
    -- Rewrite the 31 cross-edge values in terms of Nat arithmetic mod 31!
    let B0 : List ℕ := [1]
    let Ba : List ℕ := [a, (a + 1) % 31]
    let Bb : List ℕ := [b, (b + 1) % 31]
    let Bc : List ℕ := [c, (c + 1) % 31]
    let Bp1 : List ℕ := [p1, (p1 + 1) % 31, (p1 + a) % 31, (p1 + b) % 31, (p1 + c) % 31]
    let Bp2 : List ℕ := [p2, (p2 + 1) % 31, (p2 + a) % 31, (p2 + b) % 31, (p2 + c) % 31]
    let Bq1 : List ℕ := [q1, (q1 + 1) % 31, (q1 + a) % 31, (q1 + b) % 31, (q1 + c) % 31, (q1 + p1) % 31, (q1 + p2) % 31]
    let Bq2 : List ℕ := [q2, (q2 + 1) % 31, (q2 + a) % 31, (q2 + b) % 31, (q2 + c) % 31, (q2 + p1) % 31, (q2 + p2) % 31]
    have hcE_eq : cE.map (fun e => (aff e.1.2 + aff e.2.2).val) =
        B0 ++ Ba ++ Bb ++ Bc ++ Bp1 ++ Bp2 ++ Bq1 ++ Bq2 := by
      have hadd31 : ∀ u v : ZMod 31, (u + v).val = (u.val + v.val) % 31 := fun u v => ZMod.val_add u v
      have hv1 : (1 : ZMod 31).val = 1 := rfl
      simp only [cE, B0, Ba, Bb, Bc, Bp1, Bp2, Bq1, Bq2, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, haff_x3, haff_x4, add_zero]
      simp only [hadd31, hv1, hva, hvb, hvc, hvp1, hvp2, hvq1, hvq2]
    rw [hcE_eq] at hcE_nodup_vals
    -- Helper to extract sub-nodup and disjointness from concatenated blocks!
    have hBlocks : ∀ (L1 L2 : List ℕ), (L1 ++ L2).Nodup →
        L1.Nodup ∧ L2.Nodup ∧ ∀ x ∈ L2, x ∉ L1 := fun L1 L2 h => by
      rcases List.nodup_append.mp h with ⟨h1, h2, hd⟩
      exact ⟨h1, h2, fun x hx2 hx1 => hd x hx1 x hx2 rfl⟩
    -- Sequentially extract MaskEq through all 8 blocks!
    have hm0 : MaskEq (pow2Small 1) B0 := by
      simpa [B0] using (maskEq_add maskEq_zero (c := 1) (by simp)).2
    have hnd_0a_bc_p12_q12 := hcE_nodup_vals
    obtain ⟨hnd_0a_bc_p12_q1, hnd_q2, hdisj_q2⟩ := hBlocks _ Bq2 hnd_0a_bc_p12_q12
    obtain ⟨hnd_0a_bc_p12, hnd_q1, hdisj_q1⟩ := hBlocks _ Bq1 hnd_0a_bc_p12_q1
    obtain ⟨hnd_0a_bc_p1, hnd_p2, hdisj_p2⟩ := hBlocks _ Bp2 hnd_0a_bc_p12
    obtain ⟨hnd_0a_bc, hnd_p1, hdisj_p1⟩ := hBlocks _ Bp1 hnd_0a_bc_p1
    obtain ⟨hnd_0ab, hnd_c, hdisj_c⟩ := hBlocks _ Bc hnd_0a_bc
    obtain ⟨hnd_0a, hnd_b, hdisj_b⟩ := hBlocks _ Bb hnd_0ab
    obtain ⟨_, hnd_a, hdisj_a⟩ := hBlocks B0 Ba hnd_0a
    -- Build masks m1, m2, m3
    have hmask_cat : ∀ {m : ℕ} {L1 L2 : List ℕ}, MaskEq m (L2.reverse ++ L1) → MaskEq m (L1 ++ L2) :=
      fun hm x => by rw [hm x]; simp only [List.mem_append, List.mem_reverse, or_comm]
    have hsub_q1 : [q1, (q1 + 1) % 31, (q1 + a) % 31, (q1 + b) % 31, (q1 + c) % 31].Sublist Bq1 := by
      simp only [Bq1]; exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
        (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))))
    have hsub_q2 : [q2, (q2 + 1) % 31, (q2 + a) % 31, (q2 + b) % 31, (q2 + c) % 31].Sublist Bq2 := by
      simp only [Bq2]; exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
        (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))))
    obtain ⟨m1, htry_a, hm1⟩ := tryAddBits_of_disjoint_nodup Ba (pow2Small 1) B0 hm0 hnd_a hdisj_a
    have hm1' : MaskEq m1 (B0 ++ Ba) := hmask_cat hm1
    obtain ⟨m2, htry_b, hm2⟩ := tryAddBits_of_disjoint_nodup Bb m1 (B0 ++ Ba) hm1' hnd_b hdisj_b
    have hm2' : MaskEq m2 (B0 ++ Ba ++ Bb) := hmask_cat hm2
    obtain ⟨m3, htry_c, hm3⟩ := tryAddBits_of_disjoint_nodup Bc m2 (B0 ++ Ba ++ Bb) hm2' hnd_c hdisj_c
    have hm3' : MaskEq m3 (B0 ++ Ba ++ Bb ++ Bc) := hmask_cat hm3
    -- All 4 elements p1, p2, q1, q2 pass filterCandsQ9 on m3!
    obtain ⟨mp1, htry_p1, hmp1⟩ := tryAddBits_of_disjoint_nodup Bp1 m3 (B0 ++ Ba ++ Bb ++ Bc) hm3' hnd_p1 hdisj_p1
    have hmp1' : MaskEq mp1 (B0 ++ Ba ++ Bb ++ Bc ++ Bp1) := hmask_cat hmp1
    obtain ⟨mp2_3, htry_p2_3, _⟩ := tryAddBits_of_disjoint_nodup Bp2 m3 (B0 ++ Ba ++ Bb ++ Bc) hm3' hnd_p2
      (fun x hx hmem => hdisj_p2 x hx (List.mem_append_left Bp1 hmem))
    obtain ⟨mq1_3, htry_q1_3, _⟩ := tryAddBits_of_disjoint_nodup
      [q1, (q1 + 1) % 31, (q1 + a) % 31, (q1 + b) % 31, (q1 + c) % 31] m3 (B0 ++ Ba ++ Bb ++ Bc) hm3'
      (hnd_q1.sublist hsub_q1)
      (fun x hx hmem => hdisj_q1 x (hsub_q1.subset hx) (List.mem_append_left Bp2 (List.mem_append_left Bp1 hmem)))
    obtain ⟨mq2_3, htry_q2_3, _⟩ := tryAddBits_of_disjoint_nodup
      [q2, (q2 + 1) % 31, (q2 + a) % 31, (q2 + b) % 31, (q2 + c) % 31] m3 (B0 ++ Ba ++ Bb ++ Bc) hm3'
      (hnd_q2.sublist hsub_q2)
      (fun x hx hmem => hdisj_q2 x (hsub_q2.subset hx)
        (List.mem_append_left Bq1 (List.mem_append_left Bp2 (List.mem_append_left Bp1 hmem))))
    have hall_mem : ∀ x, 2 ≤ x → x ≤ 30 → x ∈ allX2to30 := by
      intro x h1 h2; interval_cases x <;> decide
    have hall_pw : allX2to30.Pairwise (· < ·) := by decide
    let cands := filterCandsQ9 a b c m3 allX2to30
    have hp1_c : (p1, mp1) ∈ cands := filterCandsQ9_spec a b c m3 allX2to30 p1 mp1
      (hall_mem p1 hp1_bounds.1 hp1_bounds.2) htry_p1
    have hp2_c : (p2, mp2_3) ∈ cands := filterCandsQ9_spec a b c m3 allX2to30 p2 mp2_3
      (hall_mem p2 hp2_bounds.1 hp2_bounds.2) htry_p2_3
    have hq1_c : (q1, mq1_3) ∈ cands := filterCandsQ9_spec a b c m3 allX2to30 q1 mq1_3
      (hall_mem q1 hq1_bounds.1 hq1_bounds.2) htry_q1_3
    have hq2_c : (q2, mq2_3) ∈ cands := filterCandsQ9_spec a b c m3 allX2to30 q2 mq2_3
      (hall_mem q2 hq2_bounds.1 hq2_bounds.2) htry_q2_3
    -- 4 distinct elements in cands => cands.length ≥ 4!
    have hcands_len : 4 ≤ cands.length := by
      have hsub : ({p1, p2, q1, q2} : Finset ℕ) ⊆ (cands.map Prod.fst).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with hx | hx | hx | hx
        · rw [hx]; exact ⟨(p1, mp1), hp1_c, rfl⟩
        · rw [hx]; exact ⟨(p2, mp2_3), hp2_c, rfl⟩
        · rw [hx]; exact ⟨(q1, mq1_3), hq1_c, rfl⟩
        · rw [hx]; exact ⟨(q2, mq2_3), hq2_c, rfl⟩
      have h4 : ({p1, p2, q1, q2} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; exact ⟨hp2_ne_q1, hp2_ne_q2⟩
        · simp; omega
      calc 4 = ({p1, p2, q1, q2} : Finset ℕ).card := h4.symm
        _ ≤ (cands.map Prod.fst).toFinset.card := Finset.card_le_card hsub
        _ ≤ (cands.map Prod.fst).length := List.toFinset_card_le _
        _ = cands.length := List.length_map _
    -- Split cands at (p1, mp1): p2, q1, q2 ALL appear in suf!
    obtain ⟨pre1, suf1, hcands_eq, hp2_suf1⟩ := filterCandsQ9_order a b c m3 allX2to30 hall_pw
      p1 mp1 p2 mp2_3 hp1_c hp2_c hp12
    change cands = pre1 ++ (p1, mp1) :: suf1 at hcands_eq
    have hq1_suf1 : (q1, mq1_3) ∈ suf1 := by
      obtain ⟨pre', suf', heq', hmem'⟩ := filterCandsQ9_order a b c m3 allX2to30 hall_pw
        p1 mp1 q1 mq1_3 hp1_c hq1_c hpq1
      change cands = pre' ++ (p1, mp1) :: suf' at heq'
      -- Unique occurrence of p1 in cands (since fst is Pairwise <)
      have hpw_c : (cands.map Prod.fst).Pairwise (· < ·) := hall_pw.sublist (filterCandsQ9_fst_sublist _ _ _ _ _)
      have hnodup_c : (cands.map Prod.fst).Nodup := hpw_c.imp (fun h => Nat.ne_of_lt h)
      have hpre_eq : pre1 = pre' := by
        by_contra hne
        have hlen_ne : pre1.length ≠ pre'.length := by
          intro hl
          have h1 := congrArg (List.take pre1.length) (hcands_eq.symm.trans heq')
          rw [List.take_left, hl, List.take_left] at h1
          exact hne h1
        have hnodup_orig : cands.Nodup := List.Nodup.of_map Prod.fst hnodup_c
        have hidx1 : cands[pre1.length]'(by rw [hcands_eq]; simp) = (p1, mp1) := by
          simp [hcands_eq]
        have hidx2 : cands[pre'.length]'(by rw [heq']; simp) = (p1, mp1) := by
          simp [heq']
        have := (List.nodup_iff_injective_getElem.mp hnodup_orig)
          (a₁ := ⟨pre1.length, by rw [hcands_eq]; simp⟩)
          (a₂ := ⟨pre'.length, by rw [heq']; simp⟩) (hidx1.trans hidx2.symm)
        exact hlen_ne (congrArg Fin.val this)
      subst hpre_eq
      have hsuf_eq : suf1 = suf' := by
        have h1 := hcands_eq.symm.trans heq'
        have h2 := List.append_cancel_left h1
        exact (List.cons.inj h2).2
      rw [hsuf_eq]; exact hmem'
    have hq2_suf1 : (q2, mq2_3) ∈ suf1 := by
      obtain ⟨pre', suf', heq', hmem'⟩ := filterCandsQ9_order a b c m3 allX2to30 hall_pw
        p1 mp1 q2 mq2_3 hp1_c hq2_c (by omega)
      change cands = pre' ++ (p1, mp1) :: suf' at heq'
      have hpw_c : (cands.map Prod.fst).Pairwise (· < ·) := hall_pw.sublist (filterCandsQ9_fst_sublist _ _ _ _ _)
      have hnodup_orig : cands.Nodup := List.Nodup.of_map Prod.fst (hpw_c.imp (fun h => Nat.ne_of_lt h))
      have hpre_eq : pre1 = pre' := by
        by_contra hne
        have hlen_ne : pre1.length ≠ pre'.length := by
          intro hl
          have h1 := congrArg (List.take pre1.length) (hcands_eq.symm.trans heq')
          rw [List.take_left, hl, List.take_left] at h1
          exact hne h1
        have hidx1 : cands[pre1.length]'(by rw [hcands_eq]; simp) = (p1, mp1) := by simp [hcands_eq]
        have hidx2 : cands[pre'.length]'(by rw [heq']; simp) = (p1, mp1) := by simp [heq']
        have := (List.nodup_iff_injective_getElem.mp hnodup_orig)
          (a₁ := ⟨pre1.length, by rw [hcands_eq]; simp⟩)
          (a₂ := ⟨pre'.length, by rw [heq']; simp⟩) (hidx1.trans hidx2.symm)
        exact hlen_ne (congrArg Fin.val this)
      subst hpre_eq
      have hsuf_eq : suf1 = suf' := (List.cons.inj (List.append_cancel_left (hcands_eq.symm.trans heq'))).2
      rw [hsuf_eq]; exact hmem'
    -- Now p2, q1, q2 all survive filterCandsQ9 a b c mp1 (suf1.map Prod.fst)!
    obtain ⟨mp2, htry_p2, hmp2⟩ := tryAddBits_of_disjoint_nodup Bp2 mp1 (B0 ++ Ba ++ Bb ++ Bc ++ Bp1) hmp1' hnd_p2 hdisj_p2
    have hmp2' : MaskEq mp2 (B0 ++ Ba ++ Bb ++ Bc ++ Bp1 ++ Bp2) := hmask_cat hmp2
    obtain ⟨mq1_4, htry_q1_4, _⟩ := tryAddBits_of_disjoint_nodup
      [q1, (q1 + 1) % 31, (q1 + a) % 31, (q1 + b) % 31, (q1 + c) % 31] mp1 (B0 ++ Ba ++ Bb ++ Bc ++ Bp1) hmp1'
      (hnd_q1.sublist hsub_q1)
      (fun x hx hmem => hdisj_q1 x (hsub_q1.subset hx) (List.mem_append_left Bp2 hmem))
    obtain ⟨mq2_4, htry_q2_4, _⟩ := tryAddBits_of_disjoint_nodup
      [q2, (q2 + 1) % 31, (q2 + a) % 31, (q2 + b) % 31, (q2 + c) % 31] mp1 (B0 ++ Ba ++ Bb ++ Bc ++ Bp1) hmp1'
      (hnd_q2.sublist hsub_q2)
      (fun x hx hmem => hdisj_q2 x (hsub_q2.subset hx) (List.mem_append_left Bq1 (List.mem_append_left Bp2 hmem)))
    let rem := filterCandsQ9 a b c mp1 (suf1.map Prod.fst)
    have hp2_rem : (p2, mp2) ∈ rem := filterCandsQ9_spec a b c mp1 _ p2 mp2
      (List.mem_map.mpr ⟨(p2, mp2_3), hp2_suf1, rfl⟩) htry_p2
    have hq1_rem : (q1, mq1_4) ∈ rem := filterCandsQ9_spec a b c mp1 _ q1 mq1_4
      (List.mem_map.mpr ⟨(q1, mq1_3), hq1_suf1, rfl⟩) htry_q1_4
    have hq2_rem : (q2, mq2_4) ∈ rem := filterCandsQ9_spec a b c mp1 _ q2 mq2_4
      (List.mem_map.mpr ⟨(q2, mq2_3), hq2_suf1, rfl⟩) htry_q2_4
    have hrem_len : 3 ≤ rem.length := by
      have hsub : ({p2, q1, q2} : Finset ℕ) ⊆ (rem.map Prod.fst).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with hx | hx | hx
        · rw [hx]; exact ⟨(p2, mp2), hp2_rem, rfl⟩
        · rw [hx]; exact ⟨(q1, mq1_4), hq1_rem, rfl⟩
        · rw [hx]; exact ⟨(q2, mq2_4), hq2_rem, rfl⟩
      have h3 : ({p2, q1, q2} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; exact ⟨hp2_ne_q1, hp2_ne_q2⟩
      calc 3 = ({p2, q1, q2} : Finset ℕ).card := h3.symm
        _ ≤ (rem.map Prod.fst).toFinset.card := Finset.card_le_card hsub
        _ ≤ (rem.map Prod.fst).length := List.toFinset_card_le _
        _ = rem.length := List.length_map _
    -- Both q1 and q2 survive filterQCandsQ9 on mp2, and q1 < q2 so q2 appears after q1!
    obtain ⟨mq1, htry_q1, hmq1⟩ := tryAddBits_of_disjoint_nodup Bq1 mp2
      (B0 ++ Ba ++ Bb ++ Bc ++ Bp1 ++ Bp2) hmp2' hnd_q1 hdisj_q1
    have hmq1' : MaskEq mq1 (B0 ++ Ba ++ Bb ++ Bc ++ Bp1 ++ Bp2 ++ Bq1) := hmask_cat hmq1
    obtain ⟨mq2_5, htry_q2_5, _⟩ := tryAddBits_of_disjoint_nodup Bq2 mp2
      (B0 ++ Ba ++ Bb ++ Bc ++ Bp1 ++ Bp2) hmp2' hnd_q2
      (fun x hx hmem => hdisj_q2 x hx (List.mem_append_left Bq1 hmem))
    obtain ⟨mq2, htry_q2, _⟩ := tryAddBits_of_disjoint_nodup Bq2 mq1
      (B0 ++ Ba ++ Bb ++ Bc ++ Bp1 ++ Bp2 ++ Bq1) hmq1' hnd_q2 hdisj_q2
    let qcands := filterQCandsQ9 a b c p1 p2 mp2 rem
    have hq1_qc : (q1, mq1) ∈ qcands := filterQCandsQ9_spec a b c p1 p2 mp2 rem q1 mq1
      ⟨mq1_4, hq1_rem⟩ hp2_ne_q1.symm htry_q1
    have hq2_qc : (q2, mq2_5) ∈ qcands := filterQCandsQ9_spec a b c p1 p2 mp2 rem q2 mq2_5
      ⟨mq2_4, hq2_rem⟩ hp2_ne_q2.symm htry_q2_5
    have hqc_len : 2 ≤ qcands.length := by
      have hsub : ({q1, q2} : Finset ℕ) ⊆ (qcands.map Prod.fst).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with hx | hx
        · rw [hx]; exact ⟨(q1, mq1), hq1_qc, rfl⟩
        · rw [hx]; exact ⟨(q2, mq2_5), hq2_qc, rfl⟩
      have h2 : ({q1, q2} : Finset ℕ).card = 2 := Finset.card_pair (Nat.ne_of_lt hq12)
      calc 2 = ({q1, q2} : Finset ℕ).card := h2.symm
        _ ≤ (qcands.map Prod.fst).toFinset.card := Finset.card_le_card hsub
        _ ≤ (qcands.map Prod.fst).length := List.toFinset_card_le _
        _ = qcands.length := List.length_map _
    -- qcands.map Prod.fst is Pairwise (<), so (q2, mq2_5) appears after (q1, mq1)!
    have hpw_qc : (qcands.map Prod.fst).Pairwise (· < ·) := by
      have h1 : (cands.map Prod.fst).Pairwise (· < ·) := hall_pw.sublist (filterCandsQ9_fst_sublist _ _ _ _ _)
      have h2 : (suf1.map Prod.fst).Pairwise (· < ·) := by
        rw [hcands_eq, List.map_append, List.map_cons] at h1
        exact (List.pairwise_cons.mp (List.pairwise_append.mp h1).2.1).2
      have h3 : (rem.map Prod.fst).Pairwise (· < ·) := h2.sublist (filterCandsQ9_fst_sublist _ _ _ _ _)
      exact h3.sublist (filterQCandsQ9_fst_sublist _ _ _ _ _ _ _)
    have hqc_split : ∃ pre suf, qcands = pre ++ (q1, mq1) :: suf ∧ (q2, mq2_5) ∈ suf := by
      have hgen : ∀ (L : List (ℕ × ℕ)), (L.map Prod.fst).Pairwise (· < ·) →
          (q1, mq1) ∈ L → (q2, mq2_5) ∈ L → q1 < q2 →
          ∃ pre suf, L = pre ++ (q1, mq1) :: suf ∧ (q2, mq2_5) ∈ suf := by
        intro L
        induction L with
        | nil => intro _ h; simp at h
        | cons hd tl ih =>
          intro hpwL h1L h2L hlt'
          rw [List.map_cons, List.pairwise_cons] at hpwL
          rw [List.mem_cons] at h1L h2L
          rcases h1L with rfl | h1tl
          · rcases h2L with heq | h2tl
            · have : q1 = q2 := congrArg Prod.fst heq.symm; omega
            · exact ⟨[], tl, rfl, h2tl⟩
          · rcases h2L with rfl | h2tl
            · have : q2 < q1 := hpwL.1 q1 (List.mem_map_of_mem h1tl); omega
            · obtain ⟨pre, suf, heq, hm⟩ := ih hpwL.2 h1tl h2tl hlt'
              exact ⟨hd :: pre, suf, by simp [heq], hm⟩
      exact hgen qcands hpw_qc hq1_qc hq2_qc hq12
    obtain ⟨preQ, sufQ, hqc_eq, hq2_sufQ⟩ := hqc_split
    -- Unpack the 5 distinct internal cosets
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true, ← ne_eq] at h5_int
    obtain ⟨⟨hi_ab_ac, hi_ab_bc, hi_ab_p, hi_ab_q⟩,
            ⟨hi_ac_bc, hi_ac_p, hi_ac_q⟩,
            ⟨hi_bc_p, hi_bc_q⟩, hi_pq⟩ := h5_int
    -- Finally prove `searchQ9For a = true`, contradicting `searchQ9For_false`!
    have htrue : searchQ9For a = true := by
      rw [searchQ9For, searchQ9ForRange]
      change (match tryAddBits Ba (pow2Small 1) with | none => false | some m1 => _) = true
      rw [htry_a]
      refine searchLoop_true_of_mem (a + 1) (30 - (a + 1)) b (by omega) (by omega) ?_
      rw [searchQ9Body]
      change (match tryAddBits Bb m1 with | none => false | some m2 => _) = true
      rw [htry_b]
      refine searchLoop_true_of_mem (b + 1) (31 - (b + 1)) c (by omega) (by omega) ?_
      have hcond_c : (coset31 (c - a) == coset31 (b - a) || coset31 (c - b) == coset31 (b - a) ||
          coset31 (c - b) == coset31 (c - a)) = false := by
        simp [beq_iff_eq, hi_ab_ac.symm, hi_ab_bc.symm, hi_ac_bc.symm]
      change (if (coset31 (c - a) == coset31 (b - a) || coset31 (c - b) == coset31 (b - a) ||
          coset31 (c - b) == coset31 (c - a)) = true then false else _) = true
      rw [hcond_c, if_neg (by decide)]
      change (match tryAddBits Bc m2 with | none => false | some m3 => _) = true
      rw [htry_c]
      have hnotlt4 : ¬ cands.length < 4 := by omega
      change (if cands.length < 4 then false else checkP1List a b c (coset31 (b - a)) (coset31 (c - a)) (coset31 (c - b)) cands) = true
      rw [if_neg hnotlt4]
      refine checkP1List_true a b c (coset31 (b - a)) (coset31 (c - a)) (coset31 (c - b))
        cands pre1 suf1 p1 mp1 hcands_eq ⟨hrem_len, ?_⟩
      refine checkP2List_true a b c p1 (coset31 (b - a)) (coset31 (c - a)) (coset31 (c - b))
        rem rem p2 mp2 hp2_rem hi_ab_p.symm hi_ac_p.symm hi_bc_p.symm ⟨hqc_len, ?_⟩
      refine checkQ1List_true a b c p1 p2 (coset31 (b - a)) (coset31 (c - a)) (coset31 (c - b))
        (coset31 (p2 - p1)) qcands preQ sufQ q1 mq1 hqc_eq ?_
      exact checkQ2List_true a b c p1 p2 q1 (coset31 (b - a)) (coset31 (c - a)) (coset31 (c - b))
        (coset31 (p2 - p1)) mq1 sufQ q2 mq2_5 mq2 hq2_sufQ
        hi_ab_q.symm hi_ac_q.symm hi_bc_q.symm hi_pq.symm htry_q2
    rw [searchQ9For_false a ha_bounds.1 ha_le15] at htrue
    exact Bool.false_ne_true htrue

end Erdos811
