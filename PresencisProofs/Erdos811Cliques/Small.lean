module

public import PresencisProofs.Erdos811Cliques.Analytic

@[expose] public section

/-!
# Erdős Problem 811: Small Cases `q = 4, 5, 6, 7`

1. Fast pure-kernel bitmask engine (`pow2Small`, `hasBit`, `tryAddBits`, `searchClique`)
   using only GMP-accelerated `Nat` arithmetic (`+`, `/`, `%`, `==`, ZERO `native_decide`).
2. `q = 4` (`K_{13}`): Clemen–Wagner explicit balanced 6-coloring (`arXiv:2303.15476`).
3. `q = 5` (`K_{21}`): New explicit balanced 10-coloring of `K_{21}` avoiding rainbow `K_5`.
4. `q = 6` (`K_{16}`) and `q = 7` (`K_{22}`): Axenovich–Clemen 1-factorizations (`acOddColoring`),
   reduced by translation invariance (`0 ∈ S`) and certified by `searchClique`.
-/

namespace Erdos811

/-! ## Pure-kernel GMP bitmask engine -/

/-- Exact `2 ^ k` for `k ≤ 31` via O(1) pattern matching, falling back to `2 ^ k`. -/
def pow2Small : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144
  | 19 => 524288 | 20 => 1048576 | 21 => 2097152 | 22 => 4194304 | 23 => 8388608
  | 24 => 16777216 | 25 => 33554432 | 26 => 67108864 | 27 => 134217728
  | 28 => 268435456 | 29 => 536870912 | 30 => 1073741824 | 31 => 2147483648
  | n => 2 ^ n

lemma pow2Small_eq (k : ℕ) : pow2Small k = 2 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | n + 32 => rfl

/-- Test bit `k` of `mask` using only fast kernel `Nat.div` and `Nat.mod`. -/
def hasBit (mask k : ℕ) : Bool := (mask / pow2Small k) % 2 == 1

lemma hasBit_zero (k : ℕ) : hasBit 0 k = false := by
  simp [hasBit]

lemma hasBit_add_pow2 {mask c j : ℕ} (h : hasBit mask c = false) :
    hasBit (mask + pow2Small c) j = (decide (j = c) || hasBit mask j) := by
  rw [hasBit, hasBit, pow2Small_eq c, pow2Small_eq j]
  rw [hasBit, pow2Small_eq c] at h
  have hc0 : (mask / 2 ^ c) % 2 = 0 := by
    simp only [beq_eq_false_iff_ne] at h
    have hlt : (mask / 2 ^ c) % 2 < 2 := Nat.mod_lt _ (by omega)
    omega
  have hpos_c : 0 < 2 ^ c := Nat.two_pow_pos c
  have hpos_j : 0 < 2 ^ j := Nat.two_pow_pos j
  rcases lt_trichotomy j c with hlt | rfl | hgt
  · -- j < c: 2^c = 2^j * (2 * 2^(c - j - 1))
    have hsplit : 2 ^ c = 2 ^ j * (2 * 2 ^ (c - j - 1)) := by
      have : j + (1 + (c - j - 1)) = c := by omega
      calc 2 ^ c = 2 ^ (j + (1 + (c - j - 1))) := by rw [this]
        _ = 2 ^ j * (2 ^ 1 * 2 ^ (c - j - 1)) := by rw [pow_add, pow_add]
        _ = 2 ^ j * (2 * 2 ^ (c - j - 1)) := by simp
    have hdiv : (mask + 2 ^ c) / 2 ^ j = mask / 2 ^ j + 2 * 2 ^ (c - j - 1) := by
      rw [hsplit, Nat.add_mul_div_left _ _ hpos_j]
    have hne : j ≠ c := Nat.ne_of_lt hlt
    rw [hdiv, decide_eq_false hne, Bool.false_or, Nat.add_mul_mod_self_left]
  · -- j = c
    rw [decide_eq_true rfl, Bool.true_or]
    have hdiv : (mask + 2 ^ j) / 2 ^ j = mask / 2 ^ j + 1 := by
      have := Nat.add_mul_div_left mask 1 hpos_j
      simpa using this
    rw [hdiv, Nat.add_mod, hc0]
    rfl
  · -- j > c: write mask = q * 2^(c+1) + r; since (mask / 2^c) % 2 = 0, r < 2^c, so r + 2^c < 2^(c+1) ≤ 2^j
    have hne : j ≠ c := Nat.ne_of_gt hgt
    rw [decide_eq_false hne, Bool.false_or]
    -- Show (mask + 2^c) / 2^j = mask / 2^j
    have hdiv_eq : (mask + 2 ^ c) / 2 ^ j = mask / 2 ^ j := by
      have hrem_lt : mask % 2 ^ (c + 1) < 2 ^ c := by
        have h1 : mask % 2 ^ (c + 1) / 2 ^ c = (mask / 2 ^ c) % 2 := by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        have h2 : mask % 2 ^ (c + 1) / 2 ^ c = 0 := by rw [h1, hc0]
        exact (Nat.div_eq_zero_iff_lt hpos_c).mp h2
      have hdvd : 2 ^ (c + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
      have hmask_mod : mask % 2 ^ j + 2 ^ c < 2 ^ j := by
        rcases hdvd with ⟨t, ht⟩
        have ht_pos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · simp at ht
          · exact hpos
        -- mask % (2^(c+1) * t) = 2^(c+1) * q + mask % 2^(c+1) where q < t
        have hq : mask % 2 ^ j / 2 ^ (c + 1) < t := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (c + 1))]
          rw [mul_comm, ← ht]
          exact Nat.mod_lt mask hpos_j
        have hr : (mask % 2 ^ j) % 2 ^ (c + 1) = mask % 2 ^ (c + 1) :=
          Nat.mod_mod_of_dvd mask ⟨t, ht⟩
        have hdecomp := Nat.div_add_mod (mask % 2 ^ j) (2 ^ (c + 1))
        have h2c1 : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [pow_succ]; omega
        nlinarith
      have hdecomp := Nat.div_add_mod mask (2 ^ j)
      have hadd : mask + 2 ^ c = 2 ^ j * (mask / 2 ^ j) + (mask % 2 ^ j + 2 ^ c) := by omega
      rw [hadd, Nat.mul_add_div hpos_j, Nat.div_eq_of_lt hmask_mod, add_zero]
    rw [hdiv_eq]

/-- Invariant: `mask` represents the exact set of colors in `seen`. -/
def MaskEq (mask : ℕ) (seen : List ℕ) : Prop :=
  ∀ c : ℕ, hasBit mask c = true ↔ c ∈ seen

lemma maskEq_zero : MaskEq 0 [] := by
  intro c; simp [hasBit_zero]

lemma maskEq_add {mask c : ℕ} {seen : List ℕ} (hm : MaskEq mask seen) (hnot : c ∉ seen) :
    hasBit mask c = false ∧ MaskEq (mask + pow2Small c) (c :: seen) := by
  have hf : hasBit mask c = false := by
    cases hb : hasBit mask c with
    | false => rfl
    | true => exact absurd ((hm c).mp hb) hnot
  refine ⟨hf, fun j => ?_⟩
  rw [hasBit_add_pow2 hf, Bool.or_eq_true, decide_eq_true_eq, hm j, List.mem_cons]

/-- Sequentially insert a list of colors into `mask`, returning `none` on any duplicate. -/
def tryAddBits : List ℕ → ℕ → Option ℕ
  | [], mask => some mask
  | c :: cs, mask =>
    if hasBit mask c then none else tryAddBits cs (mask + pow2Small c)

lemma tryAddBits_of_disjoint_nodup : ∀ (cs : List ℕ) (mask : ℕ) (seen : List ℕ),
    MaskEq mask seen → cs.Nodup → (∀ c ∈ cs, c ∉ seen) →
    ∃ mask', tryAddBits cs mask = some mask' ∧ MaskEq mask' (cs.reverse ++ seen)
  | [], mask, seen, hm, _, _ => ⟨mask, rfl, by simpa using hm⟩
  | c :: cs, mask, seen, hm, hnodup, hdisj => by
    rw [List.nodup_cons] at hnodup
    obtain ⟨hc_not_cs, hcs_nodup⟩ := hnodup
    have hc_not_seen : c ∉ seen := hdisj c (by simp)
    obtain ⟨hf, hm'⟩ := maskEq_add hm hc_not_seen
    have hdisj' : ∀ x ∈ cs, x ∉ c :: seen := by
      intro x hx hmem
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hxs
      · exact hc_not_cs hx
      · exact hdisj x (List.mem_cons_of_mem c hx) hxs
    obtain ⟨mask', htry, hm''⟩ := tryAddBits_of_disjoint_nodup cs (mask + pow2Small c) (c :: seen)
      hm' hcs_nodup hdisj'
    refine ⟨mask', ?_, ?_⟩
    · simp only [tryAddBits, hf, Bool.false_eq_true, ↓reduceIte]; exact htry
    · simpa [List.reverse_cons, List.append_assoc] using hm''

/-! ## Generic pruned rainbow-clique searcher (for `q = 4, 5, 6, 7`) -/

/-- Try adding vertex `u` against all vertices in `picked`, updating `mask`. -/
def tryAddVertex (col : ℕ → ℕ → ℕ) (u : ℕ) : List ℕ → ℕ → Option ℕ
  | [], mask => some mask
  | v :: vs, mask =>
    let c := col v u
    if hasBit mask c then none else tryAddVertex col u vs (mask + pow2Small c)

lemma tryAddVertex_eq_tryAddBits (col : ℕ → ℕ → ℕ) (u : ℕ) :
    ∀ (picked : List ℕ) (mask : ℕ),
      tryAddVertex col u picked mask = tryAddBits (picked.map (fun v => col v u)) mask
  | [], _ => rfl
  | v :: vs, mask => by
    simp only [tryAddVertex, List.map_cons, tryAddBits]
    split_ifs
    · rfl
    · exact tryAddVertex_eq_tryAddBits col u vs _

/-- Helper loop checking `u ∈ [start, start + fuel)`. -/
def searchLoop (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | u, fuel + 1 => if f u then true else searchLoop f (u + 1) fuel

lemma searchLoop_true_of_mem {f : ℕ → Bool} : ∀ (start fuel u : ℕ),
    start ≤ u → u < start + fuel → f u = true → searchLoop f start fuel = true
  | _, 0, _, h1, h2, _ => by omega
  | start, fuel + 1, u, h1, h2, hfu => by
    simp only [searchLoop]
    by_cases h : start = u
    · subst h; simp [hfu]
    · split_ifs
      · rfl
      · exact searchLoop_true_of_mem (start + 1) fuel u (by omega) (by omega) hfu

/-- Search for `rem` additional strictly increasing vertices in `[start, N)` forming a rainbow
clique together with `picked` (whose internal edge colors are recorded in `mask`). -/
def searchClique (col : ℕ → ℕ → ℕ) (N : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, start, picked, mask =>
    if start + rem < N then
      searchLoop
        (fun u =>
          match tryAddVertex col u picked mask with
          | some mask' => searchClique col N rem (u + 1) (u :: picked) mask'
          | none => false)
        start (N - rem - start)
    else false

/-- All unordered pairs among `verts` have pairwise distinct colors under `col`. -/
def ListRainbow (col : ℕ → ℕ → ℕ) (verts : List ℕ) : Prop :=
  ∀ a ∈ verts, ∀ b ∈ verts, ∀ c ∈ verts, ∀ d ∈ verts,
    a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) → col a b ≠ col c d

/-- Helper: list of all pairwise colors within `picked`. -/
def pairColors (col : ℕ → ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: vs => vs.map (fun w => col w v) ++ pairColors col vs

lemma mem_pairColors_iff (col : ℕ → ℕ → ℕ) (hsymm : ∀ a b, a ≠ b → col a b = col b a) :
    ∀ (picked : List ℕ), picked.Nodup →
      ∀ c, c ∈ pairColors col picked ↔ ∃ a ∈ picked, ∃ b ∈ picked, a ≠ b ∧ col a b = c
  | [], _, c => by simp [pairColors]
  | v :: vs, hnd, c => by
    rw [List.nodup_cons] at hnd
    simp only [pairColors, List.mem_append, List.mem_map, mem_pairColors_iff col hsymm vs hnd.2]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨a, ha, b, hb, hab, rfl⟩)
      · exact ⟨w, List.mem_cons_of_mem v hw, v, List.mem_cons_self, fun h => hnd.1 (h ▸ hw), rfl⟩
      · exact ⟨a, List.mem_cons_of_mem v ha, b, List.mem_cons_of_mem v hb, hab, rfl⟩
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      rw [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · left; exact ⟨b, hb, hsymm b a hab.symm⟩
      · left; exact ⟨a, ha, rfl⟩
      · right; exact ⟨a, ha, b, hb, hab, rfl⟩

lemma searchClique_true_of_rainbow (col : ℕ → ℕ → ℕ) (hsymm : ∀ a b, a ≠ b → col a b = col b a)
    (N : ℕ) :
    ∀ (rem : ℕ) (rest picked : List ℕ) (start mask : ℕ),
      rest.length = rem →
      rest.Pairwise (· < ·) →
      (∀ u ∈ rest, start ≤ u ∧ u < N) →
      (∀ u ∈ rest, ∀ v ∈ picked, v < u) →
      picked.Nodup →
      MaskEq mask (pairColors col picked) →
      ListRainbow col (rest ++ picked) →
      searchClique col N rem start picked mask = true
  | 0, [], _, _, _, _, _, _, _, _, _, _ => rfl
  | 0, _ :: _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | rem + 1, [], _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | rem + 1, u :: us, picked, start, mask, hlen, hpw, hbounds, hlt_picked, hpnd, hm, hrb => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.pairwise_cons] at hpw
    obtain ⟨hu_lt_us, hus_pw⟩ := hpw
    have hu_bounds : start ≤ u ∧ u < N := hbounds u (by simp)
    -- Bound u + rem < N because u :: us is strictly increasing of length rem + 1 inside [0, N)
    have h_u_rem : u + rem < N := by
      have hstep : ∀ (k : ℕ) (xs : List ℕ) (m : ℕ),
          m < N → xs.length = k → xs.Pairwise (· < ·) → (∀ x ∈ xs, m < x ∧ x < N) → m + k < N := by
        intro k
        induction k with
        | zero =>
          intro xs m hm h1 _ _
          cases xs with
          | nil => omega
          | cons _ _ => simp at h1
        | succ k' ih =>
          intro xs m _ h1 h2 h3
          cases xs with
          | nil => simp at h1
          | cons x xs' =>
            simp only [List.length_cons, Nat.succ.injEq] at h1
            rw [List.pairwise_cons] at h2
            have hx := h3 x (by simp)
            have hrec := ih xs' x hx.2 h1 h2.2 (fun y hy => ⟨h2.1 y hy, (h3 y (List.mem_cons_of_mem x hy)).2⟩)
            omega
      exact hstep rem us u hu_bounds.2 hlen hus_pw
        (fun x hx => ⟨hu_lt_us x hx, (hbounds x (List.mem_cons_of_mem u hx)).2⟩)
    have hstart_rem : start + rem < N := by omega
    simp only [searchClique, if_pos hstart_rem]
    refine searchLoop_true_of_mem start (N - rem - start) u hu_bounds.1 (by omega) ?_
    -- Show tryAddVertex col u picked mask = some mask' with MaskEq mask' (pairColors col (u :: picked))
    have hmap_nodup : (picked.map (fun v => col v u)).Nodup := by
      rw [List.nodup_map_iff_inj_on hpnd]
      intro v₁ hv₁ v₂ hv₂ hcol_eq
      by_contra h12
      have hv1u : v₁ ≠ u := Nat.ne_of_lt (hlt_picked u (by simp) v₁ hv₁)
      have hv2u : v₂ ≠ u := Nat.ne_of_lt (hlt_picked u (by simp) v₂ hv₂)
      have hne_s : s(v₁, u) ≠ s(v₂, u) := by
        intro hs; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h', _⟩ | ⟨h', _⟩
        · exact h12 h'
        · exact hv1u h'
      exact hrb v₁ (List.mem_append_right _ hv₁) u (List.mem_append_left _ (by simp))
        v₂ (List.mem_append_right _ hv₂) u (List.mem_append_left _ (by simp))
        hv1u hv2u hne_s hcol_eq
    have hmap_disj : ∀ c ∈ picked.map (fun v => col v u), c ∉ pairColors col picked := by
      intro c hc hmem
      rcases List.mem_map.mp hc with ⟨v, hv, rfl⟩
      rw [mem_pairColors_iff col hsymm picked hpnd] at hmem
      obtain ⟨a, ha, b, hb, hab, hcol_eq⟩ := hmem
      have hvu : v ≠ u := Nat.ne_of_lt (hlt_picked u (by simp) v hv)
      have hau : a ≠ u := Nat.ne_of_lt (hlt_picked u (by simp) a ha)
      have hbu : b ≠ u := Nat.ne_of_lt (hlt_picked u (by simp) b hb)
      have hne_s : s(v, u) ≠ s(a, b) := by
        intro hs; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact hbu h'.symm
        · exact hau h'.symm
      exact hrb v (List.mem_append_right _ hv) u (List.mem_append_left _ (by simp))
        a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)
        hvu hab hne_s hcol_eq.symm
    obtain ⟨mask', htry, hm'⟩ := tryAddBits_of_disjoint_nodup (picked.map (fun v => col v u))
      mask (pairColors col picked) hm hmap_nodup hmap_disj
    rw [tryAddVertex_eq_tryAddBits, htry]
    have hm_up : MaskEq mask' (pairColors col (u :: picked)) := by
      intro c
      rw [hm' c]
      simp [pairColors]
    have hu_not_p : u ∉ picked := fun h => Nat.lt_irrefl u (hlt_picked u (by simp) u h)
    have hrb' : ListRainbow col (us ++ u :: picked) := by
      intro a ha b hb c hc d hd hab hcd hne
      have hmem_equiv : ∀ x, x ∈ us ++ u :: picked → x ∈ (u :: us) ++ picked := by
        intro x hx; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      exact hrb a (hmem_equiv a ha) b (hmem_equiv b hb) c (hmem_equiv c hc) d (hmem_equiv d hd)
        hab hcd hne
    exact searchClique_true_of_rainbow col hsymm N rem us (u :: picked) (u + 1) mask' hlen hus_pw
      (fun x hx => ⟨hu_lt_us x hx, (hbounds x (List.mem_cons_of_mem u hx)).2⟩)
      (fun x hx v hv => by
        rw [List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hu_lt_us x hx
        · exact hlt_picked x (List.mem_cons_of_mem u hx) v hv)
      (List.nodup_cons.mpr ⟨hu_not_p, hpnd⟩) hm_up hrb'

/-- Soundness wrapper: if `searchClique col N q 0 [] 0 = false`, then `C : SymColoring (Fin N) m`
matching `col` has `NoRainbowClique q`. -/
theorem noRainbowClique_of_searchClique_false {N m q : ℕ}
    (C : SymColoring (Fin N) m) (col : ℕ → ℕ → ℕ)
    (hsymm : ∀ a b, a ≠ b → col a b = col b a)
    (hmatch : ∀ u v : Fin N, u ≠ v → (C.col u v).val = col u.val v.val)
    (hfalse : searchClique col N q 0 [] 0 = false) :
    C.NoRainbowClique q := by
  intro S hS
  by_contra hrb
  push_neg at hrb
  -- Sort S.image Fin.val into a strictly increasing List ℕ of length q
  let T : Finset ℕ := S.image Fin.val
  have hT_card : T.card = q := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hS]
  let L : List ℕ := T.sort (· ≤ ·)
  have hL_len : L.length = q := by rw [Finset.length_sort, hT_card]
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ T := fun x => Finset.mem_sort _
  have hL_pw : L.Pairwise (· < ·) := by
    have h1 := T.pairwise_sort (· ≤ ·)
    have h2 := T.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq =>
        Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h2) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      omega)
  have hL_bounds : ∀ u ∈ L, 0 ≤ u ∧ u < N := by
    intro u hu
    rw [hL_mem] at hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    exact ⟨Nat.zero_le _, x.isLt⟩
  have hL_rb : ListRainbow col (L ++ []) := by
    simp only [List.append_nil]
    intro a ha b hb c hc d hd hab hcd hne_s hcol_eq
    rw [hL_mem] at ha hb hc hd
    rcases Finset.mem_image.mp ha with ⟨fa, hfa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨fb, hfb, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨fc, hfc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨fd, hfd, rfl⟩
    have hfab : fa ≠ fb := fun h => hab (congrArg Fin.val h)
    have hfcd : fc ≠ fd := fun h => hcd (congrArg Fin.val h)
    have hne_fs : s(fa, fb) ≠ s(fc, fd) := by
      intro hs; apply hne_s; rw [Sym2.eq_iff] at hs ⊢
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    have hCeq : C.col fa fb = C.col fc fd := by
      ext
      rw [hmatch fa fb hfab, hmatch fc fd hfcd, hcol_eq]
    exact hrb fa hfa fb hfb fc hfc fd hfd hfab hfcd hne_fs hCeq
  have htrue := searchClique_true_of_rainbow col hsymm N q L [] 0 0 hL_len hL_pw hL_bounds
    (by simp) List.nodup_nil maskEq_zero hL_rb
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-! ## Case 4: `q = 4` (`K_{13}`, Clemen–Wagner [ClWa23]) -/

/-- Clemen–Wagner balanced 6-coloring of `K_{13}` (`0`-indexed colors in `0..5`). -/
def cwRow : ℕ → Array ℕ
  | 0  => #[0, 1, 4, 3, 0, 2, 2, 5, 3, 1, 5, 4, 0]
  | 1  => #[1, 0, 2, 5, 4, 5, 3, 0, 2, 0, 3, 4, 1]
  | 2  => #[4, 2, 0, 4, 3, 1, 5, 2, 0, 5, 1, 0, 3]
  | 3  => #[3, 5, 4, 0, 1, 3, 4, 1, 0, 2, 2, 0, 5]
  | 4  => #[0, 4, 3, 1, 0, 2, 0, 5, 1, 4, 3, 5, 2]
  | 5  => #[2, 5, 1, 3, 2, 0, 0, 3, 4, 5, 4, 1, 0]
  | 6  => #[2, 3, 5, 4, 0, 0, 0, 1, 4, 3, 1, 5, 2]
  | 7  => #[5, 0, 2, 1, 5, 3, 1, 0, 2, 4, 0, 3, 4]
  | 8  => #[3, 2, 0, 0, 1, 4, 4, 2, 0, 3, 5, 1, 5]
  | 9  => #[1, 0, 5, 2, 4, 5, 3, 4, 3, 0, 0, 2, 1]
  | 10 => #[5, 3, 1, 2, 3, 4, 1, 0, 5, 0, 0, 2, 4]
  | 11 => #[4, 4, 0, 0, 5, 1, 5, 3, 1, 2, 2, 0, 3]
  | _  => #[0, 1, 3, 5, 2, 0, 2, 4, 5, 1, 4, 3, 0]

def cwColNat (u v : ℕ) : ℕ :=
  if u < 13 ∧ v < 13 then (cwRow u).getD v 0 else 0

lemma cwColNat_lt (u v : Fin 13) : cwColNat u.val v.val < 6 := by
  revert u v; decide

lemma cwColNat_symm (u v : ℕ) : cwColNat u v = cwColNat v u := by
  by_cases h : u < 13 ∧ v < 13
  · have h' : ∀ a b : Fin 13, cwColNat a.val b.val = cwColNat b.val a.val := by decide
    exact h' ⟨u, h.1⟩ ⟨v, h.2⟩
  · have h2 : ¬ (v < 13 ∧ u < 13) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [cwColNat, h, h2]

def cwColoring : SymColoring (Fin 13) (Nat.choose 4 2) where
  col u v := ⟨cwColNat u.val v.val, cwColNat_lt u v⟩
  symm u v _ := by ext; exact cwColNat_symm u.val v.val

lemma cwColoring_isRegular : cwColoring.IsRegular 2 := by
  unfold SymColoring.IsRegular; decide

lemma cw_search_false : searchClique cwColNat 13 4 0 [] 0 = false := by
  decide

/-- **Case 4 (`q = 4`):** `K_4` does not have the rainbow property. -/
theorem not_hasRainbowProperty_4 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) := by
  apply no_rainbow_property_of_base (q := 4) (V := Fin 13) (C := cwColoring) (by omega)
  · simp
  · decide
  · have hdiv : (Fintype.card (Fin 13) - 1) / Nat.choose 4 2 = 2 := by decide
    rw [hdiv]
    exact cwColoring_isRegular
  · exact noRainbowClique_of_searchClique_false cwColoring cwColNat
      (fun a b _ => cwColNat_symm a b) (fun _ _ _ => rfl) cw_search_false

/-! ## Case 5: `q = 5` (`K_{21}`, new explicit balanced 10-coloring) -/

/-- Explicit balanced 10-coloring of `K_{21}` avoiding rainbow `K_5`. -/
def k21Row : ℕ → Array ℕ
  | 0  => #[0, 9, 0, 6, 1, 5, 9, 2, 3, 6, 4, 5, 8, 7, 1, 0, 8, 3, 2, 7, 4]
  | 1  => #[9, 0, 1, 4, 0, 4, 8, 0, 2, 7, 3, 1, 7, 6, 5, 2, 6, 5, 3, 8, 9]
  | 2  => #[0, 1, 0, 9, 8, 9, 3, 6, 4, 8, 6, 7, 3, 5, 4, 2, 7, 0, 2, 1, 5]
  | 3  => #[6, 4, 9, 0, 3, 3, 7, 4, 9, 5, 1, 5, 7, 2, 0, 1, 2, 0, 8, 8, 6]
  | 4  => #[1, 0, 8, 3, 0, 7, 2, 7, 5, 2, 9, 1, 8, 5, 3, 4, 9, 6, 0, 6, 4]
  | 5  => #[5, 4, 9, 3, 7, 0, 1, 0, 3, 1, 8, 4, 2, 0, 6, 8, 6, 9, 7, 5, 2]
  | 6  => #[9, 8, 3, 7, 2, 1, 0, 5, 8, 9, 5, 2, 6, 4, 1, 4, 0, 7, 6, 3, 0]
  | 7  => #[2, 0, 6, 4, 7, 0, 5, 0, 6, 9, 1, 4, 5, 8, 3, 3, 1, 8, 9, 2, 7]
  | 8  => #[3, 2, 4, 9, 5, 3, 8, 6, 0, 0, 8, 7, 9, 4, 7, 1, 0, 5, 1, 6, 2]
  | 9  => #[6, 7, 8, 5, 2, 1, 9, 9, 0, 0, 4, 8, 2, 3, 7, 5, 4, 3, 0, 1, 6]
  | 10 => #[4, 3, 6, 1, 9, 8, 5, 1, 8, 4, 0, 3, 9, 7, 5, 6, 2, 2, 7, 0, 0]
  | 11 => #[5, 1, 7, 5, 1, 4, 2, 4, 7, 8, 3, 0, 0, 9, 2, 8, 3, 6, 6, 0, 9]
  | 12 => #[8, 7, 3, 7, 8, 2, 6, 5, 9, 2, 9, 0, 0, 1, 0, 6, 4, 1, 5, 4, 3]
  | 13 => #[7, 6, 5, 2, 5, 0, 4, 8, 4, 3, 7, 9, 1, 0, 6, 0, 9, 8, 3, 2, 1]
  | 14 => #[1, 5, 4, 0, 3, 6, 1, 3, 7, 7, 5, 2, 0, 6, 0, 9, 8, 2, 4, 9, 8]
  | 15 => #[0, 2, 2, 1, 4, 8, 4, 3, 1, 5, 6, 8, 6, 0, 9, 0, 3, 9, 5, 7, 7]
  | 16 => #[8, 6, 7, 2, 9, 6, 0, 1, 0, 4, 2, 3, 4, 9, 8, 3, 0, 7, 1, 5, 5]
  | 17 => #[3, 5, 0, 0, 6, 9, 7, 8, 5, 3, 2, 6, 1, 8, 2, 9, 7, 0, 4, 4, 1]
  | 18 => #[2, 3, 2, 8, 0, 7, 6, 9, 1, 0, 7, 6, 5, 3, 4, 5, 1, 4, 0, 9, 8]
  | 19 => #[7, 8, 1, 8, 6, 5, 3, 2, 6, 1, 0, 0, 4, 2, 9, 7, 5, 4, 9, 0, 3]
  | _  => #[4, 9, 5, 6, 4, 2, 0, 7, 2, 6, 0, 9, 3, 1, 8, 7, 5, 1, 8, 3, 0]

def k21ColNat (u v : ℕ) : ℕ :=
  if u < 21 ∧ v < 21 then (k21Row u).getD v 0 else 0

lemma k21ColNat_lt (u v : Fin 21) : k21ColNat u.val v.val < 10 := by
  revert u v; decide

lemma k21ColNat_symm (u v : ℕ) : k21ColNat u v = k21ColNat v u := by
  by_cases h : u < 21 ∧ v < 21
  · have h' : ∀ a b : Fin 21, k21ColNat a.val b.val = k21ColNat b.val a.val := by decide
    exact h' ⟨u, h.1⟩ ⟨v, h.2⟩
  · have h2 : ¬ (v < 21 ∧ u < 21) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [k21ColNat, h, h2]

def k21Coloring : SymColoring (Fin 21) (Nat.choose 5 2) where
  col u v := ⟨k21ColNat u.val v.val, k21ColNat_lt u v⟩
  symm u v _ := by ext; exact k21ColNat_symm u.val v.val

lemma k21Coloring_isRegular : k21Coloring.IsRegular 2 := by
  unfold SymColoring.IsRegular; decide

lemma k21_search_false : searchClique k21ColNat 21 5 0 [] 0 = false := by
  decide

/-- **Case 5 (`q = 5`):** `K_5` does not have the rainbow property. -/
theorem not_hasRainbowProperty_5 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 5)) := by
  apply no_rainbow_property_of_base (q := 5) (V := Fin 21) (C := k21Coloring) (by omega)
  · simp
  · decide
  · have hdiv : (Fintype.card (Fin 21) - 1) / Nat.choose 5 2 = 2 := by decide
    rw [hdiv]
    exact k21Coloring_isRegular
  · exact noRainbowClique_of_searchClique_false k21Coloring k21ColNat
      (fun a b _ => k21ColNat_symm a b) (fun _ _ _ => rfl) k21_search_false

/-! ## Case 6: `q = 6` (`K_{16}`) and `q = 7` (`K_{22}`) via Axenovich–Clemen + translation -/

/-- Nat-indexed version of `acOddColoring l` on `{0, ..., l}` (`0..l-1` = `ZMod l`, `l` = `none`). -/
def acColNat (l u v : ℕ) : ℕ :=
  if u == l then (2 * v) % l
  else if v == l then (2 * u) % l
  else (u + v) % l

lemma acColNat_symm (l u v : ℕ) : acColNat l u v = acColNat l v u := by
  simp only [acColNat]
  by_cases hu : u = l <;> by_cases hv : v = l
  · subst hu; subst hv; simp
  · subst hu; simp [hv]
  · subst hv; simp [hu]
  · simp [hu, hv, add_comm]

/-- Translation invariance for `acOddColoring l`: if `searchClique (acColNat l) (l + 1) (q - 1) 1 [0] 0 = false`,
then `acOddColoring l` has `NoRainbowClique q` (for `q ≥ 2`, `l ≥ 2`). -/
theorem acOddColoring_noRainbow_of_search {l q : ℕ} (hl : 2 ≤ l) (hq : 2 ≤ q)
    (hfalse : searchClique (acColNat l) (l + 1) (q - 1) 1 [0] 0 = false) :
    letI : NeZero l := ⟨by omega⟩
    (acOddColoring l).NoRainbowClique q := by
  haveI : NeZero l := ⟨by omega⟩
  intro S hS
  by_contra hrb
  push_neg at hrb
  -- Pick some element `some t ∈ S` (exists since S.card = q ≥ 2 > 1 = ({none}).card)
  have hex : ∃ t : ZMod l, some t ∈ S := by
    by_contra hall
    push_neg at hall
    have hsub : S ⊆ {none} := by
      intro x hx
      cases x with
      | none => simp
      | some t => exact absurd hx (hall t)
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨t, ht⟩ := hex
  -- Shift every vertex by `-t` (keeping `none` fixed): preserves distinctness of colors!
  let shift : Option (ZMod l) → Option (ZMod l)
    | none => none
    | some a => some (a - t)
  have hshift_inj : Function.Injective shift := by
    intro x y hxy
    cases x <;> cases y <;> simp [shift] at hxy ⊢
    linear_combination hxy
  -- Map `Option (ZMod l)` to `{0..l}` (`some a ↦ a.val`, `none ↦ l`)
  let toNat : Option (ZMod l) → ℕ
    | none => l
    | some a => a.val
  have htoNat_inj : Function.Injective toNat := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b => simp [toNat] at hxy; exact absurd hxy.symm (Nat.ne_of_lt (ZMod.val_lt b))
    | some a =>
      cases y with
      | none => simp [toNat] at hxy; exact absurd hxy (Nat.ne_of_lt (ZMod.val_lt a))
      | some b => simp [toNat] at hxy; exact congrArg some (ZMod.val_injective l hxy)
  let S' := S.image shift
  have hS'_card : S'.card = q := by rw [Finset.card_image_of_injective _ hshift_inj, hS]
  have h0_mem : some (0 : ZMod l) ∈ S' := by
    rw [Finset.mem_image]; exact ⟨some t, ht, by simp [shift]⟩
  -- Build sorted list of `T = (S'.erase (some 0)).image toNat` (length q - 1, all in [1, l])
  let T : Finset ℕ := (S'.erase (some 0)).image toNat
  have hT_card : T.card = q - 1 := by
    rw [Finset.card_image_of_injective _ htoNat_inj, Finset.card_erase_of_mem h0_mem, hS'_card]
  let L : List ℕ := T.sort (· ≤ ·)
  have hL_len : L.length = q - 1 := by rw [Finset.length_sort, hT_card]
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ T := fun x => Finset.mem_sort _
  have hL_pw : L.Pairwise (· < ·) := by
    have h1 := T.pairwise_sort (· ≤ ·)
    have h2 := T.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq =>
        Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h2) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      omega)
  have hL_bounds : ∀ u ∈ L, 1 ≤ u ∧ u < l + 1 := by
    intro u hu
    rw [hL_mem] at hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hxne : x ≠ some 0 := (Finset.mem_erase.mp hx).1
    cases x with
    | none => simp [toNat]; omega
    | some a =>
      have ha0 : a ≠ 0 := fun h => hxne (congrArg some h)
      have hv0 : a.val ≠ 0 := fun h => ha0 (ZMod.val_injective l (by simpa using h))
      have hvlt := ZMod.val_lt a
      simp only [toNat]; omega
  -- Key color bridge: `acColNat l (toNat (shift x)) (toNat (shift y)) = ((col x y) - 2*t).val`
  have hcol_bridge : ∀ x y : Option (ZMod l),
      x ≠ y →
      ((acColNat l (toNat (shift x)) (toNat (shift y)) : ℕ) : ZMod l) =
        (((acOddColoring l).col x y).val : ZMod l) - (t + t) := by
    intro x y _
    cases x with
    | none =>
      cases y with
      | none => simp at *
      | some b =>
        have hblt : (b - t).val < l := ZMod.val_lt _
        have hne : (b - t).val ≠ l := Nat.ne_of_lt hblt
        simp only [shift, toNat, acColNat, beq_self_eq_true, ↓reduceIte, acOddColoring, zmodToFin]
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
    | some a =>
      cases y with
      | none =>
        have halt : (a - t).val < l := ZMod.val_lt _
        have hne : (a - t).val ≠ l := Nat.ne_of_lt halt
        simp only [shift, toNat, acColNat, beq_iff_eq, hne, ↓reduceIte, acOddColoring, zmodToFin]
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      | some b =>
        have hnea : (a - t).val ≠ l := Nat.ne_of_lt (ZMod.val_lt _)
        have hneb : (b - t).val ≠ l := Nat.ne_of_lt (ZMod.val_lt _)
        simp only [shift, toNat, acColNat, beq_iff_eq, hnea, hneb, ↓reduceIte, acOddColoring, zmodToFin]
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
  have hL_rb : ListRainbow (acColNat l) (L ++ [0]) := by
    intro a ha b hb c hc d hd hab hcd hne_s hcol_eq
    have get_orig : ∀ u, u ∈ L ++ [0] → ∃ x ∈ S, toNat (shift x) = u := by
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with huL | rfl
      · rw [hL_mem] at huL
        rcases Finset.mem_image.mp huL with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_erase.mp hy).2 with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · exact ⟨some t, ht, by simp [shift, toNat]⟩
    obtain ⟨xa, hxa, rfl⟩ := get_orig a ha
    obtain ⟨xb, hxb, rfl⟩ := get_orig b hb
    obtain ⟨xc, hxc, rfl⟩ := get_orig c hc
    obtain ⟨xd, hxd, rfl⟩ := get_orig d hd
    have hxab : xa ≠ xb := fun h => hab (by rw [h])
    have hxcd : xc ≠ xd := fun h => hcd (by rw [h])
    have hne_xs : s(xa, xb) ≠ s(xc, xd) := by
      intro hs; apply hne_s; rw [Sym2.eq_iff] at hs ⊢
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    have hz1 := hcol_bridge xa xb hxab
    have hz2 := hcol_bridge xc xd hxcd
    have hzeq : (((acOddColoring l).col xa xb).val : ZMod l) =
        (((acOddColoring l).col xc xd).val : ZMod l) := by
      have hcast : ((acColNat l (toNat (shift xa)) (toNat (shift xb)) : ℕ) : ZMod l) =
          ((acColNat l (toNat (shift xc)) (toNat (shift xd)) : ℕ) : ZMod l) := by rw [hcol_eq]
      rw [hz1, hz2] at hcast
      linear_combination hcast
    have hCeq : (acOddColoring l).col xa xb = (acOddColoring l).col xc xd := by
      ext
      have h1 : (((acOddColoring l).col xa xb).val : ZMod l).val = ((acOddColoring l).col xa xb).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((acOddColoring l).col xa xb).isLt]
      have h2 : (((acOddColoring l).col xc xd).val : ZMod l).val = ((acOddColoring l).col xc xd).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((acOddColoring l).col xc xd).isLt]
      rw [← h1, ← h2, hzeq]
    exact hrb xa hxa xb hxb xc hxc xd hxd hxab hxcd hne_xs hCeq
  have htrue := searchClique_true_of_rainbow (acColNat l) (fun a b _ => acColNat_symm l a b)
    (l + 1) (q - 1) L [0] 1 0 hL_len hL_pw hL_bounds
    (fun u hu v hv => by simp only [List.mem_singleton] at hv; subst hv; exact (hL_bounds u hu).1)
    (List.nodup_singleton 0) (by simpa [pairColors] using maskEq_zero) hL_rb
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

lemma ac_q6_search_false : searchClique (acColNat 15) 16 5 1 [0] 0 = false := by
  decide

lemma ac_q7_search_false : searchClique (acColNat 21) 22 6 1 [0] 0 = false := by
  decide

/-- **Case 6a (`q = 6`):** `K_6` does not have the rainbow property. -/
theorem not_hasRainbowProperty_6 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 6)) := by
  apply no_rainbow_property_of_base (q := 6) (V := Option (ZMod 15)) (C := acOddColoring 15) (by omega)
  · simp [Fintype.card_option, ZMod.card]
  · decide
  · have hdiv : (Fintype.card (Option (ZMod 15)) - 1) / Nat.choose 6 2 = 1 := by decide
    rw [hdiv]
    exact acOddColoring_isRegular 15 (by omega) ⟨7, by omega⟩
  · exact acOddColoring_noRainbow_of_search (by decide) (by omega) ac_q6_search_false

/-- **Case 6b (`q = 7`):** `K_7` does not have the rainbow property. -/
theorem not_hasRainbowProperty_7 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 7)) := by
  apply no_rainbow_property_of_base (q := 7) (V := Option (ZMod 21)) (C := acOddColoring 21) (by omega)
  · simp [Fintype.card_option, ZMod.card]
  · decide
  · have hdiv : (Fintype.card (Option (ZMod 21)) - 1) / Nat.choose 7 2 = 1 := by decide
    rw [hdiv]
    exact acOddColoring_isRegular 21 (by omega) ⟨10, by omega⟩
  · exact acOddColoring_noRainbow_of_search (by decide) (by omega) ac_q7_search_false

end Erdos811
