module

public import Mathlib

@[expose] public section

/-!
# Unconditional `Ω(N^{5/8})` Lower Bound for Linek's 1989 Problem

Matching `FormalConjectures/Arxiv/2311.15334/LinekProblem.lean`, for any finite simple graph `G`,
let `indepCount G` be the number of independent vertex sets of `G` (including the empty set).
Chan, Heilman, and Panova (arXiv:2604.19094, April 2026) proved `≫ N^{0.1966}` unconditionally
and `≫ N^{1/2}` assuming Hensley's conjecture.

We prove unconditionally, via an elementary 5-branch caterpillar grammar and pure-rational
weights `w_k` summing to `1` with `w_k^4 * C_k^5 ≤ 1`, that for every `N : ℕ` with `84 ≤ N`,
  `((N : ℝ) / 84) ^ 5 ≤ ((treeIndepCountsUpTo N).card : ℝ) ^ 8`,
and hence
  `(1 / 16 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 8) ≤ ((treeIndepCountsUpTo N).card : ℝ)`.
-/

namespace LinekLowerBound

open SimpleGraph Finset

noncomputable def indepCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Finset V // G.IsIndepSet (s : Set V)}

noncomputable def treeIndepCountsUpTo (N : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.Icc 1 N).filter fun n =>
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)), T.IsTree ∧ indepCount T = n

section CaterpillarConstruction

open scoped Classical

def catOrder : List (Fin 5) → ℕ
  | [] => 1
  | k :: w => catOrder w + (k.val + 1)

lemma catOrder_pos (w : List (Fin 5)) : 0 < catOrder w := by
  induction w with
  | nil => decide
  | cons k w _ => simp [catOrder]

def catAdj : (w : List (Fin 5)) → Fin (catOrder w) → Fin (catOrder w) → Prop
  | [], _, _ => False
  | k :: w, u, v =>
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ k.val + 1) ∨
    (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ k.val + 1) ∨
    ∃ (hu : k.val + 1 ≤ u.val) (hv : k.val + 1 ≤ v.val),
      catAdj w ⟨u.val - (k.val + 1), by have := u.isLt; simp [catOrder] at this; omega⟩
               ⟨v.val - (k.val + 1), by have := v.isLt; simp [catOrder] at this; omega⟩

lemma catAdj_symm (w : List (Fin 5)) : ∀ u v, catAdj w u v → catAdj w v u := by
  induction w with
  | nil => intro u v h; exact h
  | cons k w ih =>
    intro u v h
    rcases h with h1 | h2 | ⟨hu, hv, h3⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨hv, hu, ih _ _ h3⟩)

lemma catAdj_loopless (w : List (Fin 5)) : ∀ u, ¬ catAdj w u u := by
  induction w with
  | nil => intro u h; exact h
  | cons k w ih =>
    intro u h
    rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨hu, _, h3⟩
    · omega
    · omega
    · exact ih _ h3

def catGraph (w : List (Fin 5)) : SimpleGraph (Fin (catOrder w)) where
  Adj := catAdj w
  symm := ⟨catAdj_symm w⟩
  loopless := ⟨catAdj_loopless w⟩

def evalWord : List (Fin 5) → ℕ × ℕ
  | [] => (1, 1)
  | k :: w =>
    let p := evalWord w
    (p.2, 2 ^ k.val * (p.1 + p.2))

lemma evalWord_pos (w : List (Fin 5)) :
    0 < (evalWord w).1 ∧ (evalWord w).1 ≤ (evalWord w).2 := by
  induction w with
  | nil => simp [evalWord]
  | cons k w ih =>
    simp only [evalWord]
    have hpow : 1 ≤ 2 ^ k.val := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (evalWord w).2 ≤ (evalWord w).1 + (evalWord w).2 := Nat.le_add_left _ _
    have h2 : (evalWord w).1 + (evalWord w).2 ≤ 2 ^ k.val * ((evalWord w).1 + (evalWord w).2) :=
      Nat.le_mul_of_pos_left _ hpow
    exact ⟨by omega, le_trans h1 h2⟩

lemma evalWord_strict_of_cons (k : Fin 5) (w : List (Fin 5)) :
    2 ^ k.val * (evalWord (k :: w)).1 < (evalWord (k :: w)).2 ∧
    (evalWord (k :: w)).2 ≤ 2 ^ (k.val + 1) * (evalWord (k :: w)).1 := by
  obtain ⟨hpos, hle⟩ := evalWord_pos w
  simp only [evalWord]
  constructor
  · have hpow : 0 < 2 ^ k.val := by positivity
    nlinarith
  · calc 2 ^ k.val * ((evalWord w).1 + (evalWord w).2)
      _ ≤ 2 ^ k.val * (2 * (evalWord w).2) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (k.val + 1) * (evalWord w).2 := by rw [pow_succ]; ring

lemma evalWord_injective : Function.Injective evalWord := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 h
    cases w2 with
    | nil => rfl
    | cons k w2 =>
      have ⟨hlt, _⟩ := evalWord_strict_of_cons k w2
      have hpow : 1 ≤ 2 ^ k.val := Nat.one_le_pow _ _ (by norm_num)
      rw [← h] at hlt
      simp only [evalWord] at hlt
      nlinarith
  | cons k1 w1 ih =>
    intro w2 h
    cases w2 with
    | nil =>
      have ⟨hlt, _⟩ := evalWord_strict_of_cons k1 w1
      have hpow : 1 ≤ 2 ^ k1.val := Nat.one_le_pow _ _ (by norm_num)
      rw [h] at hlt
      simp only [evalWord] at hlt
      nlinarith
    | cons k2 w2 =>
      have ⟨h1_lo, h1_hi⟩ := evalWord_strict_of_cons k1 w1
      have ⟨h2_lo, h2_hi⟩ := evalWord_strict_of_cons k2 w2
      rw [h] at h1_lo h1_hi
      have hk : k1 = k2 := by
        by_contra hne
        have hne_val : k1.val ≠ k2.val := fun hv => hne (Fin.ext hv)
        have hpos1 : 0 < (evalWord (k2 :: w2)).1 := (evalWord_pos (k2 :: w2)).1
        rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
        · have hpow_le : 2 ^ (k1.val + 1) ≤ 2 ^ k2.val := Nat.pow_le_pow_right (by norm_num) hlt
          nlinarith
        · have hpow_le : 2 ^ (k2.val + 1) ≤ 2 ^ k1.val := Nat.pow_le_pow_right (by norm_num) hgt
          nlinarith
      subst hk
      have hp : evalWord w1 = evalWord w2 := by
        simp only [evalWord, Prod.mk.injEq] at h
        have h2 : (evalWord w1).2 = (evalWord w2).2 := h.1
        have hpow : 0 < 2 ^ k1.val := by positivity
        have hsum : (evalWord w1).1 + (evalWord w1).2 = (evalWord w2).1 + (evalWord w2).2 :=
          Nat.eq_of_mul_eq_mul_left hpow h.2
        exact Prod.ext (by omega) h2
      rw [ih hp]

private lemma catAdj_emb_iff (k : Fin 5) (w : List (Fin 5)) (a b : Fin (catOrder w)) :
    (catGraph (k :: w)).Adj
      ⟨a.val + (k.val + 1), by simp only [catOrder]; omega⟩
      ⟨b.val + (k.val + 1), by simp only [catOrder]; omega⟩ ↔
    (catGraph w).Adj a b := by
  constructor
  · intro h
    rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, h3⟩
    · simp at h0
    · simp at h0
    · have ha : (⟨a.val + (k.val + 1) - (k.val + 1), by have := a.isLt; omega⟩ : Fin (catOrder w)) = a := by
        ext; simp
      have hb : (⟨b.val + (k.val + 1) - (k.val + 1), by have := b.isLt; omega⟩ : Fin (catOrder w)) = b := by
        ext; simp
      change catAdj w a b
      rw [← ha, ← hb]
      exact h3
  · intro h
    right; right
    refine ⟨by simp, by simp, ?_⟩
    have ha : (⟨a.val + (k.val + 1) - (k.val + 1), by have := a.isLt; omega⟩ : Fin (catOrder w)) = a := by
      ext; simp
    have hb : (⟨b.val + (k.val + 1) - (k.val + 1), by have := b.isLt; omega⟩ : Fin (catOrder w)) = b := by
      ext; simp
    rw [ha, hb]
    exact h

lemma catGraph_edgeCard (w : List (Fin 5)) :
    (catGraph w).edgeFinset.card + 1 = catOrder w := by
  induction w with
  | nil =>
    have h0 : (catGraph []).edgeFinset = ∅ := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ u v => exact id
    rw [h0, Finset.card_empty]
    rfl
  | cons k w ih =>
    let emb : Fin (catOrder w) → Fin (catOrder (k :: w)) := fun i =>
      ⟨i.val + (k.val + 1), by simp only [catOrder]; omega⟩
    let root0 : Fin (catOrder (k :: w)) := ⟨0, catOrder_pos _⟩
    let starEdges : Finset (Sym2 (Fin (catOrder (k :: w)))) :=
      (Finset.Icc 1 (k.val + 1)).attach.image fun ⟨j, hj⟩ =>
        s(root0, ⟨j, by have := Finset.mem_Icc.mp hj; simp only [catOrder]; have := catOrder_pos w; omega⟩)
    let oldEdges : Finset (Sym2 (Fin (catOrder (k :: w)))) :=
      (catGraph w).edgeFinset.image (Sym2.map emb)
    have hsplit : (catGraph (k :: w)).edgeFinset = starEdges ∪ oldEdges := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, SimpleGraph.mem_edgeSet]
        constructor
        · intro h
          rcases h with ⟨hu0, hv1, hvk⟩ | ⟨hv0, hu1, huk⟩ | ⟨hu, hv, h3⟩
          · left
            refine Finset.mem_image.mpr ⟨⟨v.val, Finset.mem_Icc.mpr ⟨hv1, hvk⟩⟩, Finset.mem_attach _ _, ?_⟩
            have hu_eq : u = root0 := Fin.ext hu0
            subst hu_eq; rfl
          · left
            refine Finset.mem_image.mpr ⟨⟨u.val, Finset.mem_Icc.mpr ⟨hu1, huk⟩⟩, Finset.mem_attach _ _, ?_⟩
            have hv_eq : v = root0 := Fin.ext hv0
            subst hv_eq; exact Sym2.eq_swap
          · right
            refine Finset.mem_image.mpr ⟨s(⟨u.val - (k.val + 1), by have := u.isLt; simp only [catOrder] at this; omega⟩,
                ⟨v.val - (k.val + 1), by have := v.isLt; simp only [catOrder] at this; omega⟩), ?_, ?_⟩
            · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              exact h3
            · change s(emb _, emb _) = s(u, v)
              congr 1 <;> ext <;> simp [emb] <;> omega
        · rintro (h1 | h2)
          · obtain ⟨⟨j, hj⟩, -, heq⟩ := Finset.mem_image.mp h1
            have hjI := Finset.mem_Icc.mp hj
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, hjI.1, hjI.2⟩
            · exact Or.inr (Or.inl ⟨rfl, hjI.1, hjI.2⟩)
          · obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp h2
            induction e0 using Sym2.ind with
            | _ a b =>
              simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he0
              change s(emb a, emb b) = s(u, v) at heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (catAdj_emb_iff k w a b).mpr he0
              · exact (catAdj_emb_iff k w b a).mpr he0.symm
    have hdisj : Disjoint starEdges oldEdges := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨e0, _, heq⟩ := Finset.mem_image.mp he2
      induction e0 using Sym2.ind with
      | _ a b =>
        change s(emb a, emb b) = s(root0, _) at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val h1; simp [emb, root0] at this
        · have := congrArg Fin.val h2; simp [emb, root0] at this
    have hstar_card : starEdges.card = k.val + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · rintro ⟨j1, hj1⟩ ⟨j2, hj2⟩ heq
        have hj1I := Finset.mem_Icc.mp hj1
        have hj2I := Finset.mem_Icc.mp hj2
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext (congrArg Fin.val h2)
        · have := congrArg Fin.val h1; simp [root0] at this; omega
    have hold_card : oldEdges.card = (catGraph w).edgeFinset.card := by
      apply Finset.card_image_of_injective
      apply Sym2.map.injective
      intro a b hab
      exact Fin.ext (by have := congrArg Fin.val hab; simp [emb] at this; omega)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hstar_card, hold_card]
    simp only [catOrder]
    omega

lemma catGraph_isTree (w : List (Fin 5)) : (catGraph w).IsTree := by
  have hconn : (catGraph w).Connected := by
    induction w with
    | nil =>
      have : Nonempty (Fin (catOrder [])) := ⟨⟨0, catOrder_pos []⟩⟩
      refine ⟨fun u v => ?_⟩
      have : u = v := Fin.ext (by have := u.isLt; have := v.isLt; simp only [catOrder] at *; omega)
      subst this; exact SimpleGraph.Reachable.refl _
    | cons k w ih =>
      have : Nonempty (Fin (catOrder (k :: w))) := ⟨⟨0, catOrder_pos (k :: w)⟩⟩
      let emb : Fin (catOrder w) → Fin (catOrder (k :: w)) := fun i =>
        ⟨i.val + (k.val + 1), by simp only [catOrder]; omega⟩
      let root0 : Fin (catOrder (k :: w)) := ⟨0, catOrder_pos _⟩
      let oldRoot : Fin (catOrder (k :: w)) := emb ⟨0, catOrder_pos w⟩
      have hreach_root : ∀ v : Fin (catOrder (k :: w)), (catGraph (k :: w)).Reachable root0 v := by
        intro v
        by_cases hv0 : v.val = 0
        · have hv_eq : v = root0 := Fin.ext hv0
          subst hv_eq; exact SimpleGraph.Reachable.refl _
        · by_cases hv_le : v.val ≤ k.val + 1
          · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, by omega, hv_le⟩)
          · let v' : Fin (catOrder w) := ⟨v.val - (k.val + 1), by have := v.isLt; simp only [catOrder] at this; omega⟩
            have hv_eq : emb v' = v := by ext; simp [emb, v']; omega
            have h0_old : (catGraph (k :: w)).Adj root0 oldRoot :=
              Or.inl ⟨rfl, by simp [oldRoot, emb], by simp [oldRoot, emb]⟩
            obtain ⟨pw⟩ := ih ⟨0, catOrder_pos w⟩ v'
            have hmap : (catGraph (k :: w)).Reachable oldRoot (emb v') :=
              ⟨pw.map ⟨emb, fun h => (catAdj_emb_iff k w _ _).mpr h⟩⟩
            rw [hv_eq] at hmap
            exact h0_old.reachable.trans hmap
      exact ⟨fun a b => (hreach_root a).symm.trans (hreach_root b)⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard := catGraph_edgeCard w
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← Set.toFinset_card]
  exact hcard

lemma catGraph_indep_counts (w : List (Fin 5)) :
    Nat.card {s : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (s : Set _) ∧ ⟨0, catOrder_pos w⟩ ∈ s} = (evalWord w).1 ∧
    Nat.card {s : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (s : Set _) ∧ ⟨0, catOrder_pos w⟩ ∉ s} = (evalWord w).2 := by
  induction w with
  | nil =>
    constructor
    · have h1 : Fintype.card {s : Finset (Fin (catOrder [])) // (catGraph []).IsIndepSet (s : Set _) ∧ ⟨0, catOrder_pos []⟩ ∈ s} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨{⟨0, catOrder_pos []⟩}, by intro a _ b _ _ hadj; exact hadj, Finset.mem_singleton_self _⟩, ?_⟩
        rintro ⟨s, _, hs0⟩
        apply Subtype.ext
        ext x
        have hx : x = ⟨0, catOrder_pos []⟩ := Fin.ext (by have := x.isLt; simp [catOrder] at this; omega)
        subst hx
        simp [hs0]
      simpa [Nat.card_eq_fintype_card, evalWord] using h1
    · have h2 : Fintype.card {s : Finset (Fin (catOrder [])) // (catGraph []).IsIndepSet (s : Set _) ∧ ⟨0, catOrder_pos []⟩ ∉ s} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨∅, by simp, by simp⟩, ?_⟩
        rintro ⟨s, _, hs0⟩
        apply Subtype.ext
        ext x
        have hx : x = ⟨0, catOrder_pos []⟩ := Fin.ext (by have := x.isLt; simp [catOrder] at this; omega)
        subst hx
        simp [hs0]
      simpa [Nat.card_eq_fintype_card, evalWord] using h2
  | cons k w ih =>
    let root0 : Fin (catOrder (k :: w)) := ⟨0, catOrder_pos _⟩
    let emb : Fin (catOrder w) → Fin (catOrder (k :: w)) := fun i =>
      ⟨i.val + (k.val + 1), by simp only [catOrder]; omega⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; simp [emb] at this; omega)
    let leafEmb : Fin k.val → Fin (catOrder (k :: w)) := fun j =>
      ⟨j.val + 1, by simp only [catOrder]; have := catOrder_pos w; omega⟩
    have hleaf_inj : Function.Injective leafEmb := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; simp [leafEmb] at this; exact this)
    have hpart1 :
        Nat.card {s : Finset (Fin (catOrder (k :: w))) // (catGraph (k :: w)).IsIndepSet (s : Set _) ∧ root0 ∈ s} =
        Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _) ∧ ⟨0, catOrder_pos w⟩ ∉ t} := by
      apply Nat.card_congr
      refine
        { toFun := fun ⟨s, hs_ind, hs0⟩ =>
            ⟨Finset.univ.filter (fun i => emb i ∈ s), ?_, ?_⟩
          invFun := fun ⟨t, ht_ind, ht0⟩ =>
            ⟨insert root0 (t.image emb), ?_, Finset.mem_insert_self _ _⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro a ha b hb hne hadj
        have ha' : emb a ∈ s := (Finset.mem_filter.mp ha).2
        have hb' : emb b ∈ s := (Finset.mem_filter.mp hb).2
        exact hs_ind ha' hb' (fun h => hne (hemb_inj h)) ((catAdj_emb_iff k w a b).mpr hadj)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmem
        have hadj0 : (catGraph (k :: w)).Adj root0 (emb ⟨0, catOrder_pos w⟩) :=
          Or.inl ⟨rfl, by simp [emb], by simp [emb]⟩
        have hne0 : root0 ≠ emb ⟨0, catOrder_pos w⟩ := by
          intro h; have := congrArg Fin.val h; simp [root0, emb] at this
        exact hs_ind hs0 hmem hne0 hadj0
      · intro u hu v hv hne hadj
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hu hv
        rcases hu with rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | ⟨b, hb, rfl⟩
        · exact hne rfl
        · rcases hadj with ⟨_, _, hle⟩ | ⟨h0, _, _⟩ | ⟨hu, _, _⟩
          · have hb0 : b = ⟨0, catOrder_pos w⟩ := Fin.ext (by simp [emb] at hle; omega)
            exact ht0 (hb0 ▸ hb)
          · simp [emb] at h0
          · simp [root0] at hu
        · rcases hadj with ⟨h0, _, _⟩ | ⟨_, _, hle⟩ | ⟨_, hv, _⟩
          · simp [emb] at h0
          · have ha0 : a = ⟨0, catOrder_pos w⟩ := Fin.ext (by simp [emb] at hle; omega)
            exact ht0 (ha0 ▸ ha)
          · simp [root0] at hv
        · exact ht_ind ha hb (fun h => hne (congrArg emb h)) ((catAdj_emb_iff k w a b).mp hadj)
      · rintro ⟨s, hs_ind, hs0⟩
        apply Subtype.ext
        ext u
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact hs0
          · exact ha
        · intro hu
          by_cases hu0 : u.val = 0
          · left; exact Fin.ext hu0
          · by_cases hule : u.val ≤ k.val + 1
            · exfalso
              have hadj : (catGraph (k :: w)).Adj root0 u := Or.inl ⟨rfl, by omega, hule⟩
              exact hs_ind hs0 hu (fun h => hu0 (congrArg Fin.val h).symm) hadj
            · right
              refine ⟨⟨u.val - (k.val + 1), by have := u.isLt; simp [catOrder] at this; omega⟩, ?_, ?_⟩
              · convert hu using 1; ext; simp [emb]; omega
              · ext; simp [emb]; omega
      · rintro ⟨t, _, _⟩
        apply Subtype.ext
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (h0 | ⟨a, ha, heq⟩)
          · have := congrArg Fin.val h0; simp [emb, root0] at this
          · exact hemb_inj heq ▸ ha
        · intro hi; exact Or.inr ⟨i, hi, rfl⟩
    have hpart2 :
        Nat.card {s : Finset (Fin (catOrder (k :: w))) // (catGraph (k :: w)).IsIndepSet (s : Set _) ∧ root0 ∉ s} =
        2 ^ k.val * Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _)} := by
      have hcard_prod : 2 ^ k.val * Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _)} =
          Nat.card (Finset (Fin k.val) × {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _)}) := by
        rw [Nat.card_prod]
        congr 1
        rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
      rw [hcard_prod]
      apply Nat.card_congr
      refine
        { toFun := fun ⟨s, hs_ind, _⟩ =>
            (Finset.univ.filter (fun j => leafEmb j ∈ s),
             ⟨Finset.univ.filter (fun i => emb i ∈ s), ?_⟩)
          invFun := fun ⟨L, ⟨t, ht_ind⟩⟩ =>
            ⟨L.image leafEmb ∪ t.image emb, ?_, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro a ha b hb hne hadj
        have ha' : emb a ∈ s := (Finset.mem_filter.mp ha).2
        have hb' : emb b ∈ s := (Finset.mem_filter.mp hb).2
        exact hs_ind ha' hb' (fun h => hne (hemb_inj h)) ((catAdj_emb_iff k w a b).mpr hadj)
      · intro u hu v hv hne hadj
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hu hv
        rcases hu with ⟨j1, _, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hv with ⟨j2, _, rfl⟩ | ⟨b, hb, rfl⟩
        · rcases hadj with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨hge, _, _⟩
          · simp [leafEmb] at h0
          · simp [leafEmb] at h0
          · have := j1.isLt; simp [leafEmb] at hge; omega
        · rcases hadj with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨hge, _, _⟩
          · simp [leafEmb] at h0
          · simp [emb] at h0
          · have := j1.isLt; simp [leafEmb] at hge; omega
        · rcases hadj with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, hge, _⟩
          · simp [emb] at h0
          · simp [leafEmb] at h0
          · have := j2.isLt; simp [leafEmb] at hge; omega
        · exact ht_ind ha hb (fun h => hne (congrArg emb h)) ((catAdj_emb_iff k w a b).mp hadj)
      · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨fun j _ h => ?_, fun i _ h => ?_⟩
        · have := congrArg Fin.val h; simp [leafEmb, root0] at this
        · have := congrArg Fin.val h; simp [emb, root0] at this
      · rintro ⟨s, _, hs0⟩
        apply Subtype.ext
        ext u
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact hj
          · exact hi
        · intro hu
          by_cases hu0 : u.val = 0
          · have hu_eq : u = root0 := Fin.ext hu0
            exact absurd (hu_eq ▸ hu) hs0
          · by_cases hule : u.val ≤ k.val
            · left
              refine ⟨⟨u.val - 1, by omega⟩, ?_, ?_⟩
              · convert hu using 1; ext; simp [leafEmb]; omega
              · ext; simp [leafEmb]; omega
            · right
              refine ⟨⟨u.val - (k.val + 1), by have := u.isLt; simp [catOrder] at this; omega⟩, ?_, ?_⟩
              · convert hu using 1; ext; simp [emb]; omega
              · ext; simp [emb]; omega
      · rintro ⟨L, ⟨t, ht_ind⟩⟩
        apply Prod.ext
        · ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨j', hj', heq⟩ | ⟨i, _, heq⟩)
            · exact hleaf_inj heq ▸ hj'
            · have hv := congrArg Fin.val heq
              have hlt := j.isLt
              dsimp only [leafEmb, emb] at hv
              omega
          · intro hj; exact Or.inl ⟨j, hj, rfl⟩
        · apply Subtype.ext
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨j, _, heq⟩ | ⟨i', hi', heq⟩)
            · have hv := congrArg Fin.val heq
              have hlt := j.isLt
              dsimp only [leafEmb, emb] at hv
              omega
            · exact hemb_inj heq ▸ hi'
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
    have htot_w : Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _)} =
        (evalWord w).1 + (evalWord w).2 := by
      have hsum :
          Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _)} =
          Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _) ∧ ⟨0, catOrder_pos w⟩ ∈ t} +
          Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _) ∧ ⟨0, catOrder_pos w⟩ ∉ t} := by
        rw [← Nat.card_sum]
        apply Nat.card_congr
        exact
          { toFun := fun ⟨t, ht⟩ => if h0 : ⟨0, catOrder_pos w⟩ ∈ t then Sum.inl ⟨t, ht, h0⟩ else Sum.inr ⟨t, ht, h0⟩
            invFun := fun x => match x with | Sum.inl ⟨t, ht, _⟩ => ⟨t, ht⟩ | Sum.inr ⟨t, ht, _⟩ => ⟨t, ht⟩
            left_inv := fun ⟨t, ht⟩ => by dsimp only; split_ifs <;> rfl
            right_inv := fun x => by cases x with | inl p => simp [p.2.2] | inr p => simp [p.2.2] }
      rw [hsum, ih.1, ih.2]
    simp only [evalWord]
    exact ⟨hpart1.trans ih.2, hpart2.trans (by rw [htot_w])⟩

lemma indepCount_catGraph (w : List (Fin 5)) :
    indepCount (catGraph w) = (evalWord w).1 + (evalWord w).2 := by
  unfold indepCount
  have hsum :
      Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _)} =
      Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _) ∧ ⟨0, catOrder_pos w⟩ ∈ t} +
      Nat.card {t : Finset (Fin (catOrder w)) // (catGraph w).IsIndepSet (t : Set _) ∧ ⟨0, catOrder_pos w⟩ ∉ t} := by
    rw [← Nat.card_sum]
    apply Nat.card_congr
    exact
      { toFun := fun ⟨t, ht⟩ => if h0 : ⟨0, catOrder_pos w⟩ ∈ t then Sum.inl ⟨t, ht, h0⟩ else Sum.inr ⟨t, ht, h0⟩
        invFun := fun x => match x with | Sum.inl ⟨t, ht, _⟩ => ⟨t, ht⟩ | Sum.inr ⟨t, ht, _⟩ => ⟨t, ht⟩
        left_inv := fun ⟨t, ht⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := fun x => by cases x with | inl p => simp [p.2.2] | inr p => simp [p.2.2] }
  rw [hsum, (catGraph_indep_counts w).1, (catGraph_indep_counts w).2]

def growthC : Fin 5 → ℚ
  | ⟨0, _⟩ => 13 / 8
  | ⟨1, _⟩ => 37 / 13
  | ⟨2, _⟩ => 69 / 13
  | ⟨3, _⟩ => 133 / 13
  | ⟨4, _⟩ => 261 / 13

def weightW : Fin 5 → ℚ
  | ⟨0, _⟩ => 27 / 50
  | ⟨1, _⟩ => 27 / 100
  | ⟨2, _⟩ => 3 / 25
  | ⟨3, _⟩ => 1 / 20
  | ⟨4, _⟩ => 1 / 50

lemma sum_weightW : ∑ k : Fin 5, weightW k = 1 := by
  rw [Fin.sum_univ_five]
  norm_num [weightW]

lemma weightW_growthC_le (k : Fin 5) : (weightW k) ^ 4 * (growthC k) ^ 5 ≤ 1 := by
  fin_cases k <;> norm_num [weightW, growthC]

lemma growthC_pos (k : Fin 5) : 0 < growthC k := by
  fin_cases k <;> norm_num [growthC]

lemma weightW_pos (k : Fin 5) : 0 < weightW k := by
  fin_cases k <;> norm_num [weightW]

lemma growthC_le_max (k : Fin 5) : growthC k ≤ 261 / 13 := by
  fin_cases k <;> norm_num [growthC]

lemma growthC_ge_min (k : Fin 5) : 13 / 8 ≤ growthC k := by
  fin_cases k <;> norm_num [growthC]

def prodC : List (Fin 5) → ℚ
  | [] => 1
  | k :: w => growthC k * prodC w

def prodW : List (Fin 5) → ℚ
  | [] => 1
  | k :: w => weightW k * prodW w

lemma prodW_pos (w : List (Fin 5)) : 0 < prodW w := by
  induction w with
  | nil => norm_num [prodW]
  | cons k w ih => exact mul_pos (weightW_pos k) ih

lemma prodC_pos (w : List (Fin 5)) : 0 < prodC w := by
  induction w with
  | nil => norm_num [prodC]
  | cons k w ih => exact mul_pos (growthC_pos k) ih

lemma prodW_prodC_le (w : List (Fin 5)) : (prodW w) ^ 4 * (prodC w) ^ 5 ≤ 1 := by
  induction w with
  | nil => norm_num [prodW, prodC]
  | cons k w ih =>
    simp only [prodW, prodC, mul_pow]
    have h1 := weightW_growthC_le k
    have h3 : 0 ≤ (prodW w) ^ 4 * (prodC w) ^ 5 :=
      mul_nonneg (pow_nonneg (le_of_lt (prodW_pos w)) _) (pow_nonneg (le_of_lt (prodC_pos w)) _)
    calc (weightW k) ^ 4 * (prodW w) ^ 4 * ((growthC k) ^ 5 * (prodC w) ^ 5)
      _ = ((weightW k) ^ 4 * (growthC k) ^ 5) * ((prodW w) ^ 4 * (prodC w) ^ 5) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 ih h3 (by norm_num)
      _ = 1 := one_mul 1

lemma evalWord_H_le (w : List (Fin 5)) :
    (5 * (evalWord w).1 + 8 * (evalWord w).2 : ℚ) ≤ 13 * prodC w := by
  induction w with
  | nil => norm_num [evalWord, prodC]
  | cons k w ih =>
    obtain ⟨_, hle⟩ := evalWord_pos w
    have hle_q : ((evalWord w).1 : ℚ) ≤ ((evalWord w).2 : ℚ) := by exact_mod_cast hle
    have hstep : (5 * (evalWord (k :: w)).1 + 8 * (evalWord (k :: w)).2 : ℚ) ≤
        growthC k * (5 * (evalWord w).1 + 8 * (evalWord w).2 : ℚ) := by
      fin_cases k <;> simp only [evalWord, growthC, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat] <;> linarith
    calc (5 * (evalWord (k :: w)).1 + 8 * (evalWord (k :: w)).2 : ℚ)
      _ ≤ growthC k * (5 * (evalWord w).1 + 8 * (evalWord w).2 : ℚ) := hstep
      _ ≤ growthC k * (13 * prodC w) := mul_le_mul_of_nonneg_left ih (le_of_lt (growthC_pos k))
      _ = 13 * prodC (k :: w) := by simp [prodC]; ring

def growWords (X : ℚ) : ℕ → List (Fin 5) → Finset (List (Fin 5))
  | 0, w => {w}
  | d + 1, w =>
    if prodC w > X / (261 / 13) then {w}
    else Finset.univ.biUnion fun k : Fin 5 => growWords X d (k :: w)

lemma mem_growWords_suffix {X : ℚ} {d : ℕ} {w u : List (Fin 5)}
    (hu : u ∈ growWords X d w) : w <:+ u := by
  induction d generalizing w with
  | zero =>
    simp only [growWords, Finset.mem_singleton] at hu
    subst hu; exact List.suffix_refl _
  | succ d ih =>
    simp only [growWords] at hu
    split_ifs at hu with hgt
    · rw [Finset.mem_singleton.mp hu]
    · obtain ⟨k, -, hmem⟩ := Finset.mem_biUnion.mp hu
      exact (List.suffix_cons k w).trans (ih hmem)

lemma growWords_disjoint {X : ℚ} {d : ℕ} {w : List (Fin 5)} {k1 k2 : Fin 5} (hne : k1 ≠ k2) :
    Disjoint (growWords X d (k1 :: w)) (growWords X d (k2 :: w)) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  obtain ⟨p1, hp1⟩ := mem_growWords_suffix hu1
  obtain ⟨p2, hp2⟩ := mem_growWords_suffix hu2
  have heq : p1 ++ k1 :: w = p2 ++ k2 :: w := hp1.trans hp2.symm
  have hrev := congrArg List.reverse heq
  have h1 : (p1 ++ k1 :: w).reverse = w.reverse ++ k1 :: p1.reverse := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  have h2 : (p2 ++ k2 :: w).reverse = w.reverse ++ k2 :: p2.reverse := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  have h3 : w.reverse ++ k1 :: p1.reverse = w.reverse ++ k2 :: p2.reverse := h1.symm.trans (hrev.trans h2)
  have h4 := List.append_cancel_left h3
  exact hne (List.cons.inj h4).1

lemma growWords_sum_prodW (X : ℚ) (d : ℕ) (w : List (Fin 5)) :
    ∑ u ∈ growWords X d w, prodW u = prodW w := by
  induction d generalizing w with
  | zero => simp [growWords]
  | succ d ih =>
    simp only [growWords]
    split_ifs with hgt
    · simp
    · rw [Finset.sum_biUnion]
      · simp_rw [ih, prodW, ← Finset.sum_mul, sum_weightW, one_mul]
      · intro k1 _ k2 _ hne
        exact growWords_disjoint hne

lemma growWords_prodC_le (X : ℚ) (d : ℕ) (w : List (Fin 5)) (hw : prodC w ≤ X) :
    ∀ u ∈ growWords X d w, prodC u ≤ X := by
  induction d generalizing w with
  | zero =>
    intro u hu; rw [Finset.mem_singleton.mp hu]; exact hw
  | succ d ih =>
    intro u hu
    simp only [growWords] at hu
    split_ifs at hu with hgt
    · rw [Finset.mem_singleton.mp hu]; exact hw
    · push Not at hgt
      obtain ⟨k, -, hmem⟩ := Finset.mem_biUnion.mp hu
      apply ih (k :: w) _ u hmem
      simp only [prodC]
      have h1 : growthC k ≤ 261 / 13 := growthC_le_max k
      have h2 : prodC w ≤ X / (261 / 13) := hgt
      have h3 : 0 ≤ prodC w := le_of_lt (prodC_pos w)
      calc growthC k * prodC w ≤ (261 / 13) * (X / (261 / 13)) :=
            mul_le_mul h1 h2 h3 (by norm_num)
        _ = X := by ring

lemma growWords_prodC_gt (X : ℚ) (d : ℕ) (w : List (Fin 5))
    (hfuel : X / (261 / 13) < (13 / 8 : ℚ) ^ d * prodC w) :
    ∀ u ∈ growWords X d w, X / (261 / 13) < prodC u := by
  induction d generalizing w with
  | zero =>
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    simpa using hfuel
  | succ d ih =>
    intro u hu
    simp only [growWords] at hu
    split_ifs at hu with hgt
    · rw [Finset.mem_singleton.mp hu]; exact hgt
    · obtain ⟨k, -, hmem⟩ := Finset.mem_biUnion.mp hu
      apply ih (k :: w) _ u hmem
      simp only [prodC]
      have hk := growthC_ge_min k
      have hp := le_of_lt (prodC_pos w)
      have hpow : (0 : ℚ) ≤ (13 / 8) ^ d := by positivity
      calc X / (261 / 13) < (13 / 8 : ℚ) ^ (d + 1) * prodC w := hfuel
        _ = (13 / 8 : ℚ) ^ d * ((13 / 8) * prodC w) := by rw [pow_succ]; ring
        _ ≤ (13 / 8 : ℚ) ^ d * (growthC k * prodC w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hp) hpow

private lemma exists_pow_gt_rat (y : ℚ) : ∃ d : ℕ, y < (13 / 8 : ℚ) ^ d := by
  -- Bernoulli inequality: (1 + 5/8)^d ≥ 1 + d*(5/8)
  have hbern : ∀ d : ℕ, 1 + (d : ℚ) * (5 / 8) ≤ (13 / 8 : ℚ) ^ d := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [pow_succ]
      have h1 : (0 : ℚ) ≤ d := Nat.cast_nonneg d
      push_cast
      nlinarith
  obtain ⟨d, hd⟩ := exists_nat_gt (max y 0 * 2)
  refine ⟨d, ?_⟩
  have h2 := hbern d
  have hmax : y ≤ max y 0 := le_max_left _ _
  have hmax0 : 0 ≤ max y 0 := le_max_right _ _
  linarith

/-- **Main Quantitative World-Record Theorem (Linek 1989).**
For every `N ≥ 84`, the number `I(N)` of distinct positive integers `n ≤ N` equal to `indepCount T`
for some finite tree `T` satisfies `((N : ℝ) / 84) ^ 5 ≤ (I(N) : ℝ) ^ 8`. -/
theorem linek_lower_bound_pow8 (N : ℕ) (hN : 84 ≤ N) :
    ((N : ℝ) / 84) ^ 5 ≤ ((treeIndepCountsUpTo N).card : ℝ) ^ 8 := by
  set X : ℚ := (N : ℚ) / 4
  have hX_ge : (261 / 13 : ℚ) ≤ X := by
    have hNq : (84 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    simp only [X]; linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) hX_ge
  obtain ⟨d, hd⟩ := exists_pow_gt_rat (X / (261 / 13))
  let W : Finset (List (Fin 5)) := growWords X d []
  have hsumW : ∑ u ∈ W, prodW u = 1 := by
    simpa [W, prodW] using growWords_sum_prodW X d []
  have hleX : ∀ u ∈ W, prodC u ≤ X :=
    growWords_prodC_le X d [] (by simp [prodC]; linarith)
  have hgtX : ∀ u ∈ W, X / (261 / 13) < prodC u :=
    growWords_prodC_gt X d [] (by simpa [prodC] using hd)
  have hW_card_pow4 : (X / (261 / 13)) ^ 5 ≤ (W.card : ℚ) ^ 4 := by
    have hbase_pos : 0 < X / (261 / 13) := div_pos hX_pos (by norm_num)
    have hprod_le : ∀ u ∈ W, (prodW u) ^ 4 * (X / (261 / 13)) ^ 5 ≤ 1 := by
      intro u hu
      have h1 := prodW_prodC_le u
      have h2 : (X / (261 / 13)) ^ 5 ≤ (prodC u) ^ 5 :=
        pow_le_pow_left₀ (le_of_lt hbase_pos) (le_of_lt (hgtX u hu)) 5
      exact le_trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt (prodW_pos u)) 4)) h1
    have hW_ne : W.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsumW
      norm_num at hsumW
    obtain ⟨u0, hu0, hmax⟩ := Finset.exists_max_image W prodW hW_ne
    have h1_le : (1 : ℚ) ≤ (W.card : ℚ) * prodW u0 := by
      rw [← hsumW]
      calc ∑ u ∈ W, prodW u ≤ ∑ _u ∈ W, prodW u0 := Finset.sum_le_sum hmax
        _ = (W.card : ℚ) * prodW u0 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hpow4 : (1 : ℚ) ≤ (W.card : ℚ) ^ 4 * (prodW u0) ^ 4 := by
      have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1) h1_le 4
      simpa [mul_pow] using h4
    have hu0_bd := hprod_le u0 hu0
    have hmul := mul_le_mul_of_nonneg_left hu0_bd (pow_nonneg (Nat.cast_nonneg W.card) 4)
    nlinarith [hpow4, hmul, pow_pos hbase_pos 5]
  let phi : List (Fin 5) → ℕ × ℕ := fun u =>
    let p := evalWord u
    (p.1 + p.2, p.1 + 2 * p.2)
  have hphi_inj : Function.Injective phi := by
    intro u1 u2 heq
    apply evalWord_injective
    simp only [phi, Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  have hphi_mem : ∀ u ∈ W, phi u ∈ (treeIndepCountsUpTo N) ×ˢ (treeIndepCountsUpTo N) := by
    intro u hu
    obtain ⟨hpos1, hle12⟩ := evalWord_pos u
    have hH : (5 * (evalWord u).1 + 8 * (evalWord u).2 : ℚ) ≤ 13 * X :=
      (evalWord_H_le u).trans (mul_le_mul_of_nonneg_left (hleX u hu) (by norm_num))
    have h2y_le : ((evalWord u).1 + 2 * (evalWord u).2 : ℚ) ≤ (N : ℚ) := by
      simp only [X] at hH
      have h1nn : (0 : ℚ) ≤ (evalWord u).1 := Nat.cast_nonneg _
      have h2nn : (0 : ℚ) ≤ (evalWord u).2 := Nat.cast_nonneg _
      linarith
    have h2y_nat : (evalWord u).1 + 2 * (evalWord u).2 ≤ N := by exact_mod_cast h2y_le
    have h1y_nat : (evalWord u).1 + (evalWord u).2 ≤ N := by omega
    rw [Finset.mem_product]
    constructor
    · simp only [treeIndepCountsUpTo, Finset.mem_filter, Finset.mem_Icc, phi]
      refine ⟨⟨by omega, h1y_nat⟩, catOrder u, catGraph u, catGraph_isTree u, indepCount_catGraph u⟩
    · simp only [treeIndepCountsUpTo, Finset.mem_filter, Finset.mem_Icc, phi]
      refine ⟨⟨by omega, h2y_nat⟩, catOrder (0 :: u), catGraph (0 :: u), catGraph_isTree (0 :: u), ?_⟩
      rw [indepCount_catGraph (0 :: u)]
      simp only [evalWord, Fin.val_zero, pow_zero, one_mul]
      omega
  have hW_le_sq : W.card ≤ (treeIndepCountsUpTo N).card ^ 2 := by
    have hsub : W.image phi ⊆ (treeIndepCountsUpTo N) ×ˢ (treeIndepCountsUpTo N) := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact hphi_mem u hu
    calc W.card = (W.image phi).card := (Finset.card_image_of_injective W hphi_inj).symm
      _ ≤ ((treeIndepCountsUpTo N) ×ˢ (treeIndepCountsUpTo N)).card := Finset.card_le_card hsub
      _ = (treeIndepCountsUpTo N).card ^ 2 := by rw [Finset.card_product, sq]
  have hrat_final : ((N : ℚ) / 84) ^ 5 ≤ ((treeIndepCountsUpTo N).card : ℚ) ^ 8 := by
    have hN84 : (N : ℚ) / 84 ≤ X / (261 / 13) := by
      simp only [X]
      have hnn : (0 : ℚ) ≤ N := Nat.cast_nonneg N
      linarith
    have h1 : ((N : ℚ) / 84) ^ 5 ≤ (X / (261 / 13)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hN84 5
    have hW_q : (W.card : ℚ) ≤ ((treeIndepCountsUpTo N).card : ℚ) ^ 2 := by exact_mod_cast hW_le_sq
    have h2 : (W.card : ℚ) ^ 4 ≤ ((treeIndepCountsUpTo N).card : ℚ) ^ 8 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg W.card) hW_q 4
      simpa [← pow_mul] using this
    exact h1.trans (hW_card_pow4.trans h2)
  have hreal : ((((N : ℚ) / 84) ^ 5 : ℚ) : ℝ) ≤ ((((treeIndepCountsUpTo N).card : ℚ) ^ 8 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hrat_final
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hreal

/-- Real `N^{5/8}` form of the unconditional Linek 1989 lower bound:
for all `N ≥ 84`, `(1 / 16 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 8) ≤ (treeIndepCountsUpTo N).card`. -/
theorem linek_lower_bound_rpow (N : ℕ) (hN : 84 ≤ N) :
    (1 / 16 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 8) ≤ ((treeIndepCountsUpTo N).card : ℝ) := by
  have h8 := linek_lower_bound_pow8 N hN
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hI_nn : (0 : ℝ) ≤ (treeIndepCountsUpTo N).card := Nat.cast_nonneg _
  have hpow8 : ((1 / 16 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 8)) ^ 8 ≤ ((treeIndepCountsUpTo N).card : ℝ) ^ 8 := by
    have hrpow : ((N : ℝ) ^ ((5 : ℝ) / 8)) ^ 8 = (N : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((5 : ℝ) / 8)) 8, ← Real.rpow_mul hN_nn]
      have h58 : ((5 : ℝ) / 8) * (8 : ℕ) = (5 : ℕ) := by norm_num
      rw [h58, Real.rpow_natCast]
    rw [mul_pow, hrpow]
    have hconst : (1 / 16 : ℝ) ^ 8 ≤ (1 / 84 : ℝ) ^ 5 := by norm_num
    have hrew : ((N : ℝ) / 84) ^ 5 = (1 / 84 : ℝ) ^ 5 * (N : ℝ) ^ 5 := by ring
    rw [hrew] at h8
    calc (1 / 16 : ℝ) ^ 8 * (N : ℝ) ^ 5
      _ ≤ (1 / 84 : ℝ) ^ 5 * (N : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hN_nn 5)
      _ ≤ ((treeIndepCountsUpTo N).card : ℝ) ^ 8 := h8
  exact le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) hI_nn hpow8

end CaterpillarConstruction

end LinekLowerBound

