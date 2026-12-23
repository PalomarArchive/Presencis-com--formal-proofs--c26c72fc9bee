module

public import PresencisProofs.Arxiv260305100.Accounting

@[expose] public section

/-!
# Rooted Accounting, Uniform Induction `E_J ≥ 1`, and Final Proof of `arXiv:2603.05100`

Implements Sections 5, 6, 7, and 8 of the clique-tree simultaneous restoration proof, culminating
in `Arxiv.«2603.05100».no_minimally_tough_chordal_above_one`:
  no finite non-complete chordal graph is minimally `t`-tough for any real `t > 1`.
-/

namespace PresencisProofs.Arxiv260305100

open SimpleGraph Mathoverflow210811
open scoped Classical

variable {V : Type*} [Fintype V]

section Induction

variable {G : SimpleGraph V} (CT : CliqueTree G Finset.univ)

/-- `v` is marked by leaf `L` (with unique neighbor `P`) if `v ∈ adhesion CT P L`. -/
def MarkedBy (v : V) (L : Fin CT.n) : Prop :=
  ∃ P : Fin CT.n, CT.T.Adj L P ∧ (∀ R, CT.T.Adj L R → R = P) ∧ v ∈ adhesion CT P L

/-- `v` is a marked vertex if it belongs to some leaf separator. -/
def IsMarked (v : V) : Prop :=
  ∃ L : Fin CT.n, MarkedBy CT v L

lemma markedBy_unique {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    {v : V} {L1 L2 : Fin CT.n} (h1 : MarkedBy CT v L1) (h2 : MarkedBy CT v L2) :
    L1 = L2 := by
  obtain ⟨P1, hLP1, huniq1, hv1⟩ := h1
  obtain ⟨P2, hLP2, huniq2, hv2⟩ := h2
  by_contra hne
  exact Finset.disjoint_left.mp
    (leaf_separators_disjoint CT ht hT hMin hLP1 huniq1 hLP2 huniq2 hne) hv1 hv2

/-- Number `m_J` of vertices in `adhesion CT p q` marked by leaves lying in `side CT.isTree p q`. -/
noncomputable def mDir (p q : Fin CT.n) : ℕ :=
  ((adhesion CT p q).filter fun v => ∃ L ∈ side CT.isTree p q, MarkedBy CT v L).card

/-- Excess `E_J = m_J - q_J` of a directed tree edge `(p, q)`. -/
noncomputable def EDir (t : ℝ) (p q : Fin CT.n) : ℝ :=
  (mDir CT p q : ℝ) - qDir CT t p q

/-- **Equation (8):** At a leaf `L` with neighbor `P`, `E_L = |B_L| - t ≥ t > 1`. -/
lemma EDir_leaf {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    {P L : Fin CT.n} (hLP : CT.T.Adj L P) (huniq : ∀ R, CT.T.Adj L R → R = P) :
    EDir CT t P L = ((adhesion CT P L).card : ℝ) - t ∧ 1 < EDir CT t P L := by
  have hm : mDir CT P L = (adhesion CT P L).card := by
    unfold mDir
    congr 1
    rw [Finset.filter_eq_self]
    intro v hv
    exact ⟨L, right_mem_side CT.isTree hLP.symm, P, hLP, huniq, hv⟩
  have hq := qDir_leaf CT (by linarith) hLP huniq
  have heq : EDir CT t P L = ((adhesion CT P L).card : ℝ) - t := by
    rw [EDir, hm, hq]
  have hge := leaf_sep_ge_two_mul CT (by linarith) hT hLP
  exact ⟨heq, by linarith⟩

/-- For a connected set `W ⊆ side p q` containing `q` of internal (non-leaf) bags:
- `introVerts CT p q W = bagUnion CT W \ adhesion CT p q`
- `unmarkedIntro CT p q W` = count of unmarked vertices in `introVerts`
- `downEdges CT p q W = (boundaryEdges CT.T W).erase (q, p)`
- `hDir CT t p q W = |I(W)| + q_J - ∑_{e ∈ H(W)} q_e`. -/
noncomputable def introVerts (p q : Fin CT.n) (W : Finset (Fin CT.n)) : Finset V :=
  bagUnion CT W \ adhesion CT p q

noncomputable def unmarkedIntro (p q : Fin CT.n) (W : Finset (Fin CT.n)) : ℕ :=
  ((introVerts CT p q W).filter fun v => ¬ IsMarked CT v).card

noncomputable def downEdges (p q : Fin CT.n) (W : Finset (Fin CT.n)) : Finset (Fin CT.n × Fin CT.n) :=
  (boundaryEdges CT.T W).erase (q, p)

noncomputable def hDir (t : ℝ) (p q : Fin CT.n) (W : Finset (Fin CT.n)) : ℝ :=
  ((introVerts CT p q W).card : ℝ) + qDir CT t p q -
    ∑ e ∈ downEdges CT p q W, qDir CT t e.1 e.2

/-- Key structural facts for `W ⊆ side p q` containing `q` and tree-convex:
1. `(q, p)` is a boundary edge of `W`.
2. Every `e ∈ downEdges CT p q W` has `side e.1 e.2 ⊂ side p q` (strictly smaller!).
3. `side p q \ W = (downEdges CT p q W).biUnion (fun e => side e.1 e.2)` (pairwise disjoint). -/
lemma qp_mem_boundaryEdges {p q : Fin CT.n} (hpq : CT.T.Adj p q)
    {W : Finset (Fin CT.n)} (hqW : q ∈ W) (hWsub : W ⊆ side CT.isTree p q) :
    (q, p) ∈ boundaryEdges CT.T W :=
  mem_boundaryEdges_iff.mpr ⟨hqW, fun hpW => left_not_mem_side CT.isTree p q (hWsub hpW), hpq.symm⟩

lemma downEdge_side_ssubset {p q : Fin CT.n} (hpq : CT.T.Adj p q)
    {W : Finset (Fin CT.n)} (hqW : q ∈ W) (hWconv : TreeConn CT.isTree W)
    (hWsub : W ⊆ side CT.isTree p q)
    {e : Fin CT.n × Fin CT.n} (he : e ∈ downEdges CT p q W) :
    side CT.isTree e.1 e.2 ⊂ side CT.isTree p q := by
  obtain ⟨hene, hebd⟩ := Finset.mem_erase.mp he
  have hqp_bd := qp_mem_boundaryEdges CT hpq hqW hWsub
  have hdisj := boundary_sides_pairwiseDisjoint CT.isTree ⟨q, hqW⟩ hWconv hebd hqp_bd hene
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    have hk_not_qp : k ∉ side CT.isTree q p := fun h => Finset.disjoint_left.mp hdisj hk h
    exact (mem_side_iff_not_mem_side_symm CT.isTree hpq k).mpr hk_not_qp
  · intro heq
    have hq_mem : q ∈ side CT.isTree e.1 e.2 := heq.symm ▸ right_mem_side CT.isTree hpq
    exact (Finset.mem_sdiff.mp (side_subset_compl_of_boundary CT.isTree hWconv hebd hq_mem)).2 hqW

lemma side_sdiff_eq_biUnion_downEdges {p q : Fin CT.n} (hpq : CT.T.Adj p q)
    {W : Finset (Fin CT.n)} (hqW : q ∈ W) (hWconv : TreeConn CT.isTree W)
    (hWsub : W ⊆ side CT.isTree p q) :
    side CT.isTree p q \ W = (downEdges CT p q W).biUnion (fun e => side CT.isTree e.1 e.2) := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hk_side, hkW⟩
    obtain ⟨e, ⟨hebd, hke⟩, _⟩ := existsUnique_boundary_of_not_mem CT.isTree ⟨q, hqW⟩ hWconv hkW
    have hene : e ≠ (q, p) := by
      intro heq; subst heq
      exact Finset.disjoint_left.mp (side_disjoint_symm CT.isTree hpq) hk_side hke
    exact ⟨e, Finset.mem_erase.mpr ⟨hene, hebd⟩, hke⟩
  · rintro ⟨e, he, hke⟩
    exact ⟨(downEdge_side_ssubset CT hpq hqW hWconv hWsub he).1 hke,
      (Finset.mem_sdiff.mp (side_subset_compl_of_boundary CT.isTree hWconv
        (Finset.mem_of_mem_erase he) hke)).2⟩

/-- **Lemma 6, Eq. (9):** Marked-vertex counting identity
`h_J(W) = u(W) + ∑_{e ∈ H(W)} E_e - E_J`. -/
lemma hDir_eq_accounting {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    {p q : Fin CT.n} (hpq : CT.T.Adj p q)
    {W : Finset (Fin CT.n)} (hqW : q ∈ W) (hWconv : TreeConn CT.isTree W)
    (hWsub : W ⊆ side CT.isTree p q) (hWint : ∀ k ∈ W, ¬ IsLeaf CT k) :
    hDir CT t p q W =
      (unmarkedIntro CT p q W : ℝ) + (∑ e ∈ downEdges CT p q W, EDir CT t e.1 e.2) - EDir CT t p q := by
  -- Prove the exact Nat identity: `mDir p q + (|I(W)| - u(W)) = ∑_{e ∈ H(W)} mDir e.1 e.2`!
  let M_A : Finset V := (adhesion CT p q).filter fun v => ∃ L ∈ side CT.isTree p q, MarkedBy CT v L
  let M_I : Finset V := (introVerts CT p q W).filter fun v => IsMarked CT v
  let M_e : (Fin CT.n × Fin CT.n) → Finset V := fun e =>
    (adhesion CT e.1 e.2).filter fun v => ∃ L ∈ side CT.isTree e.1 e.2, MarkedBy CT v L
  have hdisj_AI : Disjoint M_A M_I :=
    Finset.disjoint_left.mpr fun v hA hI =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hI).1).2 (Finset.mem_filter.mp hA).1
  have hpart_M : M_A ∪ M_I = (downEdges CT p q W).biUnion M_e := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, M_A, M_I, M_e, Finset.mem_filter]
    constructor
    · intro hv
      -- First extract `v ∈ bagUnion CT W` and its leaf `L ∈ side p q` with `MarkedBy CT v L`!
      have hvWL : v ∈ bagUnion CT W ∧ ∃ L ∈ side CT.isTree p q, MarkedBy CT v L := by
        rcases hv with ⟨hvA, L, hLs, hML⟩ | ⟨hvI, L, hML⟩
        · exact ⟨Finset.mem_biUnion.mpr ⟨q, hqW, (Finset.mem_inter.mp hvA).2⟩, L, hLs, hML⟩
        · obtain ⟨hvW, hvnA⟩ := Finset.mem_sdiff.mp hvI
          refine ⟨hvW, L, ?_, hML⟩
          -- `L` must lie in `side p q`, else `v ∈ adhesion p q`!
          by_contra hLns
          have hLopp : L ∈ side CT.isTree q p :=
            not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hpq L).not.mp hLns)
          obtain ⟨i, hiW, hvi⟩ := Finset.mem_biUnion.mp hvW
          obtain ⟨PL, hLPL, _, hvPL⟩ := hML
          obtain ⟨hp_on, hq_on⟩ := onPath_of_opposite_sides CT.isTree hpq (hWsub hiW) hLopp
          have hvp : v ∈ CT.bag p := by
            have := CT.rip v i (by simp [hvi]) L (by simp [(Finset.mem_inter.mp hvPL).2]) p hp_on
            simpa using this
          have hvq : v ∈ CT.bag q := by
            have := CT.rip v i (by simp [hvi]) L (by simp [(Finset.mem_inter.mp hvPL).2]) q hq_on
            simpa using this
          exact hvnA (Finset.mem_inter.mpr ⟨hvp, hvq⟩)
      obtain ⟨hvW, L, hLs, hML⟩ := hvWL
      have hL_not_W : L ∉ W := fun hLW => by
        obtain ⟨PL, hLPL, huniq, _⟩ := hML
        exact hWint L hLW ⟨PL, hLPL, huniq⟩
      have hLsdiff : L ∈ side CT.isTree p q \ W := Finset.mem_sdiff.mpr ⟨hLs, hL_not_W⟩
      rw [side_sdiff_eq_biUnion_downEdges CT hpq hqW hWconv hWsub, Finset.mem_biUnion] at hLsdiff
      obtain ⟨e, he, hLe⟩ := hLsdiff
      have hebd := mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase he)
      obtain ⟨i, hiW, hvi⟩ := Finset.mem_biUnion.mp hvW
      have ⟨PL, _, _, hvPL⟩ := hML
      have hi_opp : i ∈ side CT.isTree e.2 e.1 := by
        rw [mem_side_iff_not_mem_side_symm CT.isTree hebd.2.2.symm]
        intro hi'
        exact hebd.2.1 (hWconv e.1 hebd.1 i hiW e.2 ((mem_side_iff_onPath CT.isTree hebd.2.2 i).mp hi'))
      obtain ⟨he1_on, he2_on⟩ := onPath_of_opposite_sides CT.isTree hebd.2.2 hLe hi_opp
      have hve1 : v ∈ CT.bag e.1 := by
        have := CT.rip v L (by simp [(Finset.mem_inter.mp hvPL).2]) i (by simp [hvi]) e.1 he1_on
        simpa using this
      have hve2 : v ∈ CT.bag e.2 := by
        have := CT.rip v L (by simp [(Finset.mem_inter.mp hvPL).2]) i (by simp [hvi]) e.2 he2_on
        simpa using this
      exact ⟨e, he, Finset.mem_inter.mpr ⟨hve1, hve2⟩, L, hLe, hML⟩
    · rintro ⟨e, he, hvAe, L, hLe, hML⟩
      have hebd := mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase he)
      have hvW : v ∈ bagUnion CT W := Finset.mem_biUnion.mpr ⟨e.1, hebd.1, (Finset.mem_inter.mp hvAe).1⟩
      by_cases hvA : v ∈ adhesion CT p q
      · exact Or.inl ⟨hvA, L, (downEdge_side_ssubset CT hpq hqW hWconv hWsub he).1 hLe, hML⟩
      · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hvW, hvA⟩, L, hML⟩
  have hdisj_Me : (downEdges CT p q W : Set (Fin CT.n × Fin CT.n)).PairwiseDisjoint M_e := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨_, L1, hL1, hM1⟩ := Finset.mem_filter.mp hv1
    obtain ⟨_, L2, hL2, hM2⟩ := Finset.mem_filter.mp hv2
    have hLeq := markedBy_unique CT ht hT hMin hM1 hM2
    subst hLeq
    exact Finset.disjoint_left.mp
      (boundary_sides_pairwiseDisjoint CT.isTree ⟨q, hqW⟩ hWconv
        (Finset.mem_of_mem_erase he1) (Finset.mem_of_mem_erase he2) hne) hL1 hL2
  have hcard_eq : M_A.card + M_I.card = ∑ e ∈ downEdges CT p q W, (M_e e).card := by
    rw [← Finset.card_union_of_disjoint hdisj_AI, hpart_M,
      Finset.card_biUnion (fun e1 he1 e2 he2 hne => hdisj_Me he1 he2 hne)]
  have hI_split : M_I.card + unmarkedIntro CT p q W = (introVerts CT p q W).card := by
    unfold unmarkedIntro
    exact Finset.card_filter_add_card_filter_not (fun v => IsMarked CT v)
  have hm_eq : (mDir CT p q : ℝ) + ((introVerts CT p q W).card : ℝ) - (unmarkedIntro CT p q W : ℝ) =
      ∑ e ∈ downEdges CT p q W, (mDir CT e.1 e.2 : ℝ) := by
    have h1 : (M_A.card : ℝ) + (M_I.card : ℝ) = ∑ e ∈ downEdges CT p q W, ((M_e e).card : ℝ) := by
      exact_mod_cast hcard_eq
    have h2 : (M_I.card : ℝ) + (unmarkedIntro CT p q W : ℝ) = ((introVerts CT p q W).card : ℝ) := by
      exact_mod_cast hI_split
    change (M_A.card : ℝ) + _ - _ = ∑ e ∈ downEdges CT p q W, ((M_e e).card : ℝ)
    linarith
  unfold hDir EDir
  rw [Finset.sum_sub_distrib]
  linarith

/-- **Lemma 6, Eq. (10):** `Δ(W) - h_J(W) = |adhesion p q| - qDir q p - qDir p q ≥ 0`. -/
lemma delta_sub_hDir {t : ℝ} (ht : 0 < t) (hT : IsTough G t)
    {p q : Fin CT.n} (hpq : CT.T.Adj p q)
    {W : Finset (Fin CT.n)} (hqW : q ∈ W) (_hWconv : TreeConn CT.isTree W)
    (hWsub : W ⊆ side CT.isTree p q) :
    Delta CT t W - hDir CT t p q W =
      ((adhesion CT p q).card : ℝ) - qDir CT t q p - qDir CT t p q ∧
    hDir CT t p q W ≤ Delta CT t W := by
  have hA_sub : adhesion CT p q ⊆ bagUnion CT W := fun v hv =>
    Finset.mem_biUnion.mpr ⟨q, hqW, (Finset.mem_inter.mp hv).2⟩
  have hcard_W : (bagUnion CT W).card = (adhesion CT p q).card + (introVerts CT p q W).card := by
    unfold introVerts
    have := Finset.card_sdiff_add_card_eq_card hA_sub
    omega
  have hqp_bd := qp_mem_boundaryEdges CT hpq hqW hWsub
  have hsum_bd : ∑ e ∈ boundaryEdges CT.T W, qDir CT t e.1 e.2 =
      qDir CT t q p + ∑ e ∈ downEdges CT p q W, qDir CT t e.1 e.2 :=
    (Finset.add_sum_erase (boundaryEdges CT.T W) (fun e => qDir CT t e.1 e.2) hqp_bd).symm
  have heq : Delta CT t W - hDir CT t p q W =
      ((adhesion CT p q).card : ℝ) - qDir CT t q p - qDir CT t p q := by
    rw [Delta, hDir, hcard_W, hsum_bd]
    push_cast
    linarith
  have hge := adhesion_ge_sum_qDir CT ht hT hpq
  exact ⟨heq, by linarith⟩

/-- **Lemma 6, Eq. (13):** Enlargement identity `Δ(U₀ ∪ W) = Δ(U₀) + h_J(W)` when
`U₀ ⊆ side q p` contains `p` and `W ⊆ side p q` contains `q`. -/
lemma delta_union_eq_add_hDir (t : ℝ) {p q : Fin CT.n} (hpq : CT.T.Adj p q)
    {U₀ W : Finset (Fin CT.n)}
    (hpU : p ∈ U₀) (_hUconv : TreeConn CT.isTree U₀) (hUsub : U₀ ⊆ side CT.isTree q p)
    (hqW : q ∈ W) (_hWconv : TreeConn CT.isTree W) (hWsub : W ⊆ side CT.isTree p q) :
    Delta CT t (U₀ ∪ W) = Delta CT t U₀ + hDir CT t p q W := by
  -- 1. `bagUnion (U₀ ∪ W) = bagUnion U₀ ⊔ introVerts p q W`
  have hbag_disj : Disjoint (bagUnion CT U₀) (introVerts CT p q W) := by
    rw [Finset.disjoint_left]
    intro v hvU hvI
    obtain ⟨i, hiU, hvi⟩ := Finset.mem_biUnion.mp hvU
    obtain ⟨hvW, hvnA⟩ := Finset.mem_sdiff.mp hvI
    obtain ⟨j, hjW, hvj⟩ := Finset.mem_biUnion.mp hvW
    obtain ⟨hp_on, hq_on⟩ := onPath_of_opposite_sides CT.isTree hpq (hWsub hjW) (hUsub hiU)
    have hvp : v ∈ CT.bag p := by
      have := CT.rip v j (by simp [hvj]) i (by simp [hvi]) p hp_on; simpa using this
    have hvq : v ∈ CT.bag q := by
      have := CT.rip v j (by simp [hvj]) i (by simp [hvi]) q hq_on; simpa using this
    exact hvnA (Finset.mem_inter.mpr ⟨hvp, hvq⟩)
  have hbag_eq : bagUnion CT (U₀ ∪ W) = bagUnion CT U₀ ∪ introVerts CT p q W := by
    ext v
    simp only [bagUnion, introVerts, Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, hiU | hiW, hvi⟩
      · exact Or.inl ⟨i, hiU, hvi⟩
      · by_cases hvA : v ∈ adhesion CT p q
        · exact Or.inl ⟨p, hpU, (Finset.mem_inter.mp hvA).1⟩
        · exact Or.inr ⟨⟨i, hiW, hvi⟩, hvA⟩
    · rintro (⟨i, hiU, hvi⟩ | ⟨⟨i, hiW, hvi⟩, _⟩)
      · exact ⟨i, Or.inl hiU, hvi⟩
      · exact ⟨i, Or.inr hiW, hvi⟩
  have hcard_bag : (bagUnion CT (U₀ ∪ W)).card = (bagUnion CT U₀).card + (introVerts CT p q W).card := by
    rw [hbag_eq, Finset.card_union_of_disjoint hbag_disj]
  -- 2. `boundaryEdges (U₀ ∪ W) = (boundaryEdges U₀).erase (p, q) ⊔ downEdges p q W`
  have hpq_bd : (p, q) ∈ boundaryEdges CT.T U₀ :=
    mem_boundaryEdges_iff.mpr ⟨hpU, fun h => left_not_mem_side CT.isTree q p (hUsub h), hpq⟩
  have hbd_disj : Disjoint ((boundaryEdges CT.T U₀).erase (p, q)) (downEdges CT p q W) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase he1)).1
    have h2 := (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase he2)).1
    exact Finset.disjoint_left.mp (side_disjoint_symm CT.isTree hpq) (hWsub h2) (hUsub h1)
  have hbd_eq : boundaryEdges CT.T (U₀ ∪ W) =
      (boundaryEdges CT.T U₀).erase (p, q) ∪ downEdges CT p q W := by
    ext ⟨a, b⟩
    simp only [mem_boundaryEdges_iff, Finset.mem_union, downEdges, Finset.mem_erase, not_or]
    constructor
    · rintro ⟨haU | haW, ⟨hbU, hbW⟩, hab⟩
      · left
        refine ⟨?_, haU, hbU, hab⟩
        intro heq; cases heq; exact hbW hqW
      · right
        refine ⟨?_, haW, hbW, hab⟩
        intro heq; cases heq; exact hbU hpU
    · rintro (⟨hne, haU, hbU, hab⟩ | ⟨hne, haW, hbW, hab⟩)
      · refine ⟨Or.inl haU, ⟨hbU, fun hbW => ?_⟩, hab⟩
        obtain ⟨hbq, hap⟩ := adj_across_side_eq CT.isTree hpq (hWsub hbW) (hUsub haU) hab.symm
        exact hne (Prod.ext hap hbq)
      · refine ⟨Or.inr haW, ⟨fun hbU => ?_, hbW⟩, hab⟩
        obtain ⟨haq, hbp⟩ := adj_across_side_eq CT.isTree hpq (hWsub haW) (hUsub hbU) hab
        exact hne (Prod.ext haq hbp)
  have hsum_bd : ∑ e ∈ boundaryEdges CT.T (U₀ ∪ W), qDir CT t e.1 e.2 =
      (∑ e ∈ boundaryEdges CT.T U₀, qDir CT t e.1 e.2) - qDir CT t p q +
        ∑ e ∈ downEdges CT p q W, qDir CT t e.1 e.2 := by
    rw [hbd_eq, Finset.sum_union hbd_disj]
    have her := Finset.add_sum_erase (boundaryEdges CT.T U₀) (fun e => qDir CT t e.1 e.2) hpq_bd
    linarith
  rw [Delta, Delta, hDir, hcard_bag, hsum_bd]
  push_cast
  linarith

/-! ### Section 6: Lemma 7 (Restoration across a parent intersection) -/

/-- **Lemma 7.** Suppose `z ∈ adhesion CT p q` is marked by a leaf `L ∈ side CT.isTree p q`,
and `U₀ = occSubtree CT z ∩ side CT.isTree q p`. For ANY optimizer `D` of `qDir CT t p q`, if
`z` has neighbors in at most one connected component of `G[dirVerts CT p q \ D]`, then
`1 ≤ Δ(U₀)`. -/
lemma restoration_across_adhesion {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    (_hnc : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b)
    {p q : Fin CT.n} (hpq : CT.T.Adj p q)
    {z : V} (hzA : z ∈ adhesion CT p q)
    {L : Fin CT.n} (hLs : L ∈ side CT.isTree p q) (hML : MarkedBy CT z L)
    {D : Finset V} (hDsub : D ⊆ dirVerts CT p q)
    (hDopt : t * (compCount G (dirVerts CT p q \ D) : ℝ) - (D.card : ℝ) = qDir CT t p q)
    (hle1 : ∀ (u : V) (hu : u ∈ dirVerts CT p q \ D) (w : V) (hw : w ∈ dirVerts CT p q \ D),
      G.Adj z u → G.Adj z w →
      (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    1 ≤ Delta CT t (occSubtree CT z ∩ side CT.isTree q p) := by
  let U₀ := occSubtree CT z ∩ side CT.isTree q p
  have hpU₀ : p ∈ U₀ := Finset.mem_inter.mpr
    ⟨by simp [occSubtree, (Finset.mem_inter.mp hzA).1], right_mem_side CT.isTree hpq.symm⟩
  have hU₀_ne : U₀.Nonempty := ⟨p, hpU₀⟩
  have hU₀_conv : TreeConn CT.isTree U₀ :=
    treeConn_inter CT.isTree (CT.rip z) (treeConn_side CT.isTree hpq.symm)
  have hU₀_sub : U₀ ⊆ side CT.isTree q p := Finset.inter_subset_right
  have hpq_bd : (p, q) ∈ boundaryEdges CT.T U₀ :=
    mem_boundaryEdges_iff.mpr ⟨hpU₀, fun h => left_not_mem_side CT.isTree q p (hU₀_sub h), hpq⟩
  -- There is a leaf `M ∈ side q p` (so `M ≠ L`), and by Lemma 4 `M ∉ U₀`!
  have hexM : ∃ M ∈ side CT.isTree q p, IsLeaf CT M := by
    obtain ⟨M, hMs, hmax⟩ := (side CT.isTree q p).exists_max_image
      (fun x => (treePath CT.isTree q x).length) ⟨p, right_mem_side CT.isTree hpq.symm⟩
    have hMq : M ≠ q := fun h => left_not_mem_side CT.isTree q p (h ▸ hMs)
    obtain ⟨R, hMR, rest, hr⟩ := walk_cases_ne (treePath CT.isTree q M).reverse hMq
    refine ⟨M, hMs, R, hMR, fun S hMS => ?_⟩
    by_contra hSR
    have hrev_path : (Walk.cons hMR rest).IsPath := hr ▸ (treePath_isPath CT.isTree q M).reverse
    have hM_not_rest : M ∉ rest.support := by
      have hnd := hrev_path.support_nodup
      rw [Walk.support_cons] at hnd; exact (List.nodup_cons.mp hnd).1
    have hS_not_in : S ∉ (treePath CT.isTree q M).support := by
      intro hSmem
      have hSrest : S ∈ rest.support := by
        have : S ∈ (treePath CT.isTree q M).reverse.support := by
          rwa [Walk.support_reverse, List.mem_reverse]
        rw [hr, Walk.support_cons, List.mem_cons] at this
        exact this.resolve_left hMS.ne.symm
      have hpath_MS : ((rest.takeUntil S hSrest).cons hMR).IsPath :=
        Walk.IsPath.cons (hrev_path.of_cons.takeUntil hSrest)
          (fun h => hM_not_rest (Walk.support_takeUntil_subset_support rest hSrest h))
      have hlen_gt : 1 < ((rest.takeUntil S hSrest).cons hMR).length := by
        simp only [Walk.length_cons]
        obtain ⟨_, _, _, htk⟩ := walk_cases_ne (rest.takeUntil S hSrest) (Ne.symm hSR)
        rw [htk]; simp
      have heq := treePath_eq_of_isPath CT.isTree hpath_MS
      rw [treePath_adj CT.isTree hMS] at heq
      have := congrArg Walk.length heq; simp at this; omega
    have hpath_qS : ((treePath CT.isTree q M).append (Walk.cons hMS Walk.nil)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨(treePath_isPath CT.isTree q M).support_nodup, List.nodup_singleton S, ?_⟩
      intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb; subst hab; exact hS_not_in ha
    have heq := treePath_eq_of_isPath CT.isTree hpath_qS
    have hS_side : S ∈ side CT.isTree q p := by
      rw [mem_side_iff_onPath CT.isTree hpq.symm]
      have hp_on : onPath CT.isTree q M p := (mem_side_iff_onPath CT.isTree hpq.symm M).mp hMs
      unfold onPath
      rw [← heq, Walk.mem_support_append_iff]
      exact Or.inl hp_on
    have hle := hmax S hS_side
    rw [← heq, Walk.length_append] at hle; simp at hle
  obtain ⟨M, hMs, QM, hMQM, huniqM⟩ := hexM
  have hML_ne : L ≠ M := fun h => Finset.disjoint_left.mp (side_disjoint_symm CT.isTree hpq) hLs (h ▸ hMs)
  have hM_not_U₀ : M ∉ U₀ := by
    intro hMU
    have hzM : z ∈ CT.bag M := (Finset.mem_filter.mp (Finset.mem_inter.mp hMU).1).2
    obtain ⟨PL, hLPL, huniqL, hzPL⟩ := hML
    have hQM_on : onPath CT.isTree M L QM := by
      obtain ⟨R, hMR, _, hp⟩ := walk_cases_ne (treePath CT.isTree M L) (Ne.symm hML_ne)
      have hRQM := huniqM R hMR; subst R; unfold onPath; rw [hp]; simp
    have hzQM : z ∈ CT.bag QM := by
      have := CT.rip z M (by simp [hzM]) L (by simp [(Finset.mem_inter.mp hzPL).2]) QM hQM_on
      simpa using this
    exact Finset.disjoint_left.mp
      (leaf_separators_disjoint CT ht hT hMin hLPL huniqL hMQM huniqM hML_ne)
      hzPL (Finset.mem_inter.mpr ⟨hzQM, hzM⟩)
  obtain ⟨eM, ⟨heM_bd, hM_side⟩, _⟩ := existsUnique_boundary_of_not_mem CT.isTree hU₀_ne hU₀_conv hM_not_U₀
  have heM_ne : eM ≠ (p, q) := by
    intro heq; subst heq
    exact Finset.disjoint_left.mp (side_disjoint_symm CT.isTree hpq) hM_side hMs
  -- Pick optimal cuts for all `e ∈ boundaryEdges U₀`, using `D` at `(p, q)`!
  have hex : ∀ e ∈ boundaryEdges CT.T U₀, ∃ D' ⊆ dirVerts CT e.1 e.2,
      t * (compCount G (dirVerts CT e.1 e.2 \ D') : ℝ) - (D'.card : ℝ) = qDir CT t e.1 e.2 :=
    fun e _ => exists_opt_qDir CT t e.1 e.2
  choose Dopt hDsub' hDopt' using hex
  let De : (Fin CT.n × Fin CT.n) → Finset V := fun e =>
    if he : e ∈ boundaryEdges CT.T U₀ then
      if e = (p, q) then D else Dopt e he
    else ∅
  have hDe_sub : ∀ e ∈ boundaryEdges CT.T U₀, De e ⊆ dirVerts CT e.1 e.2 := by
    intro e he; simp only [De, he, dite_true]; split_ifs with h
    · subst h; exact hDsub
    · exact hDsub' e he
  have hDe_opt : ∀ e ∈ boundaryEdges CT.T U₀,
      t * (compCount G (dirVerts CT e.1 e.2 \ De e) : ℝ) - ((De e).card : ℝ) = qDir CT t e.1 e.2 := by
    intro e he; simp only [De, he, dite_true]; split_ifs with h
    · subst h; exact hDopt
    · exact hDopt' e he
  -- Delete `S = (bagUnion CT U₀).erase z ∪ ⨆_{e ∈ ∂U₀} De e`!
  have hzU₀ : z ∈ bagUnion CT U₀ :=
    Finset.mem_biUnion.mpr ⟨p, hpU₀, (Finset.mem_inter.mp hzA).1⟩
  let S : Finset V := (bagUnion CT U₀).erase z ∪ (boundaryEdges CT.T U₀).biUnion De
  have hdisj_US : Disjoint ((bagUnion CT U₀).erase z) ((boundaryEdges CT.T U₀).biUnion De) := by
    rw [Finset.disjoint_biUnion_right]
    intro e he
    exact Finset.disjoint_sdiff.mono (Finset.erase_subset _ _) ((hDe_sub e he).trans (dirVerts_subset_compl_bagUnion CT hU₀_conv he))
  have hS_card : S.card = (bagUnion CT U₀).card - 1 + ∑ e ∈ boundaryEdges CT.T U₀, (De e).card := by
    rw [Finset.card_union_of_disjoint hdisj_US, Finset.card_erase_of_mem hzU₀, Finset.card_biUnion]
    intro e1 he1 e2 he2 hne
    exact (boundary_dirVerts_pairwiseDisjoint CT hU₀_ne hU₀_conv he1 he2 hne).mono
      (hDe_sub e1 he1) (hDe_sub e2 he2)
  let B' := (boundaryEdges CT.T U₀).erase (p, q)
  have hcompl_S : Finset.univ \ S =
      insert z (dirVerts CT p q \ D) ∪ B'.biUnion (fun e => dirVerts CT e.1 e.2 \ De e) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_biUnion, S, B', Finset.mem_erase, not_or]
    constructor
    · rintro ⟨hvU, hnotD⟩
      by_cases hvz : v = z
      · exact Or.inl (Or.inl hvz)
      · have hvnU : v ∉ bagUnion CT U₀ := fun h => hvU ⟨hvz, h⟩
        have hmem : v ∈ Finset.univ \ bagUnion CT U₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnU⟩
        rw [bagUnion_compl_partition CT hU₀_ne hU₀_conv, Finset.mem_biUnion] at hmem
        obtain ⟨e, he, hve⟩ := hmem
        by_cases hepq : e = (p, q)
        · subst hepq
          exact Or.inl (Or.inr ⟨hve, fun h => hnotD ⟨(p, q), he, by simpa [De, he] using h⟩⟩)
        · exact Or.inr ⟨e, ⟨hepq, he⟩, hve, fun h => hnotD ⟨e, he, h⟩⟩
    · rintro ((rfl | ⟨hvpq, hvD⟩) | ⟨e, ⟨hepq, he⟩, hve, hvDe⟩)
      · refine ⟨fun h => h.1 rfl, ?_⟩
        rintro ⟨e, he, hvDe⟩
        exact (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hU₀_conv he (hDe_sub e he hvDe))).2 hzU₀
      · refine ⟨fun h => (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hU₀_conv hpq_bd hvpq)).2 h.2, ?_⟩
        rintro ⟨e, he, hvDe⟩
        by_cases hepq : e = (p, q)
        · subst hepq; simp only [De, he, dite_true, ite_true] at hvDe; exact hvD hvDe
        · exact Finset.disjoint_left.mp
            (boundary_dirVerts_pairwiseDisjoint CT hU₀_ne hU₀_conv hpq_bd he (Ne.symm hepq))
            hvpq (hDe_sub e he hvDe)
      · refine ⟨fun h => (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hU₀_conv he hve)).2 h.2, ?_⟩
        rintro ⟨e', he', hvDe'⟩
        by_cases hee : e = e'
        · subst hee; exact hvDe hvDe'
        · exact Finset.disjoint_left.mp
            (boundary_dirVerts_pairwiseDisjoint CT hU₀_ne hU₀_conv he he' hee)
            hve (hDe_sub e' he' hvDe')
  -- `z` has NO edges to `dirVerts e` for any `e ∈ B'` (all bags of `z` in `side q p` lie in `U₀`!)
  have hno_z_B' : ∀ e ∈ B', ∀ w ∈ dirVerts CT e.1 e.2, ¬ G.Adj z w := by
    intro e he w hw hzw
    obtain ⟨hepq, he_bd⟩ := Finset.mem_erase.mp he
    obtain ⟨i, hiz, hiw⟩ := CT.cover_edge z (Finset.mem_univ _) w (Finset.mem_univ _) hzw
    have hiw' : i ∈ occSubtree CT w := by simp [occSubtree, hiw]
    have hi_side := (mem_dirVerts_iff_occSubtree_subset CT (mem_boundaryEdges_iff.mp he_bd).2.2 w).mp
      hw hiw'
    have hi_not_U₀ := (Finset.mem_sdiff.mp (side_subset_compl_of_boundary CT.isTree hU₀_conv he_bd hi_side)).2
    have hi_not_qp : i ∉ side CT.isTree q p := fun h =>
      hi_not_U₀ (Finset.mem_inter.mpr ⟨by simp [occSubtree, hiz], h⟩)
    have hi_pq : i ∈ side CT.isTree p q := (mem_side_iff_not_mem_side_symm CT.isTree hpq i).mpr hi_not_qp
    exact Finset.disjoint_left.mp
      (boundary_sides_pairwiseDisjoint CT.isTree hU₀_ne hU₀_conv hpq_bd he_bd (Ne.symm hepq))
      hi_pq hi_side
  -- Adding `z` to `dirVerts p q \ D` cannot decrease its component count (since `z` touches ≤ 1 component)!
  have hcomp_z_ge : compCount G (dirVerts CT p q \ D) ≤ compCount G (insert z (dirVerts CT p q \ D)) := by
    unfold compCount
    let X := dirVerts CT p q \ D
    let ιf : (G.induce (X : Set V)).ConnectedComponent →
        (G.induce ((insert z X : Finset V) : Set V)).ConnectedComponent :=
      compLift
        (fun u => (G.induce ((insert z X : Finset V) : Set V)).connectedComponentMk
          ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
        (fun _ _ huw => ConnectedComponent.sound (Adj.reachable huw))
    have hinj : Function.Injective ιf := by
      intro c1 c2 hfeq
      induction c1 using ConnectedComponent.ind with | _ u =>
      induction c2 using ConnectedComponent.ind with | _ w =>
      obtain ⟨pwalk⟩ := ConnectedComponent.exact hfeq
      -- Induct on length of `pwalk` in `insert z X` to bypass any visits to `z` using `hle1`!
      have hreach : (G.induce (X : Set V)).Reachable u w := by
        suffices hgen : ∀ n : ℕ, ∀ {a b : ((insert z X : Finset V) : Set V)}
            (qwalk : (G.induce ((insert z X : Finset V) : Set V)).Walk a b),
            qwalk.length ≤ n → (ha : a.1 ∈ X) → (hb : b.1 ∈ X) →
            (G.induce (X : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ from
          hgen pwalk.length pwalk le_rfl u.2 w.2
        intro n
        induction n with
        | zero =>
          intro a b qwalk hlen ha hb
          cases qwalk with
          | nil => exact Reachable.refl _
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro a b qwalk hlen ha hb
          cases qwalk with
          | nil => exact Reachable.refl _
          | @cons _ m _ ham rest =>
            by_cases hmX : m.1 ∈ X
            · exact (Adj.reachable (show (G.induce (X : Set V)).Adj ⟨a.1, ha⟩ ⟨m.1, hmX⟩ from ham)).trans
                (ih rest (by simp at hlen; omega) hmX hb)
            · have hmz : m.1 = z := (Finset.mem_insert.mp m.2).resolve_right hmX
              cases rest with
              | nil => exact absurd hb hmX
              | @cons _ m2 _ hmm2 rest2 =>
                have hmm2' : G.Adj z m2.1 := by
                  have h1 : G.Adj m.1 m2.1 := hmm2
                  rwa [hmz] at h1
                have hm2z : m2.1 ≠ z := fun h => G.loopless.irrefl z (by rwa [h] at hmm2')
                have hm2X : m2.1 ∈ X := (Finset.mem_insert.mp m2.2).resolve_left hm2z
                have ham' : G.Adj z a.1 := by
                  have h1 : G.Adj m.1 a.1 := ham.symm
                  rwa [hmz] at h1
                have hstep := hle1 a.1 ha m2.1 hm2X ham' hmm2'
                exact hstep.trans (ih rest2 (by simp at hlen; omega) hm2X hb)
      exact ConnectedComponent.sound hreach
    exact Nat.card_le_card_of_injective ιf hinj
  -- Compute `numComponents G S ≥ ∑_{e ∈ ∂U₀} c(X_e \ De e)`!
  have hcomp_ge : ∑ e ∈ boundaryEdges CT.T U₀, compCount G (dirVerts CT e.1 e.2 \ De e) ≤
      numComponents G (S : Set V) := by
    rw [numComponents_eq_compCount_sdiff, hcompl_S]
    have hdisj_left : Disjoint (insert z (dirVerts CT p q \ D))
        (B'.biUnion fun e => dirVerts CT e.1 e.2 \ De e) := by
      rw [Finset.disjoint_biUnion_right]
      intro e he
      obtain ⟨hepq, he_bd⟩ := Finset.mem_erase.mp he
      rw [Finset.disjoint_insert_left]
      refine ⟨?_, (boundary_dirVerts_pairwiseDisjoint CT hU₀_ne hU₀_conv hpq_bd he_bd (Ne.symm hepq)).mono
        Finset.sdiff_subset Finset.sdiff_subset⟩
      exact fun h => (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hU₀_conv he_bd (Finset.sdiff_subset h))).2 hzU₀
    rw [compCount_union_of_no_edges G hdisj_left (fun a ha b hb => by
      obtain ⟨e, he, hbe⟩ := Finset.mem_biUnion.mp hb
      rcases Finset.mem_insert.mp ha with rfl | hapq
      · exact hno_z_B' e he b (Finset.sdiff_subset hbe)
      · exact no_edge_between_boundary_dirVerts CT hU₀_ne hU₀_conv hpq_bd
          (Finset.mem_of_mem_erase he) (Ne.symm (Finset.mem_erase.mp he).1)
          (Finset.sdiff_subset hapq) (Finset.sdiff_subset hbe))]
    rw [compCount_biUnion_of_no_edges G B' _
      (fun e1 he1 e2 he2 hne => (boundary_dirVerts_pairwiseDisjoint CT hU₀_ne hU₀_conv
        (Finset.mem_of_mem_erase he1) (Finset.mem_of_mem_erase he2) hne).mono
        Finset.sdiff_subset Finset.sdiff_subset)
      (fun e1 he1 e2 he2 hne u hu w hw => no_edge_between_boundary_dirVerts CT hU₀_ne hU₀_conv
        (Finset.mem_of_mem_erase he1) (Finset.mem_of_mem_erase he2) hne
        (Finset.sdiff_subset hu) (Finset.sdiff_subset hw))]
    let g : Fin CT.n × Fin CT.n → ℕ := fun e => compCount G (dirVerts CT e.1 e.2 \ De e)
    have hadd : g (p, q) + ∑ e ∈ B', g e = ∑ e ∈ boundaryEdges CT.T U₀, g e :=
      Finset.add_sum_erase (boundaryEdges CT.T U₀) g hpq_bd
    have hD_eq : De (p, q) = D := by simp [De, hpq_bd]
    have hgpq : g (p, q) = compCount G (dirVerts CT p q \ D) := by simp only [g, hD_eq]
    calc ∑ e ∈ boundaryEdges CT.T U₀, compCount G (dirVerts CT e.1 e.2 \ De e)
        = g (p, q) + ∑ e ∈ B', g e := hadd.symm
      _ = compCount G (dirVerts CT p q \ D) + ∑ e ∈ B', g e := by rw [hgpq]
      _ ≤ compCount G (insert z (dirVerts CT p q \ D)) + ∑ e ∈ B', g e := Nat.add_le_add_right hcomp_z_ge _
  have hc_ge2 : 1 < numComponents G (S : Set V) := by
    have h1 := opt_compCount_pos CT (by linarith : 0 < t) hpq (hDe_sub (p, q) hpq_bd) (hDe_opt (p, q) hpq_bd)
    have h2 := opt_compCount_pos CT (by linarith : 0 < t) (mem_boundaryEdges_iff.mp heM_bd).2.2
      (hDe_sub eM heM_bd) (hDe_opt eM heM_bd)
    have hpair : ({(p, q), eM} : Finset _) ⊆ boundaryEdges CT.T U₀ := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    have hsum2 : compCount G (dirVerts CT p q \ De (p, q)) +
        compCount G (dirVerts CT eM.1 eM.2 \ De eM) ≤
        ∑ e ∈ boundaryEdges CT.T U₀, compCount G (dirVerts CT e.1 e.2 \ De e) := by
      calc _ = ∑ e ∈ ({(p, q), eM} : Finset _), compCount G (dirVerts CT e.1 e.2 \ De e) :=
              (Finset.sum_pair heM_ne.symm).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset hpair
    omega
  have hU₀_pos : 1 ≤ (bagUnion CT U₀).card := Finset.card_pos.mpr ⟨z, hzU₀⟩
  have hcomp_geR : (∑ e ∈ boundaryEdges CT.T U₀, (compCount G (dirVerts CT e.1 e.2 \ De e) : ℝ)) ≤
      (numComponents G (S : Set V) : ℝ) := by exact_mod_cast hcomp_ge
  have hmul_le : t * (∑ e ∈ boundaryEdges CT.T U₀, (compCount G (dirVerts CT e.1 e.2 \ De e) : ℝ)) ≤
      t * (numComponents G (S : Set V) : ℝ) :=
    mul_le_mul_of_nonneg_left hcomp_geR (by linarith)
  have hS_cast : ((S.card : ℕ) : ℝ) = ((bagUnion CT U₀).card : ℝ) - 1 +
      ∑ e ∈ boundaryEdges CT.T U₀, ((De e).card : ℝ) := by
    rw [hS_card, Nat.cast_add, Nat.cast_sub hU₀_pos, Nat.cast_one, Nat.cast_sum]
  have hT_S' : t * (numComponents G (S : Set V) : ℝ) ≤
      ((bagUnion CT U₀).card : ℝ) - 1 + ∑ e ∈ boundaryEdges CT.T U₀, ((De e).card : ℝ) := by
    have := hT (S : Set V) hc_ge2
    rw [Set.ncard_coe_finset, hS_cast] at this
    exact this
  rw [Finset.mul_sum] at hmul_le
  have hqsum : ∑ e ∈ boundaryEdges CT.T U₀, qDir CT t e.1 e.2 =
      ∑ e ∈ boundaryEdges CT.T U₀, (t * (compCount G (dirVerts CT e.1 e.2 \ De e) : ℝ) - ((De e).card : ℝ)) :=
    Finset.sum_congr rfl fun e he => (hDe_opt e he).symm
  rw [Delta, hqsum, Finset.sum_sub_distrib]
  linarith

/-! ### Section 7: The Uniform Induction `E_J ≥ 1` -/

/-- **Main Induction Theorem (Section 7):** For EVERY directed tree edge `(p, q)` of `CT.T`,
`1 ≤ EDir CT t p q`. -/
lemma one_le_EDir {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    (hnc : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) :
    ∀ k : ℕ, ∀ p q : Fin CT.n, CT.T.Adj p q → (side CT.isTree p q).card ≤ k →
      1 ≤ EDir CT t p q := by
  intro k
  induction k with
  | zero =>
    intro p q hpq hcard
    have := Finset.card_pos.mpr ⟨q, right_mem_side CT.isTree hpq⟩
    omega
  | succ k ih =>
    intro p q hpq hcard
    -- Base case: if `q` is a leaf of `CT.T`, its unique neighbor is `p`, so `EDir > 1` by (8)!
    by_cases hqLeaf : IsLeaf CT q
    · obtain ⟨P, hqP, huniq⟩ := hqLeaf
      have hpP : p = P := huniq p hpq.symm
      subst hpP
      exact (EDir_leaf CT ht hT hqP huniq).2.le
    -- Suppose for contradiction `EDir CT t p q < 1`!
    by_contra hlt
    push Not at hlt
    -- Every proper downward direction `(a, b)` inside `side p q` satisfies `1 ≤ EDir CT t a b`!
    have hIH : ∀ a b : Fin CT.n, CT.T.Adj a b → side CT.isTree a b ⊂ side CT.isTree p q →
        1 ≤ EDir CT t a b := by
      intro a b hab hssub
      have hlt_c := Finset.card_lt_card hssub
      exact ih a b hab (by omega)
    -- `q` is not a leaf, so `q` has at least one child `r ≠ p` with `CT.T.Adj q r`!
    let R := Finset.univ.filter fun r => CT.T.Adj q r ∧ r ≠ p
    have hR_ne : R.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine hqLeaf ⟨p, hpq.symm, fun r hqr => ?_⟩
      by_contra hrp
      have : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr, hrp⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    -- Section 7.1: Pick ANY optimizer `D` for `qDir CT t p q`; some vertex `y ∈ bag q \ adhesion p q` survives!
    obtain ⟨D, hDsub, hDopt⟩ := exists_opt_qDir CT t p q
    have htop_surv : ∃ y ∈ CT.bag q \ adhesion CT p q, y ∉ D := by
      by_contra hall
      push Not at hall
      -- Every vertex of `CT.bag q \ adhesion CT p q` is in `D`, so `hDir CT t p q {q} = 0`!
      have hWsub : ({q} : Finset (Fin CT.n)) ⊆ side CT.isTree p q :=
        Finset.singleton_subset_iff.mpr (right_mem_side CT.isTree hpq)
      have hdown_eq : downEdges CT p q {q} = R.image (fun r => (q, r)) := by
        ext ⟨a, b⟩
        simp only [downEdges, Finset.mem_erase, mem_boundaryEdges_iff, Finset.mem_singleton,
          Finset.mem_image, R, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨hne, rfl, hbq, hqb⟩
          exact ⟨b, ⟨hqb, fun hbp => hne (by rw [hbp])⟩, rfl, rfl⟩
        · rintro ⟨r, ⟨hqr, hrp⟩, rfl, rfl⟩
          exact ⟨fun h => hrp (Prod.mk.inj h).2, rfl, hqr.ne.symm, hqr⟩
      -- Show `qDir p q ≤ ∑_{r ∈ R} qDir q r - |bag q \ adhesion p q|` using `D`:
      have hrem : dirVerts CT p q \ D =
          R.biUnion (fun r => dirVerts CT q r \ (D ∩ dirVerts CT q r)) := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨hvpq, hvD⟩
          have hvnq : v ∉ CT.bag q := fun hvq =>
            hvD (hall v (Finset.mem_sdiff.mpr ⟨hvq, (Finset.mem_sdiff.mp hvpq).2⟩))
          have hmem : v ∈ Finset.univ \ bagUnion CT {q} :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [bagUnion, hvnq]⟩
          rw [bagUnion_compl_partition CT (Finset.singleton_nonempty q) (treeConn_singleton CT.isTree q),
            Finset.mem_biUnion] at hmem
          obtain ⟨⟨a, r⟩, har, hvr⟩ := hmem
          rw [mem_boundaryEdges_iff, Finset.mem_singleton] at har
          obtain ⟨rfl, _, hqr⟩ := har
          have hrp : r ≠ p := fun h => Finset.disjoint_left.mp (dirVerts_disjoint_symm CT hpq) hvpq (h ▸ hvr)
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr, hrp⟩, hvr, fun h => hvD h.1⟩
        · rintro ⟨r, hr, hvr, hvDr⟩
          have hr_down : (q, r) ∈ downEdges CT p q {q} := by
            rw [hdown_eq]; exact Finset.mem_image_of_mem _ hr
          have hsub_side := (downEdge_side_ssubset CT hpq (Finset.mem_singleton_self q)
            (treeConn_singleton CT.isTree q) hWsub hr_down).1
          have hqr := (Finset.mem_filter.mp hr).2.1
          have hvpq : v ∈ dirVerts CT p q :=
            (mem_dirVerts_iff_occSubtree_subset CT hpq v).mpr
              (((mem_dirVerts_iff_occSubtree_subset CT hqr v).mp hvr).trans hsub_side)
          exact ⟨hvpq, fun hvD => hvDr ⟨hvD, hvr⟩⟩
      have hR_bd : ∀ r ∈ R, (q, r) ∈ boundaryEdges CT.T {q} := fun r hr =>
        mem_boundaryEdges_iff.mpr ⟨Finset.mem_singleton_self q,
          Finset.notMem_singleton.mpr (Finset.mem_filter.mp hr).2.1.ne.symm,
          (Finset.mem_filter.mp hr).2.1⟩
      have hdir_disj : (R : Set (Fin CT.n)).PairwiseDisjoint (fun r => dirVerts CT q r) := by
        intro r1 hr1 r2 hr2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨i, hi⟩ := occSubtree_nonempty CT v
        exact Finset.disjoint_left.mp
          (boundary_sides_pairwiseDisjoint CT.isTree (Finset.singleton_nonempty q)
            (treeConn_singleton CT.isTree q) (hR_bd r1 hr1) (hR_bd r2 hr2)
            (fun h => hne (Prod.mk.inj h).2))
          ((mem_dirVerts_iff_occSubtree_subset CT (Finset.mem_filter.mp hr1).2.1 v).mp hv1 hi)
          ((mem_dirVerts_iff_occSubtree_subset CT (Finset.mem_filter.mp hr2).2.1 v).mp hv2 hi)
      have hcomp : compCount G (dirVerts CT p q \ D) =
          ∑ r ∈ R, compCount G (dirVerts CT q r \ (D ∩ dirVerts CT q r)) := by
        rw [hrem]
        exact compCount_biUnion_of_no_edges G R _
          (fun r1 hr1 r2 hr2 hne => (hdir_disj hr1 hr2 hne).mono Finset.sdiff_subset Finset.sdiff_subset)
          (fun r1 hr1 r2 hr2 hne u hu w hw =>
            no_edge_between_boundary_dirVerts CT (Finset.singleton_nonempty q)
              (treeConn_singleton CT.isTree q) (hR_bd r1 hr1) (hR_bd r2 hr2)
              (fun h => hne (Prod.mk.inj h).2) (Finset.sdiff_subset hu) (Finset.sdiff_subset hw))
      have hD_card : (CT.bag q \ adhesion CT p q).card +
          ∑ r ∈ R, (D ∩ dirVerts CT q r).card ≤ D.card := by
        have hdisj_top : Disjoint (CT.bag q \ adhesion CT p q)
            (R.biUnion fun r => D ∩ dirVerts CT q r) := by
          rw [Finset.disjoint_biUnion_right]
          intro r hr
          rw [Finset.disjoint_left]
          intro v hvq hvr
          have hqr := (Finset.mem_filter.mp hr).2.1
          have hq_occ : q ∈ occSubtree CT v := by simp [occSubtree, (Finset.mem_sdiff.mp hvq).1]
          have := (mem_dirVerts_iff_occSubtree_subset CT hqr v).mp (Finset.mem_inter.mp hvr).2 hq_occ
          exact left_not_mem_side CT.isTree q r this
        have hsub : (CT.bag q \ adhesion CT p q) ∪ (R.biUnion fun r => D ∩ dirVerts CT q r) ⊆ D := by
          refine Finset.union_subset hall (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
        calc (CT.bag q \ adhesion CT p q).card + ∑ r ∈ R, (D ∩ dirVerts CT q r).card
            = ((CT.bag q \ adhesion CT p q) ∪ (R.biUnion fun r => D ∩ dirVerts CT q r)).card := by
                rw [Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion]
                intro r1 hr1 r2 hr2 hne
                exact (hdir_disj hr1 hr2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
          _ ≤ D.card := Finset.card_le_card hsub
      have hq_le : qDir CT t p q ≤
          (∑ r ∈ R, qDir CT t q r) - ((CT.bag q \ adhesion CT p q).card : ℝ) := by
        rw [← hDopt, hcomp]
        have hsum_le : ∑ r ∈ R, (t * (compCount G (dirVerts CT q r \ (D ∩ dirVerts CT q r)) : ℝ) -
            ((D ∩ dirVerts CT q r).card : ℝ)) ≤ ∑ r ∈ R, qDir CT t q r :=
          Finset.sum_le_sum fun r _ => le_qDir CT t q r Finset.inter_subset_right
        have hcardR : ((CT.bag q \ adhesion CT p q).card : ℝ) +
            ∑ r ∈ R, ((D ∩ dirVerts CT q r).card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_card
        rw [Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_sub_distrib] at hsum_le
        linarith
      have hacc := hDir_eq_accounting CT ht hT hMin hpq (Finset.mem_singleton_self q)
        (treeConn_singleton CT.isTree q) hWsub (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hqLeaf)
      have hdir0 : hDir CT t p q {q} ≤ 0 := by
        unfold hDir introVerts bagUnion
        rw [Finset.singleton_biUnion, hdown_eq,
          Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
        linarith
      have hsumE : 1 ≤ ∑ e ∈ downEdges CT p q {q}, EDir CT t e.1 e.2 := by
        obtain ⟨r0, hr0⟩ := hR_ne
        have he0 : (q, r0) ∈ downEdges CT p q {q} := by
          rw [hdown_eq]; exact Finset.mem_image_of_mem _ hr0
        have hge0 : 1 ≤ EDir CT t q r0 :=
          hIH q r0 (Finset.mem_filter.mp hr0).2.1
            (downEdge_side_ssubset CT hpq (Finset.mem_singleton_self q)
              (treeConn_singleton CT.isTree q) hWsub he0)
        have hnn : ∀ e ∈ downEdges CT p q {q}, 0 ≤ EDir CT t e.1 e.2 := fun e he => by
          have := hIH e.1 e.2 (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase he)).2.2
            (downEdge_side_ssubset CT hpq (Finset.mem_singleton_self q)
              (treeConn_singleton CT.isTree q) hWsub he)
          linarith
        have hsingle := Finset.single_le_sum (f := fun e : Fin CT.n × Fin CT.n => EDir CT t e.1 e.2) hnn he0
        dsimp only at hsingle
        linarith
      have hu0 : (0 : ℝ) ≤ (unmarkedIntro CT p q {q} : ℝ) := Nat.cast_nonneg _
      linarith
    -- Section 7.2: Branch bound (17) — for ANY `W ⊆ side p q` containing `q` of internal bags
    -- with `W ⊆ witnessRegion CT L x b` for leaf `L ∈ side p q` (neighbor `PL ∈ W`) and distinct `x, b ∈ B_L`:
    --   `unmarkedIntro p q W + ((downEdges p q W).erase (PL, L)).card < 2`!
    have hbranch : ∀ (PL L : Fin CT.n) (hLP : CT.T.Adj L PL) (huniqL : ∀ R, CT.T.Adj L R → R = PL)
        (hLs : L ∈ side CT.isTree p q) (x b : V) (hx : x ∈ adhesion CT PL L) (hb : b ∈ adhesion CT PL L)
        (hxb : x ≠ b) (W : Finset (Fin CT.n)),
        q ∈ W → PL ∈ W → TreeConn CT.isTree W → W ⊆ side CT.isTree p q →
        (∀ k ∈ W, ¬ IsLeaf CT k) → W ⊆ witnessRegion CT L x b →
        unmarkedIntro CT p q W + ((downEdges CT p q W).erase (PL, L)).card < 2 := by
      intro PL L hLP huniqL hLs x b hx hb hxb W hqW hPLW hWconv hWsub hWint hWwit
      have hL_not_W : L ∉ W := fun hLW => hWint L hLW ⟨PL, hLP, huniqL⟩
      have hPLL_down : (PL, L) ∈ downEdges CT p q W := by
        refine Finset.mem_erase.mpr ⟨?_, mem_boundaryEdges_iff.mpr ⟨hPLW, hL_not_W, hLP.symm⟩⟩
        intro heq; cases heq; exact left_not_mem_side CT.isTree p q hLs
      have h12 : hDir CT t p q W < t + 1 :=
        (delta_sub_hDir CT (by linarith : 0 < t) hT hpq hqW hWconv hWsub).2.trans_lt
          ((delta_mono CT t ⟨q, hqW⟩ hWconv (witnessRegion_treeConn CT hLP huniqL hx hb) hWwit).trans_lt
            (delta_witnessRegion_lt CT ht hT hMin hLP huniqL hx hb hxb))
      have hacc := hDir_eq_accounting CT ht hT hMin hpq hqW hWconv hWsub hWint
      rw [← Finset.add_sum_erase (downEdges CT p q W) (fun e => EDir CT t e.1 e.2) hPLL_down] at hacc
      have hEL := (EDir_leaf CT ht hT hLP huniqL).1
      have hBL := leaf_sep_ge_two_mul CT (by linarith : 0 < t) hT hLP
      have hsum_ge : (((downEdges CT p q W).erase (PL, L)).card : ℝ) ≤
          ∑ e ∈ (downEdges CT p q W).erase (PL, L), EDir CT t e.1 e.2 := by
        calc (((downEdges CT p q W).erase (PL, L)).card : ℝ)
            = ∑ _e ∈ (downEdges CT p q W).erase (PL, L), (1 : ℝ) := by simp
          _ ≤ ∑ e ∈ (downEdges CT p q W).erase (PL, L), EDir CT t e.1 e.2 :=
              Finset.sum_le_sum fun e he =>
                hIH e.1 e.2 (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))).2.2
                  (downEdge_side_ssubset CT hpq hqW hWconv hWsub (Finset.mem_of_mem_erase he))
      have hlt2R : (unmarkedIntro CT p q W : ℝ) + (((downEdges CT p q W).erase (PL, L)).card : ℝ) < 2 := by
        linarith
      exact_mod_cast hlt2R
    -- Helper: path `W = (treePath q PL).support.toFinset` from `q` to parent `PL` of leaf `L ∈ side p q`!
    have hpath_props : ∀ (PL L : Fin CT.n) (hLP : CT.T.Adj L PL) (huniqL : ∀ R, CT.T.Adj L R → R = PL)
        (hLs : L ∈ side CT.isTree p q),
        let W := (treePath CT.isTree q PL).support.toFinset
        q ∈ W ∧ PL ∈ W ∧ TreeConn CT.isTree W ∧ W ⊆ side CT.isTree p q ∧
        (∀ k ∈ W, ¬ IsLeaf CT k) ∧
        (∀ v, v ∈ CT.bag q → v ∈ CT.bag L → W ⊆ (occSubtree CT v).erase L) := by
      intro PL L hLP huniqL hLs
      let W := (treePath CT.isTree q PL).support.toFinset
      have hqW : q ∈ W := by simp [W, Walk.start_mem_support]
      have hPLW : PL ∈ W := by simp [W, Walk.end_mem_support]
      have hPL_side : PL ∈ side CT.isTree p q := by
        by_contra hns
        have hPL_opp : PL ∈ side CT.isTree q p :=
          not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hpq PL).not.mp hns)
        obtain ⟨hL_eq, hPL_eq⟩ := adj_across_side_eq CT.isTree hpq hLs hPL_opp hLP
        exact hqLeaf (hL_eq ▸ ⟨PL, hLP, huniqL⟩)
      have hWsub : W ⊆ side CT.isTree p q := fun k hk => by
        rw [List.mem_toFinset] at hk
        exact treeConn_side CT.isTree hpq q (right_mem_side CT.isTree hpq) PL hPL_side k hk
      have hWconv : TreeConn CT.isTree W := by
        intro u hu v hv w hw
        rw [List.mem_toFinset] at hu hv ⊢
        -- `u, v ∈ (treePath q PL).support`: split `treePath q PL`!
        have h1 := onPath_or_of_onPath CT.isTree hw q
        rcases h1 with hqu | hqv
        · exact onPath_trans CT.isTree hu ((onPath_symm CT.isTree).mp hqu)
        · exact onPath_trans CT.isTree hv hqv
      have hL_not_W : L ∉ W := by
        intro hLW
        rw [List.mem_toFinset] at hLW
        -- `L` is on `treePath q PL`: since `L` is a leaf with neighbor `PL` and `q ≠ L`, impossible!
        have hqL : q ≠ L := fun h => hqLeaf (h ▸ ⟨PL, hLP, huniqL⟩)
        have hsplit := treePath_eq_append CT.isTree hLW
        obtain ⟨R, hLR, _, h1⟩ := walk_cases_ne (treePath CT.isTree q L).reverse (Ne.symm hqL)
        have hRPL := huniqL R hLR; subst R
        have hnd := (treePath_isPath CT.isTree q PL).support_nodup
        rw [hsplit, Walk.support_append, List.nodup_append] at hnd
        have hPL1 : PL ∈ (treePath CT.isTree q L).support := by
          have : PL ∈ (treePath CT.isTree q L).reverse.support := by rw [h1]; simp
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hPL2 : PL ∈ (treePath CT.isTree L PL).support.tail := by
          rw [treePath_adj CT.isTree hLP]; simp
        exact hnd.2.2 PL hPL1 PL hPL2 rfl
      have hWint : ∀ k ∈ W, ¬ IsLeaf CT k := by
        intro k hk ⟨R, hKR, huniqK⟩
        by_cases hkq : k = q
        · subst k; exact hqLeaf ⟨R, hKR, huniqK⟩
        · by_cases hkPL : k = PL
          · subst k
            obtain ⟨S, hPLS, _, h1⟩ := walk_cases_ne (treePath CT.isTree PL q) hkq
            have hSL : S = L := (huniqK S hPLS).trans (huniqK L hLP.symm).symm
            subst S
            have hLmem : L ∈ W := by
              rw [List.mem_toFinset]
              have : L ∈ (treePath CT.isTree PL q).support := by rw [h1]; simp
              exact (onPath_symm CT.isTree).mp this
            exact hL_not_W hLmem
          · rw [List.mem_toFinset] at hk
            have hsplit := treePath_eq_append CT.isTree hk
            have hnd := (treePath_isPath CT.isTree q PL).support_nodup
            obtain ⟨S1, hkS1, _, h1⟩ := walk_cases_ne (treePath CT.isTree q k).reverse hkq
            obtain ⟨S2, hkS2, _, h2⟩ := walk_cases_ne (treePath CT.isTree k PL) hkPL
            have hS12 : S1 = S2 := (huniqK S1 hkS1).trans (huniqK S2 hkS2).symm
            subst S2
            rw [hsplit, Walk.support_append, List.nodup_append] at hnd
            have hm1 : S1 ∈ (treePath CT.isTree q k).support := by
              have : S1 ∈ (treePath CT.isTree q k).reverse.support := by rw [h1]; simp
              rwa [Walk.support_reverse, List.mem_reverse] at this
            have hm2 : S1 ∈ (treePath CT.isTree k PL).support.tail := by
              rw [h2, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
            exact hnd.2.2 S1 hm1 S1 hm2 rfl
      refine ⟨hqW, hPLW, hWconv, hWsub, hWint, fun v hvq hvL k hk => ?_⟩
      refine Finset.mem_erase.mpr ⟨fun h => hL_not_W (h ▸ hk), ?_⟩
      rw [List.mem_toFinset] at hk
      -- `k` lies on `treePath q PL`, and `PL` lies on `treePath q L` (since `L ∉ W` -> `treePath q L = (treePath q PL) ++ [L]`!)
      have hPL_on : onPath CT.isTree q L PL := by
        have hpath : ((treePath CT.isTree q PL).append (Walk.cons hLP.symm Walk.nil)).IsPath := by
          rw [Walk.isPath_def, Walk.support_append]
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
          rw [List.nodup_append]
          refine ⟨(treePath_isPath CT.isTree q PL).support_nodup, List.nodup_singleton L, ?_⟩
          intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb; subst hab
          exact hL_not_W (List.mem_toFinset.mpr ha)
        have heq := treePath_eq_of_isPath CT.isTree hpath
        unfold onPath; rw [← heq, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support _)
      have hk_on : onPath CT.isTree q L k := onPath_trans CT.isTree hPL_on hk
      exact CT.rip v q (by simp [hvq]) L (by simp [hvL]) k hk_on
    -- Section 7.3: Eliminate `s = 0` for ANY leaf `L ∈ side p q` whose path `W` has a marked vertex at `q`!
    have hno_s0 : ∀ (PL L : Fin CT.n) (hLP : CT.T.Adj L PL) (huniqL : ∀ R, CT.T.Adj L R → R = PL)
        (hLs : L ∈ side CT.isTree p q) (x : V) (hxq : x ∈ CT.bag q) (hxBL : x ∈ adhesion CT PL L),
        ((downEdges CT p q (treePath CT.isTree q PL).support.toFinset).erase (PL, L)).Nonempty := by
      intro PL L hLP huniqL hLs x hxq hxBL
      let W := (treePath CT.isTree q PL).support.toFinset
      obtain ⟨hqW, hPLW, hWconv, hWsub, hWint, hWocc⟩ := hpath_props PL L hLP huniqL hLs
      have hcardL := leaf_sep_ge_two_mul CT (by linarith : 0 < t) hT hLP
      have hcardL_gt1 : 1 < (adhesion CT PL L).card := by
        have h2 : 2 < (adhesion CT PL L).card := by
          have : (2 : ℝ) < ((adhesion CT PL L).card : ℝ) := by linarith
          exact_mod_cast this
        omega
      obtain ⟨x2, hx2BL, hxx2⟩ := Finset.exists_mem_ne hcardL_gt1 x
      have hW_in_wit : W ⊆ witnessRegion CT L x x2 :=
        (hWocc x hxq (Finset.mem_inter.mp hxBL).2).trans
          (Finset.erase_subset_erase L Finset.subset_union_left)
      have hbr := hbranch PL L hLP huniqL hLs x x2 hxBL hx2BL hxx2.symm W
        hqW hPLW hWconv hWsub hWint hW_in_wit
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hL_not_W : L ∉ W := fun hLW => hWint L hLW ⟨PL, hLP, huniqL⟩
      have hPLL_down : (PL, L) ∈ downEdges CT p q W :=
        Finset.mem_erase.mpr ⟨fun h => left_not_mem_side CT.isTree p q ((Prod.mk.inj h).2 ▸ hLs),
          mem_boundaryEdges_iff.mpr ⟨hPLW, hL_not_W, hLP.symm⟩⟩
      have hdown_eq : downEdges CT p q W = {(PL, L)} := by
        ext e; simp only [Finset.mem_singleton]
        constructor
        · intro he
          by_contra hne
          have : e ∈ (downEdges CT p q W).erase (PL, L) := Finset.mem_erase.mpr ⟨hne, he⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · rintro rfl; exact hPLL_down
      have hside_eq : side CT.isTree p q = insert L W := by
        have hsd := side_sdiff_eq_biUnion_downEdges CT hpq hqW hWconv hWsub
        rw [hdown_eq, Finset.singleton_biUnion, side_leaf CT hLP huniqL] at hsd
        ext k; simp only [Finset.mem_insert]
        constructor
        · intro hk
          by_cases hkW : k ∈ W
          · exact Or.inr hkW
          · left; have : k ∈ side CT.isTree p q \ W := Finset.mem_sdiff.mpr ⟨hk, hkW⟩
            rw [hsd, Finset.mem_singleton] at this; exact this
        · rintro (rfl | hkW); exacts [hLs, hWsub hkW]
      -- Every vertex in `dirVerts p q` belongs to `introVerts p q W ∪ dirVerts PL L`!
      have hX_part : dirVerts CT p q = introVerts CT p q W ∪ dirVerts CT PL L := by
        rw [dirVerts_leaf CT hLP huniqL]
        unfold dirVerts introVerts bagUnion
        rw [hside_eq, Finset.biUnion_insert]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion]
        constructor
        · rintro ⟨hvL | ⟨i, hiW, hvi⟩, hvnA⟩
          · by_cases hvPL : v ∈ CT.bag PL
            · exact Or.inl ⟨⟨PL, hPLW, hvPL⟩, hvnA⟩
            · exact Or.inr ⟨hvL, hvPL⟩
          · exact Or.inl ⟨⟨i, hiW, hvi⟩, hvnA⟩
        · rintro (⟨⟨i, hiW, hvi⟩, hvnA⟩ | ⟨hvL, hvnPL⟩)
          · exact ⟨Or.inr ⟨i, hiW, hvi⟩, hvnA⟩
          · refine ⟨Or.inl hvL, fun hvA => ?_⟩
            -- `v ∈ adhesion p q` and `v ∈ bag L` forces `v ∈ bag PL`!
            have hv_occ : v ∈ CT.bag PL := by
              have hWPL : PL ∈ (occSubtree CT v).erase L :=
                hWocc v (Finset.mem_inter.mp hvA).2 hvL hPLW
              exact (Finset.mem_filter.mp (Finset.mem_erase.mp hWPL).2).2
            exact hvnPL hv_occ
      -- Every marked vertex in `introVerts p q W` belongs to `adhesion CT PL L \ adhesion CT p q`!
      have hmarked_I : ∀ v ∈ introVerts CT p q W, IsMarked CT v → v ∈ adhesion CT PL L := by
        intro v hvI ⟨M, PM, hMPM, huniqM, hvPM⟩
        have hM_eq_L : M = L := by
          -- `M` must lie in `side p q` (else `v ∈ adhesion p q`), and `M ∉ W` (since `hWint`), so `M = L`!
          have hMs : M ∈ side CT.isTree p q := by
            by_contra hns
            have hMopp : M ∈ side CT.isTree q p :=
              not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hpq M).not.mp hns)
            obtain ⟨i, hiW, hvi⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hvI).1
            obtain ⟨hp_on, hq_on⟩ := onPath_of_opposite_sides CT.isTree hpq (hWsub hiW) hMopp
            have hvp : v ∈ CT.bag p := by
              have := CT.rip v i (by simp [hvi]) M (by simp [(Finset.mem_inter.mp hvPM).2]) p hp_on; simpa using this
            have hvq : v ∈ CT.bag q := by
              have := CT.rip v i (by simp [hvi]) M (by simp [(Finset.mem_inter.mp hvPM).2]) q hq_on; simpa using this
            exact (Finset.mem_sdiff.mp hvI).2 (Finset.mem_inter.mpr ⟨hvp, hvq⟩)
          rw [hside_eq, Finset.mem_insert] at hMs
          exact hMs.resolve_right (fun hMW => hWint M hMW ⟨PM, hMPM, huniqM⟩)
        subst hM_eq_L
        have hPMeq : PM = PL := huniqL PM hMPM
        exact hPMeq ▸ hvPM
      -- Step 7.3a: Prove `qDir CT t p q = t`!
      have hq_eq_t : qDir CT t p q = t := by
        refine le_antisymm ?_ (le_qDir_of_adj CT (by linarith) hpq)
        have hu_le1 : unmarkedIntro CT p q W ≤ 1 := by omega
        by_cases hu0 : unmarkedIntro CT p q W = 0
        · -- Every vertex in `dirVerts p q` lies in `CT.bag L` (a clique!)
          have hsub_L : dirVerts CT p q ⊆ CT.bag L := by
            rw [hX_part]
            refine Finset.union_subset ?_ (by rw [dirVerts_leaf CT hLP huniqL]; exact Finset.sdiff_subset)
            intro v hvI
            have hmk : IsMarked CT v := by
              by_contra hnm
              have : v ∈ (introVerts CT p q W).filter (fun v => ¬ IsMarked CT v) :=
                Finset.mem_filter.mpr ⟨hvI, hnm⟩
              have hpos : 0 < unmarkedIntro CT p q W := Finset.card_pos.mpr ⟨v, this⟩
              omega
            exact (Finset.mem_inter.mp (hmarked_I v hvI hmk)).2
          obtain ⟨D0, hD0sub, hD0opt⟩ := exists_opt_qDir CT t p q
          rw [← hD0opt]
          have hc : (compCount G (dirVerts CT p q \ D0) : ℝ) ≤ 1 := by
            exact_mod_cast compCount_le_one_of_clique G
              ((CT.bag_clique L).subset (Finset.sdiff_subset.trans hsub_L))
          have hd : (0 : ℝ) ≤ (D0.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · -- Exactly 1 unmarked vertex `w ∈ introVerts p q W`!
          have hu1 : unmarkedIntro CT p q W = 1 := by omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hu1
          have hw_mem : w ∈ (introVerts CT p q W).filter (fun v => ¬ IsMarked CT v) := by
            rw [hw_eq]; exact Finset.mem_singleton_self w
          obtain ⟨hwI, hw_unm⟩ := Finset.mem_filter.mp hw_mem
          have hother_in_L : ∀ v ∈ dirVerts CT p q, v ≠ w → v ∈ CT.bag L := by
            intro v hv hvw
            rw [hX_part, Finset.mem_union] at hv
            rcases hv with hvI | hvRL
            · have hmk : IsMarked CT v := by
                by_contra hnm
                have : v ∈ ({w} : Finset V) := hw_eq ▸ Finset.mem_filter.mpr ⟨hvI, hnm⟩
                exact hvw (Finset.mem_singleton.mp this)
              exact (Finset.mem_inter.mp (hmarked_I v hvI hmk)).2
            · rw [dirVerts_leaf CT hLP huniqL] at hvRL
              exact (Finset.mem_sdiff.mp hvRL).1
          -- `w` has no neighbors in `dirVerts PL L = bag L \ bag PL` (since `w ∉ bag L`)!
          have hw_not_L : w ∉ CT.bag L := fun hwL => by
            -- If `w ∈ bag L`, either `w ∈ bag PL` (making `w ∈ adhesion PL L`, marked!) or `w ∈ bag L \ bag PL`
            -- (disjoint from `bagUnion W`!)
            by_cases hwPL : w ∈ CT.bag PL
            · exact hw_unm ⟨L, PL, hLP, huniqL, Finset.mem_inter.mpr ⟨hwPL, hwL⟩⟩
            · have hwRL : w ∈ dirVerts CT PL L := by
                rw [dirVerts_leaf CT hLP huniqL]; exact Finset.mem_sdiff.mpr ⟨hwL, hwPL⟩
              have hw_occ : occSubtree CT w ⊆ {L} := by
                rw [← side_leaf CT hLP huniqL]
                exact (mem_dirVerts_iff_occSubtree_subset CT hLP.symm w).mp hwRL
              obtain ⟨i, hiW, hwi⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hwI).1
              have hiL : i = L := Finset.mem_singleton.mp (hw_occ (by simp [occSubtree, hwi]))
              exact hL_not_W (hiL ▸ hiW)
          -- Let `N_w = (dirVerts p q).filter (G.Adj w) ⊆ introVerts p q W \ {w}`!
          let Nw := (dirVerts CT p q).filter (G.Adj w)
          have hNw_sub : Nw ⊆ (introVerts CT p q W).erase w := by
            intro u hu
            obtain ⟨huX, hwu⟩ := Finset.mem_filter.mp hu
            refine Finset.mem_erase.mpr ⟨hwu.ne.symm, ?_⟩
            rw [hX_part, Finset.mem_union] at huX
            refine huX.resolve_right fun huRL => ?_
            -- `u ∈ dirVerts PL L` has `occSubtree u = {L}`, so `G.Adj w u` forces `w ∈ bag L`!
            obtain ⟨i, hiw, hiu⟩ := CT.cover_edge w (Finset.mem_univ _) u (Finset.mem_univ _) hwu
            have hiL : i = L := Finset.mem_singleton.mp (by
              rw [← side_leaf CT hLP huniqL]
              exact (mem_dirVerts_iff_occSubtree_subset CT hLP.symm u).mp huRL (by simp [occSubtree, hiu]))
            exact hw_not_L (hiL ▸ hiw)
          -- If `qDir p q > t`, then an optimizer `D0` must leave `w` isolated from the surviving clique,
          -- forcing `Nw ⊆ D0`, `c = 2`, hence `qDir p q ≤ 2t - |Nw|` and `hDir W ≥ t + 1`, contradicting (12)!
          by_contra hq_gt
          push Not at hq_gt
          obtain ⟨D0, hD0sub, hD0opt⟩ := exists_opt_qDir CT t p q
          have hw_not_D0 : w ∉ D0 := by
            intro hwD
            have hcl : G.IsClique ((dirVerts CT p q \ D0 : Finset V) : Set V) :=
              (CT.bag_clique L).subset fun u hu =>
                hother_in_L u (Finset.sdiff_subset hu) (fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hwD))
            have hc : (compCount G (dirVerts CT p q \ D0) : ℝ) ≤ 1 := by
              exact_mod_cast compCount_le_one_of_clique G hcl
            have hd : (0 : ℝ) ≤ (D0.card : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hc_le2 : compCount G (dirVerts CT p q \ D0) ≤ 2 := by
            have hdecomp : dirVerts CT p q \ D0 = {w} ∪ ((dirVerts CT p q \ D0).erase w) := by
              ext u; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
              constructor
              · intro hu; by_cases huw : u = w; exact Or.inl huw; exact Or.inr ⟨huw, hu⟩
              · rintro (rfl | ⟨_, hu⟩)
                · exact Finset.mem_sdiff.mpr ⟨by rw [hX_part]; exact Finset.mem_union_left _ hwI, hw_not_D0⟩
                · exact hu
            rw [hdecomp]
            calc compCount G ({w} ∪ (dirVerts CT p q \ D0).erase w)
                ≤ compCount G {w} + compCount G ((dirVerts CT p q \ D0).erase w) :=
                  compCount_union_le G _ _
              _ ≤ 1 + 1 := Nat.add_le_add
                  (compCount_le_one_of_clique G (by simp [IsClique]))
                  (compCount_le_one_of_clique G ((CT.bag_clique L).subset fun u hu =>
                    hother_in_L u (Finset.sdiff_subset (Finset.mem_of_mem_erase hu))
                      (Finset.mem_erase.mp hu).1))
              _ = 2 := rfl
          have hc_eq2 : compCount G (dirVerts CT p q \ D0) = 2 := by
            by_contra hne2
            have hc1 : (compCount G (dirVerts CT p q \ D0) : ℝ) ≤ 1 := by exact_mod_cast (by omega : compCount G (dirVerts CT p q \ D0) ≤ 1)
            have hd : (0 : ℝ) ≤ (D0.card : ℝ) := Nat.cast_nonneg _
            nlinarith
          -- Every neighbor `u ∈ Nw` must lie in `D0` (else `w` connects to the clique `(dirVerts p q \ D0).erase w`, giving `c ≤ 1`!)
          have hNw_D0 : Nw ⊆ D0 := by
            intro u hu
            by_contra huD
            obtain ⟨huX, hwu⟩ := Finset.mem_filter.mp hu
            -- Show `dirVerts p q \ D0` is connected (every vertex reaches `u`!)
            have hrem_conn : compCount G (dirVerts CT p q \ D0) ≤ 1 := by
              unfold compCount
              have hsub : Subsingleton (G.induce ((dirVerts CT p q \ D0 : Finset V) : Set V)).ConnectedComponent := by
                refine ⟨fun c1 c2 => ?_⟩
                have hto_u : ∀ a : ((dirVerts CT p q \ D0 : Finset V) : Set V),
                    (G.induce ((dirVerts CT p q \ D0 : Finset V) : Set V)).Reachable a
                      ⟨u, Finset.mem_sdiff.mpr ⟨huX, huD⟩⟩ := by
                  intro a
                  by_cases haw : a.1 = w
                  · exact Adj.reachable (show G.Adj a.1 u by rw [haw]; exact hwu)
                  · by_cases hau : a.1 = u
                    · have : a = ⟨u, Finset.mem_sdiff.mpr ⟨huX, huD⟩⟩ := Subtype.ext hau; rw [this]
                    · exact Adj.reachable (CT.bag_clique L
                        (hother_in_L a.1 (Finset.sdiff_subset a.2) haw)
                        (hother_in_L u huX hwu.ne.symm) hau)
                induction c1 using ConnectedComponent.ind with | _ a =>
                induction c2 using ConnectedComponent.ind with | _ b =>
                exact ConnectedComponent.sound ((hto_u a).trans (hto_u b).symm)
              exact Finite.card_le_one_iff_subsingleton.mpr hsub
            omega
          have hNw_le_D0 : (Nw.card : ℝ) ≤ (D0.card : ℝ) := by exact_mod_cast Finset.card_le_card hNw_D0
          have hq_le_2t : qDir CT t p q ≤ 2 * t - (Nw.card : ℝ) := by
            rw [← hD0opt, hc_eq2]; push_cast; linarith
          have hNw_le_I : Nw.card + 1 ≤ (introVerts CT p q W).card := by
            have := Finset.card_le_card hNw_sub
            rw [Finset.card_erase_of_mem hwI] at this
            have hpos : 0 < (introVerts CT p q W).card := Finset.card_pos.mpr ⟨w, hwI⟩
            omega
          have hNw_le_IR : (Nw.card : ℝ) + 1 ≤ ((introVerts CT p q W).card : ℝ) := by exact_mod_cast hNw_le_I
          --Wait: `hDir W = |I(W)| + qDir p q - qDir PL L = |I(W)| + qDir p q - t`!
          -- Wait: for `hDir W ≥ t + 1`, we need `qDir p q ≥ 2t - |Nw|` (we just proved `≤`, we ALSO need `≥` by deleting `Nw`!)
          have hq_ge_2t : 2 * t - (Nw.card : ℝ) ≤ qDir CT t p q := by
            have hle := le_qDir CT t p q (D := Nw) (Finset.filter_subset (G.Adj w) (dirVerts CT p q))
            -- `dirVerts p q \ Nw = {w} ⊔ ((dirVerts p q \ Nw).erase w)` with no edge from `w`, and both nonempty!
            have hw_in : w ∈ dirVerts CT p q \ Nw :=
              Finset.mem_sdiff.mpr ⟨by rw [hX_part]; exact Finset.mem_union_left _ hwI,
                fun h => G.loopless.irrefl w (Finset.mem_filter.mp h).2⟩
            obtain ⟨vL, hvL⟩ := dirVerts_nonempty CT hLP.symm
            have hvL_in : vL ∈ (dirVerts CT p q \ Nw).erase w := by
              have hvL_X : vL ∈ dirVerts CT p q := by rw [hX_part]; exact Finset.mem_union_right _ hvL
              have hvL_new : vL ≠ w := fun h => by
                rw [dirVerts_leaf CT hLP huniqL] at hvL
                exact hw_not_L (h ▸ (Finset.mem_sdiff.mp hvL).1)
              have hvL_nN : vL ∉ Nw := fun h => by
                have hmem := hNw_sub h
                have h1 := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hmem)).1
                obtain ⟨i, hiW, hvi⟩ := Finset.mem_biUnion.mp h1
                have hiL : i = L := Finset.mem_singleton.mp (by
                  rw [← side_leaf CT hLP huniqL]
                  exact (mem_dirVerts_iff_occSubtree_subset CT hLP.symm vL).mp hvL (by simp [occSubtree, hvi]))
                exact hL_not_W (hiL ▸ hiW)
              exact Finset.mem_erase.mpr ⟨hvL_new, Finset.mem_sdiff.mpr ⟨hvL_X, hvL_nN⟩⟩
            have hpart_w : dirVerts CT p q \ Nw = {w} ∪ (dirVerts CT p q \ Nw).erase w := by
              ext u; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
              constructor
              · intro hu; by_cases h : u = w; exact Or.inl h; exact Or.inr ⟨h, hu⟩
              · rintro (rfl | ⟨_, hu⟩); exacts [hw_in, hu]
            have hc2 : 2 ≤ compCount G (dirVerts CT p q \ Nw) := by
              rw [hpart_w, compCount_union_of_no_edges G
                (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
                (fun a ha b hb => by
                  rw [Finset.mem_singleton] at ha; subst ha
                  have hb_sdiff := Finset.mem_of_mem_erase hb
                  exact fun hadj => (Finset.mem_sdiff.mp hb_sdiff).2
                    (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hb_sdiff, hadj⟩))]
              rw [compCount_eq_one_of_clique G (Finset.singleton_nonempty w) (by simp [IsClique])]
              have hpos := compCount_pos_of_nonempty G ⟨vL, hvL_in⟩
              omega
            have hc2R : (2 : ℝ) ≤ (compCount G (dirVerts CT p q \ Nw) : ℝ) := by exact_mod_cast hc2
            nlinarith
          have hh_ge : t + 1 ≤ hDir CT t p q W := by
            rw [hDir, hdown_eq, Finset.sum_singleton, qDir_leaf CT (by linarith : 0 < t) hLP huniqL]
            linarith
          have hh_lt : hDir CT t p q W < t + 1 :=
            (delta_sub_hDir CT (by linarith : 0 < t) hT hpq hqW hWconv hWsub).2.trans_lt
              ((delta_mono CT t ⟨q, hqW⟩ hWconv (witnessRegion_treeConn CT hLP huniqL hxBL hx2BL) hW_in_wit).trans_lt
                (delta_witnessRegion_lt CT ht hT hMin hLP huniqL hxBL hx2BL hxx2.symm))
          linarith
      -- Step 7.3b: Simultaneous Restoration (Lemma 5) on `Z` gives `EDir p q > 1`, contradiction!
      have hBL_sdiff_occ : ∀ b ∈ adhesion CT PL L \ adhesion CT p q,
          (occSubtree CT b).erase L ⊆ W := by
        intro b hb i hi
        obtain ⟨hiL, hib⟩ := Finset.mem_erase.mp hi
        have hib' : b ∈ CT.bag i := (Finset.mem_filter.mp hib).2
        have hb_dir : b ∈ dirVerts CT p q := by
          rw [hX_part]; exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨PL, hPLW, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).1⟩,
              (Finset.mem_sdiff.mp hb).2⟩)
        have hi_side : i ∈ side CT.isTree p q :=
          (mem_dirVerts_iff_occSubtree_subset CT hpq b).mp hb_dir (by simp [occSubtree, hib'])
        rw [hside_eq, Finset.mem_insert] at hi_side
        exact hi_side.resolve_left hiL
      by_cases hA_le1 : (adhesion CT PL L ∩ adhesion CT p q).card ≤ 1
      · -- Cover ALL of `adhesion CT PL L` with 2 vertices `z1, z2 ∈ B_L`!
        have hex_pair : ∃ z1 z2, z1 ∈ adhesion CT PL L ∧ z2 ∈ adhesion CT PL L ∧ z1 ≠ z2 ∧
            ∀ b ∈ adhesion CT PL L, (occSubtree CT b).erase L ⊆ witnessRegion CT L z1 z2 := by
          by_cases h0 : (adhesion CT PL L ∩ adhesion CT p q).card = 0
          · refine ⟨x, x2, hxBL, hx2BL, hxx2.symm, fun b hb => ?_⟩
            have hbnA : b ∉ adhesion CT p q := fun h => by
              have : 0 < (adhesion CT PL L ∩ adhesion CT p q).card :=
                Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hb, h⟩⟩
              omega
            exact (hBL_sdiff_occ b (Finset.mem_sdiff.mpr ⟨hb, hbnA⟩)).trans hW_in_wit
          · have h1 : (adhesion CT PL L ∩ adhesion CT p q).card = 1 := by omega
            obtain ⟨z1, hz1_eq⟩ := Finset.card_eq_one.mp h1
            have hz1_mem : z1 ∈ adhesion CT PL L ∩ adhesion CT p q := by rw [hz1_eq]; simp
            obtain ⟨hz1BL, hz1A⟩ := Finset.mem_inter.mp hz1_mem
            obtain ⟨z2, hz2BL, hz12⟩ := Finset.exists_mem_ne hcardL_gt1 z1
            refine ⟨z1, z2, hz1BL, hz2BL, hz12.symm, fun b hb => ?_⟩
            by_cases hbA : b ∈ adhesion CT p q
            · have hbz1 : b = z1 := Finset.mem_singleton.mp (hz1_eq ▸ Finset.mem_inter.mpr ⟨hb, hbA⟩)
              subst hbz1
              exact Finset.erase_subset_erase L Finset.subset_union_left
            · exact (hBL_sdiff_occ b (Finset.mem_sdiff.mpr ⟨hb, hbA⟩)).trans
                ((hWocc z1 (Finset.mem_inter.mp hz1A).2 (Finset.mem_inter.mp hz1BL).2).trans
                  (Finset.erase_subset_erase L Finset.subset_union_left))
        obtain ⟨z1, z2, hz1, hz2, hz12, hcov⟩ := hex_pair
        have hsr := simultaneous_restoration CT ht hT hMin hnc hLP huniqL hz1 hz2 hz12
          (Finset.Subset.refl _) hcov
        linarith
      · -- `2 ≤ |B_L ∩ A|`: pick distinct `z1, z2 ∈ B_L ∩ A` and restore `Z = (B_L \ A) ∪ {z1, z2}`!
        push Not at hA_le1
        obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp hA_le1
        obtain ⟨hz1BL, hz1A⟩ := Finset.mem_inter.mp hz1
        obtain ⟨hz2BL, hz2A⟩ := Finset.mem_inter.mp hz2
        let Z := (adhesion CT PL L \ adhesion CT p q) ∪ {z1, z2}
        have hZ_sub : Z ⊆ adhesion CT PL L := by
          refine Finset.union_subset Finset.sdiff_subset ?_
          intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> assumption
        have hZ_cov : ∀ b ∈ Z, (occSubtree CT b).erase L ⊆ witnessRegion CT L z1 z2 := by
          intro b hb
          rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact (hBL_sdiff_occ b hb1).trans
              ((hWocc z1 (Finset.mem_inter.mp hz1A).2 (Finset.mem_inter.mp hz1BL).2).trans
                (Finset.erase_subset_erase L Finset.subset_union_left))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hb2
            rcases hb2 with rfl | rfl
            · exact Finset.erase_subset_erase L Finset.subset_union_left
            · exact Finset.erase_subset_erase L Finset.subset_union_right
        have hZ_card : Z.card = (adhesion CT PL L \ adhesion CT p q).card + 2 := by
          have hdisj : Disjoint (adhesion CT PL L \ adhesion CT p q) {z1, z2} := by
            rw [Finset.disjoint_right]
            intro b hb hsd; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact (Finset.mem_sdiff.mp hsd).2 hz1A
            · exact (Finset.mem_sdiff.mp hsd).2 hz2A
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hz12]
        have hsr := simultaneous_restoration CT ht hT hMin hnc hLP huniqL hz1BL hz2BL hz12 hZ_sub hZ_cov
        rw [hZ_card, Nat.cast_add, Nat.cast_ofNat] at hsr
        -- Compute `mDir p q = |B_L ∩ A| = |B_L| - |B_L \ A|`!
        have hm_eq : mDir CT p q = (adhesion CT PL L ∩ adhesion CT p q).card := by
          unfold mDir
          congr 1
          ext v; simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hvA, M, hMs, PM, hMPM, huniqM, hvPM⟩
            rw [hside_eq, Finset.mem_insert] at hMs
            have hML : M = L := hMs.resolve_right (fun hMW => hWint M hMW ⟨PM, hMPM, huniqM⟩)
            subst hML
            have hPMeq : PM = PL := huniqL PM hMPM
            exact ⟨hPMeq ▸ hvPM, hvA⟩
          · rintro ⟨hvBL, hvA⟩
            exact ⟨hvA, L, hLs, PL, hLP, huniqL, hvBL⟩
        have hBL_split : (adhesion CT PL L ∩ adhesion CT p q).card +
            (adhesion CT PL L \ adhesion CT p q).card = (adhesion CT PL L).card :=
          Finset.card_inter_add_card_sdiff _ _
        have hBL_splitR : (mDir CT p q : ℝ) + ((adhesion CT PL L \ adhesion CT p q).card : ℝ) =
            ((adhesion CT PL L).card : ℝ) := by
          rw [hm_eq]; exact_mod_cast hBL_split
        have hEDir_gt : 1 < EDir CT t p q := by
          rw [EDir, hq_eq_t]; linarith
        linarith
    -- Section 7.4: Exactly one additional direction and `unmarkedIntro = 0`!
    -- First show every vertex of `CT.bag q \ adhesion p q` is marked (by picking any marked vertex at `q`)!
    have hex_marked_at_q : ∃ PL L x, CT.T.Adj L PL ∧ (∀ R, CT.T.Adj L R → R = PL) ∧
        L ∈ side CT.isTree p q ∧ x ∈ CT.bag q ∧ x ∈ adhesion CT PL L := by
      obtain ⟨r0, hr0⟩ := hR_ne
      have hqr0 := (Finset.mem_filter.mp hr0).2.1
      have hr0_ssub : side CT.isTree q r0 ⊂ side CT.isTree p q :=
        downEdge_side_ssubset CT hpq (Finset.mem_singleton_self q) (treeConn_singleton CT.isTree q)
          (Finset.singleton_subset_iff.mpr (right_mem_side CT.isTree hpq))
          (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hr0).2.2 (Prod.mk.inj h).2,
            mem_boundaryEdges_iff.mpr ⟨Finset.mem_singleton_self q, Finset.notMem_singleton.mpr hqr0.ne.symm, hqr0⟩⟩)
      have hE_ge1 := hIH q r0 hqr0 hr0_ssub
      have hq_ge := le_qDir_of_adj CT (by linarith : 0 < t) hqr0
      have hm_pos : 0 < mDir CT q r0 := by
        have : (0 : ℝ) < (mDir CT q r0 : ℝ) := by unfold EDir at hE_ge1; linarith
        exact_mod_cast this
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hm_pos
      obtain ⟨hxA, L, hLr0, PL, hLPL, huniqL, hxBL⟩ := Finset.mem_filter.mp hx
      exact ⟨PL, L, x, hLPL, huniqL, hr0_ssub.1 hLr0, (Finset.mem_inter.mp hxA).1, hxBL⟩
    obtain ⟨PL0, L0, x0, hLP0, huniqL0, hL0s, hx0q, hx0BL⟩ := hex_marked_at_q
    have hno_unmarked_top : ∀ v ∈ CT.bag q \ adhesion CT p q, IsMarked CT v := by
      intro v hv
      let W0 := (treePath CT.isTree q PL0).support.toFinset
      obtain ⟨hqW0, hPLW0, hW0conv, hW0sub, hW0int, hW0occ⟩ := hpath_props PL0 L0 hLP0 huniqL0 hL0s
      have hcardL0 := leaf_sep_ge_two_mul CT (by linarith : 0 < t) hT hLP0
      have hcardL0_gt1 : 1 < (adhesion CT PL0 L0).card := by
        have h2 : 2 < (adhesion CT PL0 L0).card := by
          have : (2 : ℝ) < ((adhesion CT PL0 L0).card : ℝ) := by linarith
          exact_mod_cast this
        omega
      obtain ⟨x0', hx0'BL, hne0⟩ := Finset.exists_mem_ne hcardL0_gt1 x0
      have hbr0 := hbranch PL0 L0 hLP0 huniqL0 hL0s x0 x0' hx0BL hx0'BL hne0.symm W0
        hqW0 hPLW0 hW0conv hW0sub hW0int
        ((hW0occ x0 hx0q (Finset.mem_inter.mp hx0BL).2).trans
          (Finset.erase_subset_erase L0 Finset.subset_union_left))
      have hs_pos : 1 ≤ ((downEdges CT p q W0).erase (PL0, L0)).card :=
        Finset.card_pos.mpr (hno_s0 PL0 L0 hLP0 huniqL0 hL0s x0 hx0q hx0BL)
      have hu0 : unmarkedIntro CT p q W0 = 0 := by omega
      by_contra hnm
      have hvI : v ∈ introVerts CT p q W0 := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨q, hqW0, (Finset.mem_sdiff.mp hv).1⟩, (Finset.mem_sdiff.mp hv).2⟩
      have hpos : 0 < unmarkedIntro CT p q W0 :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvI, hnm⟩⟩
      omega
    -- Pick surviving vertex `y ∈ (bag q \ adhesion p q) \ D` from Section 7.1!
    obtain ⟨y, hyTop, hy_not_D⟩ := htop_surv
    obtain ⟨L, PL, hLP, huniqL, hyBL⟩ := hno_unmarked_top y hyTop
    -- `L` must lie in `side p q` (since `y ∈ bag q \ adhesion p q`)!
    have hLs : L ∈ side CT.isTree p q := by
      by_contra hns
      have hLopp : L ∈ side CT.isTree q p :=
        not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hpq L).not.mp hns)
      obtain ⟨hp_on, _⟩ := onPath_of_opposite_sides CT.isTree hpq (right_mem_side CT.isTree hpq) hLopp
      have hyp : y ∈ CT.bag p := by
        have := CT.rip y q (by simp [(Finset.mem_sdiff.mp hyTop).1]) L
          (by simp [(Finset.mem_inter.mp hyBL).2]) p hp_on
        simpa using this
      exact (Finset.mem_sdiff.mp hyTop).2 (Finset.mem_inter.mpr ⟨hyp, (Finset.mem_sdiff.mp hyTop).1⟩)
    let W := (treePath CT.isTree q PL).support.toFinset
    obtain ⟨hqW, hPLW, hWconv, hWsub, hWint, hWocc⟩ := hpath_props PL L hLP huniqL hLs
    have hcardL := leaf_sep_ge_two_mul CT (by linarith : 0 < t) hT hLP
    have hcardL_gt1 : 1 < (adhesion CT PL L).card := by
      have h2 : 2 < (adhesion CT PL L).card := by
        have : (2 : ℝ) < ((adhesion CT PL L).card : ℝ) := by linarith
        exact_mod_cast this
      omega
    -- `downEdges CT p q W` has `(PL, L)` AND exactly ONE other direction `eK1`!
    have hL_not_W : L ∉ W := fun hLW => hWint L hLW ⟨PL, hLP, huniqL⟩
    have hPLL_down : (PL, L) ∈ downEdges CT p q W :=
      Finset.mem_erase.mpr ⟨fun h => left_not_mem_side CT.isTree p q ((Prod.mk.inj h).2 ▸ hLs),
        mem_boundaryEdges_iff.mpr ⟨hPLW, hL_not_W, hLP.symm⟩⟩
    obtain ⟨y2, hy2BL, hyy2⟩ := Finset.exists_mem_ne hcardL_gt1 y
    have hW_wit : W ⊆ witnessRegion CT L y y2 :=
      (hWocc y (Finset.mem_sdiff.mp hyTop).1 (Finset.mem_inter.mp hyBL).2).trans
        (Finset.erase_subset_erase L Finset.subset_union_left)
    have hbrW := hbranch PL L hLP huniqL hLs y y2 hyBL hy2BL hyy2.symm W
      hqW hPLW hWconv hWsub hWint hW_wit
    have hsW_ne : ((downEdges CT p q W).erase (PL, L)).Nonempty :=
      hno_s0 PL L hLP huniqL hLs y (Finset.mem_sdiff.mp hyTop).1 hyBL
    have hsW_eq1 : ((downEdges CT p q W).erase (PL, L)).card = 1 := by
      have hpos := Finset.card_pos.mpr hsW_ne; omega
    obtain ⟨eK1, heK1_eq⟩ := Finset.card_eq_one.mp hsW_eq1
    have heK1_down : eK1 ∈ downEdges CT p q W :=
      Finset.mem_of_mem_erase (heK1_eq ▸ Finset.mem_singleton_self eK1)
    have heK1_ne_L : eK1 ≠ (PL, L) :=
      (Finset.mem_erase.mp (heK1_eq ▸ Finset.mem_singleton_self eK1)).1
    -- Equation (19): `hDir CT t p q W > t`!
    have hhW_gt_t : t < hDir CT t p q W := by
      have hacc := hDir_eq_accounting CT ht hT hMin hpq hqW hWconv hWsub hWint
      rw [← Finset.add_sum_erase (downEdges CT p q W) _ hPLL_down, heK1_eq, Finset.sum_singleton] at hacc
      have hEL := (EDir_leaf CT ht hT hLP huniqL).1
      have hEK1 := hIH eK1.1 eK1.2 (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase heK1_down)).2.2
        (downEdge_side_ssubset CT hpq hqW hWconv hWsub heK1_down)
      have hu_nn : (0 : ℝ) ≤ (unmarkedIntro CT p q W : ℝ) := Nat.cast_nonneg _
      linarith
    -- Pick a second leaf `M ∈ side eK1.1 eK1.2` (so `M ∈ side p q` and `M ≠ L`)!
    have hexM_in_K1 : ∃ M ∈ side CT.isTree eK1.1 eK1.2, IsLeaf CT M := by
      have heK1_adj := (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase heK1_down)).2.2
      obtain ⟨M, hMs, hmax⟩ := (side CT.isTree eK1.1 eK1.2).exists_max_image
        (fun x => (treePath CT.isTree eK1.1 x).length) ⟨eK1.2, right_mem_side CT.isTree heK1_adj⟩
      have hM_ne : M ≠ eK1.1 := fun h => left_not_mem_side CT.isTree eK1.1 eK1.2 (h ▸ hMs)
      obtain ⟨R, hMR, rest, hr⟩ := walk_cases_ne (treePath CT.isTree eK1.1 M).reverse hM_ne
      refine ⟨M, hMs, R, hMR, fun S hMS => ?_⟩
      by_contra hSR
      have hrev_path : (Walk.cons hMR rest).IsPath := hr ▸ (treePath_isPath CT.isTree eK1.1 M).reverse
      have hM_not_rest : M ∉ rest.support := by
        have hnd := hrev_path.support_nodup
        rw [Walk.support_cons] at hnd; exact (List.nodup_cons.mp hnd).1
      have hS_not_in : S ∉ (treePath CT.isTree eK1.1 M).support := by
        intro hSmem
        have hSrest : S ∈ rest.support := by
          have : S ∈ (treePath CT.isTree eK1.1 M).reverse.support := by
            rwa [Walk.support_reverse, List.mem_reverse]
          rw [hr, Walk.support_cons, List.mem_cons] at this; exact this.resolve_left hMS.ne.symm
        have hpath_MS : ((rest.takeUntil S hSrest).cons hMR).IsPath :=
          Walk.IsPath.cons (hrev_path.of_cons.takeUntil hSrest)
            (fun h => hM_not_rest (Walk.support_takeUntil_subset_support rest hSrest h))
        have hlen_gt : 1 < ((rest.takeUntil S hSrest).cons hMR).length := by
          simp only [Walk.length_cons]
          obtain ⟨_, _, _, htk⟩ := walk_cases_ne (rest.takeUntil S hSrest) (Ne.symm hSR)
          rw [htk]; simp
        have heq := treePath_eq_of_isPath CT.isTree hpath_MS
        rw [treePath_adj CT.isTree hMS] at heq
        have := congrArg Walk.length heq; simp at this; omega
      have hpath_eS : ((treePath CT.isTree eK1.1 M).append (Walk.cons hMS Walk.nil)).IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
        rw [List.nodup_append]
        refine ⟨(treePath_isPath CT.isTree eK1.1 M).support_nodup, List.nodup_singleton S, ?_⟩
        intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb; subst hab; exact hS_not_in ha
      have heq := treePath_eq_of_isPath CT.isTree hpath_eS
      have hS_side : S ∈ side CT.isTree eK1.1 eK1.2 := by
        rw [mem_side_iff_onPath CT.isTree heK1_adj]
        have h2_on := (mem_side_iff_onPath CT.isTree heK1_adj M).mp hMs
        unfold onPath; rw [← heq, Walk.mem_support_append_iff]; exact Or.inl h2_on
      have hle := hmax S hS_side
      rw [← heq, Walk.length_append] at hle; simp at hle
    obtain ⟨M, hM_K1, QM, hMQM, huniqM⟩ := hexM_in_K1
    have hM_side_pq : M ∈ side CT.isTree p q :=
      (downEdge_side_ssubset CT hpq hqW hWconv hWsub heK1_down).1 hM_K1
    have hML_ne : M ≠ L := fun h => by
      subst h
      exact Finset.disjoint_left.mp
        (boundary_sides_pairwiseDisjoint CT.isTree ⟨q, hqW⟩ hWconv
          (Finset.mem_of_mem_erase heK1_down) (Finset.mem_of_mem_erase hPLL_down) heK1_ne_L)
        hM_K1 (right_mem_side CT.isTree hLP.symm)
    -- Claim (20): `(adhesion CT PL L ∩ adhesion CT p q).Nonempty`!
    have hex_z : ∃ z ∈ adhesion CT PL L, z ∈ adhesion CT p q := by
      by_contra hno_z
      push Not at hno_z
      -- For each `b ∈ adhesion CT PL L`, define `Wb = W ∪ ((occSubtree CT b ∩ side CT.isTree p q).erase L)`
      let Wb : V → Finset (Fin CT.n) := fun b =>
        W ∪ ((occSubtree CT b ∩ side CT.isTree p q).erase L)
      have hWb_props : ∀ b ∈ adhesion CT PL L,
          q ∈ Wb b ∧ PL ∈ Wb b ∧ TreeConn CT.isTree (Wb b) ∧ Wb b ⊆ side CT.isTree p q ∧
          (∀ k ∈ Wb b, ¬ IsLeaf CT k) ∧
          (∃ e_b ∈ downEdges CT p q (Wb b),
            downEdges CT p q (Wb b) = {(PL, L), e_b} ∧ M ∈ side CT.isTree e_b.1 e_b.2) := by
        intro b hb
        have hPL_in_occ : PL ∈ (occSubtree CT b ∩ side CT.isTree p q).erase L :=
          Finset.mem_erase.mpr ⟨hLP.ne.symm, Finset.mem_inter.mpr
            ⟨by simp [occSubtree, (Finset.mem_inter.mp hb).1], hWsub hPLW⟩⟩
        have hocc_conv : TreeConn CT.isTree ((occSubtree CT b ∩ side CT.isTree p q).erase L) := by
          have h1 := treeConn_inter CT.isTree (CT.rip b) (treeConn_side CT.isTree hpq)
          intro u hu v hv w hw
          rw [Finset.mem_erase] at hu hv ⊢
          refine ⟨?_, h1 u hu.2 v hv.2 w hw⟩
          intro hwL; subst w
          have hsplit := treePath_eq_append CT.isTree hw
          have hnd := (treePath_isPath CT.isTree u v).support_nodup
          obtain ⟨R1, hLR1, _, h1'⟩ := walk_cases_ne (treePath CT.isTree u L).reverse (Ne.symm hu.1)
          obtain ⟨R2, hLR2, _, h2'⟩ := walk_cases_ne (treePath CT.isTree L v) (Ne.symm hv.1)
          have hR1 := huniqL R1 hLR1; have hR2 := huniqL R2 hLR2; subst R1; subst R2
          rw [hsplit, Walk.support_append, List.nodup_append] at hnd
          have hP1 : PL ∈ (treePath CT.isTree u L).support := by
            have : PL ∈ (treePath CT.isTree u L).reverse.support := by rw [h1']; simp
            rwa [Walk.support_reverse, List.mem_reverse] at this
          have hP2 : PL ∈ (treePath CT.isTree L v).support.tail := by
            rw [h2', Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
          exact hnd.2.2 PL hP1 PL hP2 rfl
        have hWb_conv : TreeConn CT.isTree (Wb b) :=
          treeConn_union_of_inter_nonempty CT.isTree hWconv hocc_conv hPLW hPL_in_occ
        have hWb_sub : Wb b ⊆ side CT.isTree p q :=
          Finset.union_subset hWsub ((Finset.erase_subset _ _).trans Finset.inter_subset_right)
        have hWb_int : ∀ k ∈ Wb b, ¬ IsLeaf CT k := by
          intro k hk ⟨RK, hKR, huniqK⟩
          rcases Finset.mem_union.mp hk with hkW | hkocc
          · exact hWint k hkW ⟨RK, hKR, huniqK⟩
          · obtain ⟨hkL, hk_inter⟩ := Finset.mem_erase.mp hkocc
            have hbk : b ∈ CT.bag k := (Finset.mem_filter.mp (Finset.mem_inter.mp hk_inter).1).2
            have hRK_on : onPath CT.isTree k L RK := by
              obtain ⟨S, hKS, _, hp⟩ := walk_cases_ne (treePath CT.isTree k L) hkL
              have hSR := huniqK S hKS; subst S; unfold onPath; rw [hp]; simp
            have hbRK : b ∈ CT.bag RK := by
              have := CT.rip b k (by simp [hbk]) L (by simp [(Finset.mem_inter.mp hb).2]) RK hRK_on
              simpa using this
            exact Finset.disjoint_left.mp
              (leaf_separators_disjoint CT ht hT hMin hLP huniqL hKR huniqK hkL.symm)
              hb (Finset.mem_inter.mpr ⟨hbRK, hbk⟩)
        have hWb_wit : ∃ b' ∈ adhesion CT PL L, y ≠ b' ∧ Wb b ⊆ witnessRegion CT L y b' := by
          by_cases hby : b = y
          · subst hby
            refine ⟨y2, hy2BL, hyy2.symm, Finset.union_subset hW_wit ?_⟩
            exact (Finset.erase_subset_erase L Finset.inter_subset_left).trans
              (Finset.erase_subset_erase L Finset.subset_union_left)
          · refine ⟨b, hb, Ne.symm hby, Finset.union_subset ?_ ?_⟩
            · exact (hWocc y (Finset.mem_sdiff.mp hyTop).1 (Finset.mem_inter.mp hyBL).2).trans
                (Finset.erase_subset_erase L Finset.subset_union_left)
            · exact (Finset.erase_subset_erase L Finset.inter_subset_left).trans
                (Finset.erase_subset_erase L Finset.subset_union_right)
        obtain ⟨b', hb'BL, hyb', hsub_wit⟩ := hWb_wit
        have hqWb : q ∈ Wb b := Finset.mem_union_left _ hqW
        have hPLWb : PL ∈ Wb b := Finset.mem_union_left _ hPLW
        have hbr_b := hbranch PL L hLP huniqL hLs y b' hyBL hb'BL hyb' (Wb b)
          hqWb hPLWb hWb_conv hWb_sub hWb_int hsub_wit
        have hM_not_Wb : M ∉ Wb b := fun hM => hWb_int M hM ⟨QM, hMQM, huniqM⟩
        have hMsd : M ∈ side CT.isTree p q \ Wb b := Finset.mem_sdiff.mpr ⟨hM_side_pq, hM_not_Wb⟩
        rw [side_sdiff_eq_biUnion_downEdges CT hpq hqWb hWb_conv hWb_sub, Finset.mem_biUnion] at hMsd
        obtain ⟨eb, heb_down, hM_eb⟩ := hMsd
        have hPLL_eb : (PL, L) ∈ downEdges CT p q (Wb b) :=
          Finset.mem_erase.mpr ⟨fun h => left_not_mem_side CT.isTree p q ((Prod.mk.inj h).2 ▸ hLs),
            mem_boundaryEdges_iff.mpr ⟨hPLWb, fun h => hWb_int L h ⟨PL, hLP, huniqL⟩, hLP.symm⟩⟩
        have heb_ne_L : eb ≠ (PL, L) := by
          intro h; subst h; rw [side_leaf CT hLP huniqL, Finset.mem_singleton] at hM_eb; exact hML_ne hM_eb
        have heb_er : eb ∈ (downEdges CT p q (Wb b)).erase (PL, L) := Finset.mem_erase.mpr ⟨heb_ne_L, heb_down⟩
        have hcard_er1 : ((downEdges CT p q (Wb b)).erase (PL, L)).card = 1 := by
          have hpos := Finset.card_pos.mpr ⟨eb, heb_er⟩; omega
        have her_eq : (downEdges CT p q (Wb b)).erase (PL, L) = {eb} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨heb_er, fun e he => by
            have := Finset.card_eq_one.mp hcard_er1
            obtain ⟨e0, he0⟩ := this
            rw [he0, Finset.mem_singleton] at he heb_er; exact he.trans heb_er.symm⟩
        have hdown_pair : downEdges CT p q (Wb b) = {(PL, L), eb} := by
          rw [← Finset.insert_erase hPLL_eb, her_eq]
        exact ⟨hqWb, hPLWb, hWb_conv, hWb_sub, hWb_int, eb, heb_down, hdown_pair, hM_eb⟩
      -- Choose `b* ∈ adhesion CT PL L` maximizing `(Wb b).card`!
      have hBL_ne : (adhesion CT PL L).Nonempty := ⟨y, hyBL⟩
      obtain ⟨bstar, hbstar, hmax_Wb⟩ := (adhesion CT PL L).exists_max_image (fun b => (Wb b).card) hBL_ne
      obtain ⟨hqS, hPLS, hSconv, hSsub, hSint, eS, heS_down, hSdown_eq, hM_eS⟩ := hWb_props bstar hbstar
      -- Every `Wb b` is a subset of `Wb bstar` (because the unique downward sides containing `M` are nested!)
      have hWb_sub_star : ∀ b ∈ adhesion CT PL L, Wb b ⊆ Wb bstar := by
        intro b hb
        obtain ⟨hqb, hPLb, hbconv, hbsub, hbint, eb, heb_down, hbdown_eq, hM_eb⟩ := hWb_props b hb
        -- Notice `side p q \ Wb b = {L} ∪ side eb.1 eb.2`!
        have hsd_b : side CT.isTree p q \ Wb b = insert L (side CT.isTree eb.1 eb.2) := by
          rw [side_sdiff_eq_biUnion_downEdges CT hpq hqb hbconv hbsub, hbdown_eq,
            Finset.biUnion_insert, Finset.singleton_biUnion, side_leaf CT hLP huniqL]
          ext k; simp
        have hsd_S : side CT.isTree p q \ Wb bstar = insert L (side CT.isTree eS.1 eS.2) := by
          rw [side_sdiff_eq_biUnion_downEdges CT hpq hqS hSconv hSsub, hSdown_eq,
            Finset.biUnion_insert, Finset.singleton_biUnion, side_leaf CT hLP huniqL]
          ext k; simp
        -- Two downward sides containing `M` (`side eb` and `side eS`) are comparable by inclusion!
        -- Proof: both `eb.2` and `eS.2` lie on `treePath q M`! Compare `(treePath q eb.2).length` vs `(treePath q eS.2).length`!
        have heb_adj := (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase heb_down)).2.2
        have heS_adj := (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase heS_down)).2.2
        have hcomp_sides : side CT.isTree eS.1 eS.2 ⊆ side CT.isTree eb.1 eb.2 ∨
            side CT.isTree eb.1 eb.2 ⊆ side CT.isTree eS.1 eS.2 := by
          -- Every vertex of `side eS` is characterized by `eS.2` lying on `treePath q k`!
          have hmem_iff : ∀ (e : Fin CT.n × Fin CT.n) (W' : Finset (Fin CT.n)),
              q ∈ W' → TreeConn CT.isTree W' → W' ⊆ side CT.isTree p q →
              e ∈ downEdges CT p q W' →
              ∀ k, k ∈ side CT.isTree e.1 e.2 ↔ onPath CT.isTree q k e.2 := by
            intro e W' hq' hconv' hsub' he' k
            have hebd' := mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase he')
            have hq_opp : q ∈ side CT.isTree e.2 e.1 := by
              rw [mem_side_iff_not_mem_side_symm CT.isTree hebd'.2.2.symm]
              intro hq''
              exact hebd'.2.1 (hconv' e.1 hebd'.1 q hq' e.2 ((mem_side_iff_onPath CT.isTree hebd'.2.2 q).mp hq''))
            constructor
            · intro hk; exact ((onPath_symm CT.isTree).mp (onPath_of_opposite_sides CT.isTree hebd'.2.2 hk hq_opp).2)
            · intro hon
              by_contra hns
              have hk_opp : k ∈ side CT.isTree e.2 e.1 :=
                not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hebd'.2.2 k).not.mp hns)
              exact left_not_mem_side CT.isTree e.2 e.1 (treeConn_side CT.isTree hebd'.2.2.symm q hq_opp k hk_opp e.2 hon)
          have h1 : onPath CT.isTree q M eb.2 := (hmem_iff eb (Wb b) hqb hbconv hbsub heb_down M).mp hM_eb
          have h2 : onPath CT.isTree q M eS.2 := (hmem_iff eS (Wb bstar) hqS hSconv hSsub heS_down M).mp hM_eS
          -- Since both `eb.2` and `eS.2` lie on `treePath q M`, one lies on the prefix to the other!
          by_cases hlen : (treePath CT.isTree q eb.2).length ≤ (treePath CT.isTree q eS.2).length
          · left
            have hon : onPath CT.isTree q eS.2 eb.2 := by
              have hsp := treePath_eq_append CT.isTree h2
              have hm : eb.2 ∈ ((treePath CT.isTree q eS.2).append (treePath CT.isTree eS.2 M)).support := by
                rw [← hsp]; exact h1
              rw [Walk.mem_support_append_iff] at hm
              rcases hm with hl | hr
              · exact hl
              · have hl1 := treePath_length_eq_add CT.isTree h2
                have hl2 := treePath_length_eq_add CT.isTree hr
                have hl3 := treePath_length_eq_add CT.isTree h1
                have h0 : (treePath CT.isTree eS.2 eb.2).length = 0 := by omega
                rw [(treePath_length_eq_zero_iff CT.isTree).mp h0]; exact onPath_right CT.isTree _ _
            intro k hk
            rw [hmem_iff eb (Wb b) hqb hbconv hbsub heb_down k]
            exact onPath_trans CT.isTree ((hmem_iff eS (Wb bstar) hqS hSconv hSsub heS_down k).mp hk) hon
          · right
            have hon : onPath CT.isTree q eb.2 eS.2 := by
              have hsp := treePath_eq_append CT.isTree h1
              have hm : eS.2 ∈ ((treePath CT.isTree q eb.2).append (treePath CT.isTree eb.2 M)).support := by
                rw [← hsp]; exact h2
              rw [Walk.mem_support_append_iff] at hm
              rcases hm with hl | hr
              · exact hl
              · have hl1 := treePath_length_eq_add CT.isTree h1
                have hl2 := treePath_length_eq_add CT.isTree hr
                have hl3 := treePath_length_eq_add CT.isTree h2
                have h0 : (treePath CT.isTree eb.2 eS.2).length = 0 := by omega
                rw [(treePath_length_eq_zero_iff CT.isTree).mp h0]; exact onPath_right CT.isTree _ _
            intro k hk
            rw [hmem_iff eS (Wb bstar) hqS hSconv hSsub heS_down k]
            exact onPath_trans CT.isTree ((hmem_iff eb (Wb b) hqb hbconv hbsub heb_down k).mp hk) hon
        -- Deduce `Wb b ⊆ Wb bstar ∨ Wb bstar ⊆ Wb b`, then use maximality of `(Wb bstar).card`!
        have hcomp_W : Wb b ⊆ Wb bstar ∨ Wb bstar ⊆ Wb b := by
          rcases hcomp_sides with hsubS | hsubb
          · left; intro k hk
            by_contra hkS
            have : k ∈ side CT.isTree p q \ Wb bstar := Finset.mem_sdiff.mpr ⟨hbsub hk, hkS⟩
            rw [hsd_S, Finset.mem_insert] at this
            have hk_sd : k ∈ side CT.isTree p q \ Wb b := by
              rw [hsd_b, Finset.mem_insert]
              rcases this with rfl | hk'
              · exact Or.inl rfl
              · exact Or.inr (hsubS hk')
            exact (Finset.mem_sdiff.mp hk_sd).2 hk
          · right; intro k hk
            by_contra hkb
            have : k ∈ side CT.isTree p q \ Wb b := Finset.mem_sdiff.mpr ⟨hSsub hk, hkb⟩
            rw [hsd_b, Finset.mem_insert] at this
            have hk_sd : k ∈ side CT.isTree p q \ Wb bstar := by
              rw [hsd_S, Finset.mem_insert]
              rcases this with rfl | hk'
              · exact Or.inl rfl
              · exact Or.inr (hsubb hk')
            exact (Finset.mem_sdiff.mp hk_sd).2 hk
        rcases hcomp_W with h1 | h2
        · exact h1
        · have heq := Finset.eq_of_subset_of_card_le h2 (hmax_Wb b hb)
          rw [heq]
      -- Since `B_L ∩ A = ∅`, EVERY `b ∈ B_L` has `occSubtree b ⊆ side p q`, hence `(occSubtree b).erase L ⊆ Wb bstar`!
      have hcov_all : ∀ b ∈ adhesion CT PL L, (occSubtree CT b).erase L ⊆ Wb bstar := by
        intro b hb i hi
        have hb_dir : b ∈ dirVerts CT p q := Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨PL, hWsub hPLW, (Finset.mem_inter.mp hb).1⟩, hno_z b hb⟩
        have hi_side : i ∈ side CT.isTree p q :=
          (mem_dirVerts_iff_occSubtree_subset CT hpq b).mp hb_dir (Finset.mem_of_mem_erase hi)
        have hi_Wb : i ∈ Wb b := Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
            Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hi, hi_side⟩⟩)
        exact hWb_sub_star b hb hi_Wb
      -- Apply Lemma 5 (`simultaneous_restoration`) to `Z = adhesion CT PL L`!
      have hstar_wit : ∃ b' ∈ adhesion CT PL L, y ≠ b' ∧ Wb bstar ⊆ witnessRegion CT L y b' := by
        by_cases hby : bstar = y
        · subst hby
          refine ⟨y2, hy2BL, hyy2.symm, Finset.union_subset hW_wit ?_⟩
          exact (Finset.erase_subset_erase L Finset.inter_subset_left).trans
            (Finset.erase_subset_erase L Finset.subset_union_left)
        · refine ⟨bstar, hbstar, Ne.symm hby, Finset.union_subset ?_ ?_⟩
          · exact (hWocc y (Finset.mem_sdiff.mp hyTop).1 (Finset.mem_inter.mp hyBL).2).trans
              (Finset.erase_subset_erase L Finset.subset_union_left)
          · exact (Finset.erase_subset_erase L Finset.inter_subset_left).trans
              (Finset.erase_subset_erase L Finset.subset_union_right)
      obtain ⟨b', hb'BL, hyb', hsub_wit⟩ := hstar_wit
      have hsr := simultaneous_restoration CT ht hT hMin hnc hLP huniqL hyBL hb'BL hyb'
        (Finset.Subset.refl _) (fun b hb => (hcov_all b hb).trans hsub_wit)
      linarith
    -- Pick `z ∈ adhesion CT PL L ∩ adhesion CT p q`!
    obtain ⟨z, hzBL, hzA⟩ := hex_z
    have hyz_ne : y ≠ z := fun h => (Finset.mem_sdiff.mp hyTop).2 (h ▸ hzA)
    -- By Lemma 7 + `hhW_gt_t`, `z` touches AT LEAST TWO surviving components of `G[dirVerts p q \ D]`!
    have hz_two_comps : ∃ (u : V) (hu : u ∈ dirVerts CT p q \ D) (w : V) (hw : w ∈ dirVerts CT p q \ D),
        G.Adj z u ∧ G.Adj z w ∧
        ¬ (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
      by_contra hle1
      push Not at hle1
      have hDelta_U0 := restoration_across_adhesion CT ht hT hMin hnc hpq hzA hLs
        ⟨PL, hLP, huniqL, hzBL⟩ hDsub hDopt hle1
      let U₀ := occSubtree CT z ∩ side CT.isTree q p
      have hpU₀ : p ∈ U₀ := Finset.mem_inter.mpr
        ⟨by simp [occSubtree, (Finset.mem_inter.mp hzA).1], right_mem_side CT.isTree hpq.symm⟩
      have hU₀_conv : TreeConn CT.isTree U₀ :=
        treeConn_inter CT.isTree (CT.rip z) (treeConn_side CT.isTree hpq.symm)
      have hU₀W_eq := delta_union_eq_add_hDir CT t hpq hpU₀ hU₀_conv Finset.inter_subset_right
        hqW hWconv hWsub
      have hU₀W_conv : TreeConn CT.isTree (U₀ ∪ W) :=
        treeConn_union_of_adj CT.isTree hU₀_conv hWconv hpU₀ hqW hpq
      have hU₀W_sub : U₀ ∪ W ⊆ witnessRegion CT L y z := by
        refine Finset.union_subset ?_ ?_
        · intro i hi
          have hiz : i ∈ occSubtree CT z := (Finset.mem_inter.mp hi).1
          have hiL : i ≠ L := fun h => Finset.disjoint_left.mp (side_disjoint_symm CT.isTree hpq)
            hLs (h ▸ (Finset.mem_inter.mp hi).2)
          exact Finset.mem_erase.mpr ⟨hiL, Finset.mem_union_right _ hiz⟩
        · exact (hWocc y (Finset.mem_sdiff.mp hyTop).1 (Finset.mem_inter.mp hyBL).2).trans
            (Finset.erase_subset_erase L Finset.subset_union_left)
      have hlt_wit := (delta_mono CT t ⟨p, Finset.mem_union_left _ hpU₀⟩ hU₀W_conv
        (witnessRegion_treeConn CT hLP huniqL hyBL hzBL) hU₀W_sub).trans_lt
        (delta_witnessRegion_lt CT ht hT hMin hLP huniqL hyBL hzBL hyz_ne)
      linarith
    -- Since `y ∈ dirVerts p q \ D` and `G.Adj z y`, there is a surviving neighbor `v'` of `z`
    -- in a component OTHER than `C_y`!
    have hy_in_rem : y ∈ dirVerts CT p q \ D :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨q, right_mem_side CT.isTree hpq, (Finset.mem_sdiff.mp hyTop).1⟩,
         (Finset.mem_sdiff.mp hyTop).2⟩, hy_not_D⟩
    have hzy : G.Adj z y := CT.bag_clique q (Finset.mem_inter.mp hzA).2 (Finset.mem_sdiff.mp hyTop).1 hyz_ne.symm
    obtain ⟨v', hv'_rem, hzv', hv'_not_Cy⟩ : ∃ (v' : V) (hv' : v' ∈ dirVerts CT p q \ D), G.Adj z v' ∧
        ¬ (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨y, hy_in_rem⟩ ⟨v', hv'⟩ := by
      obtain ⟨u, hu, w, hw, hzu, hzw, hnr⟩ := hz_two_comps
      by_cases huy : (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨y, hy_in_rem⟩ ⟨u, hu⟩
      · exact ⟨w, hw, hzw, fun hwy => hnr (huy.symm.trans hwy)⟩
      · exact ⟨u, hu, hzu, huy⟩
    -- Pick a bag `B'` containing both `z` and `v'`; `B' ∈ side CT.isTree p q` and `B' ∉ W`!
    obtain ⟨B', hzB', hv'B'⟩ := CT.cover_edge z (Finset.mem_univ _) v' (Finset.mem_univ _) hzv'
    have hB'_side : B' ∈ side CT.isTree p q :=
      (mem_dirVerts_iff_occSubtree_subset CT hpq v').mp (Finset.sdiff_subset hv'_rem) (by simp [occSubtree, hv'B'])
    -- Every surviving vertex of `bagUnion CT W ∩ (dirVerts p q \ D)` is in `C_y` (adjacent or equal to `y`!)
    have hW_in_Cy : ∀ (u : V) (hu : u ∈ dirVerts CT p q \ D), u ∈ bagUnion CT W →
        (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨y, hy_in_rem⟩ ⟨u, hu⟩ := by
      intro u hu huW
      by_cases huy : u = y
      · have : (⟨u, hu⟩ : ((dirVerts CT p q \ D : Finset V) : Set V)) = ⟨y, hy_in_rem⟩ := Subtype.ext huy
        rw [this]
      · obtain ⟨i, hiW, hui⟩ := Finset.mem_biUnion.mp huW
        have hyi : y ∈ CT.bag i :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp (hWocc y (Finset.mem_sdiff.mp hyTop).1
            (Finset.mem_inter.mp hyBL).2 hiW)).2).2
        exact Adj.reachable (CT.bag_clique i hyi hui (Ne.symm huy))
    -- Similarly every surviving vertex in `CT.bag L` is in `C_y`!
    have hL_in_Cy : ∀ (u : V) (hu : u ∈ dirVerts CT p q \ D), u ∈ CT.bag L →
        (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨y, hy_in_rem⟩ ⟨u, hu⟩ := by
      intro u hu huL
      by_cases huy : u = y
      · have : (⟨u, hu⟩ : ((dirVerts CT p q \ D : Finset V) : Set V)) = ⟨y, hy_in_rem⟩ := Subtype.ext huy
        rw [this]
      · exact Adj.reachable (CT.bag_clique L (Finset.mem_inter.mp hyBL).2 huL (Ne.symm huy))
    -- Follow `treePath q B'` (every bag contains `z` and lies in `side p q`!) to the FIRST bag `Q`
    -- containing a surviving vertex outside `C_y`!
    let BadBag (B : Fin CT.n) : Prop :=
      ∃ (u : V) (hu : u ∈ dirVerts CT p q \ D), u ∈ CT.bag B ∧
        ¬ (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨y, hy_in_rem⟩ ⟨u, hu⟩
    have hB'_bad : BadBag B' := ⟨v', hv'_rem, hv'B', hv'_not_Cy⟩
    let BadOnPath := (treePath CT.isTree q B').support.toFinset.filter (fun B => BadBag B)
    have hB'_in_bad : B' ∈ BadOnPath :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.end_mem_support _), hB'_bad⟩
    obtain ⟨Q, hQ_mem, hQ_min⟩ := BadOnPath.exists_min_image
      (fun B => (treePath CT.isTree q B).length) ⟨B', hB'_in_bad⟩
    obtain ⟨hQ_on_qB', hQ_bad⟩ := Finset.mem_filter.mp hQ_mem
    rw [List.mem_toFinset] at hQ_on_qB'
    have hQ_not_W : Q ∉ W := fun hQW => by
      obtain ⟨u, hu, huQ, hunr⟩ := hQ_bad
      exact hunr (hW_in_Cy u hu (Finset.mem_biUnion.mpr ⟨Q, hQW, huQ⟩))
    have hQ_ne_L : Q ≠ L := fun hQL => by
      obtain ⟨u, hu, huQ, hunr⟩ := hQ_bad
      exact hunr (hL_in_Cy u hu (hQL ▸ huQ))
    have hQ_ne_q : Q ≠ q := fun h => hQ_not_W (h ▸ hqW)
    -- Define `W' = W ∪ ((treePath CT.isTree q Q).support.toFinset.erase Q)`!
    let P_pre := (treePath CT.isTree q Q).support.toFinset.erase Q
    let W' := W ∪ P_pre
    have hq_Ppre : q ∈ P_pre :=
      Finset.mem_erase.mpr ⟨hQ_ne_q.symm, List.mem_toFinset.mpr (Walk.start_mem_support _)⟩
    have hPpre_conv : TreeConn CT.isTree P_pre := by
      intro u hu v hv w hw
      rw [Finset.mem_erase, List.mem_toFinset] at hu hv ⊢
      have hw_on : onPath CT.isTree q Q w := by
        rcases onPath_or_of_onPath CT.isTree hw q with h1 | h2
        · exact onPath_trans CT.isTree hu.2 ((onPath_symm CT.isTree).mp h1)
        · exact onPath_trans CT.isTree hv.2 h2
      refine ⟨fun hwQ => ?_, hw_on⟩
      subst w
      -- `Q` is the endpoint of `treePath q Q`, cannot lie between `u, v ≠ Q` on `treePath q Q`!
      have hlen_u := treePath_length_eq_add CT.isTree hu.2
      have hlen_v := treePath_length_eq_add CT.isTree hv.2
      -- Look at `onPath u v Q`: `u` is on `q-Q`, `v` is on `q-Q`, so either `u` is on `q-v` or `v` is on `q-u`!
      rcases onPath_or_of_onPath CT.isTree hw q with h1 | h2
      · have hlu := treePath_length_eq_add CT.isTree ((onPath_symm CT.isTree).mp h1)
        have h0 : (treePath CT.isTree Q u).length = 0 := by omega
        exact hu.1 ((treePath_length_eq_zero_iff CT.isTree).mp h0).symm
      · have hlv := treePath_length_eq_add CT.isTree h2
        have h0 : (treePath CT.isTree Q v).length = 0 := by omega
        exact hv.1 ((treePath_length_eq_zero_iff CT.isTree).mp h0).symm
    have hW'_conv : TreeConn CT.isTree W' :=
      treeConn_union_of_inter_nonempty CT.isTree hWconv hPpre_conv hqW hq_Ppre
    have hQ_side : Q ∈ side CT.isTree p q :=
      treeConn_side CT.isTree hpq q (right_mem_side CT.isTree hpq) B' hB'_side Q hQ_on_qB'
    have hPpre_sub : P_pre ⊆ side CT.isTree p q := fun k hk =>
      treeConn_side CT.isTree hpq q (right_mem_side CT.isTree hpq) Q hQ_side k
        (List.mem_toFinset.mp (Finset.mem_of_mem_erase hk))
    have hW'_sub : W' ⊆ side CT.isTree p q := Finset.union_subset hWsub hPpre_sub
    have hPpre_z : P_pre ⊆ (occSubtree CT z).erase L := by
      intro k hk
      have hk_on_qQ : onPath CT.isTree q Q k := List.mem_toFinset.mp (Finset.mem_of_mem_erase hk)
      have hk_on_qB' : onPath CT.isTree q B' k := onPath_trans CT.isTree hQ_on_qB' hk_on_qQ
      have hzk : z ∈ CT.bag k := by
        have := CT.rip z q (by simp [(Finset.mem_inter.mp hzA).2]) B' (by simp [hzB']) k hk_on_qB'
        simpa using this
      refine Finset.mem_erase.mpr ⟨fun hkL => ?_, by simp [occSubtree, hzk]⟩
      subst k
      have hkQ := (Finset.mem_erase.mp hk).1
      have hqL : q ≠ L := fun h => hqLeaf (h ▸ ⟨PL, hLP, huniqL⟩)
      have hsplit := treePath_eq_append CT.isTree hk_on_qQ
      have hnd := (treePath_isPath CT.isTree q Q).support_nodup
      obtain ⟨R1, hLR1, _, h1⟩ := walk_cases_ne (treePath CT.isTree q L).reverse (Ne.symm hqL)
      obtain ⟨R2, hLR2, _, h2⟩ := walk_cases_ne (treePath CT.isTree L Q) hkQ
      have hR1 := huniqL R1 hLR1; have hR2 := huniqL R2 hLR2; subst R1; subst R2
      rw [hsplit, Walk.support_append, List.nodup_append] at hnd
      have hP1 : PL ∈ (treePath CT.isTree q L).support := by
        have : PL ∈ (treePath CT.isTree q L).reverse.support := by rw [h1]; simp
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hP2 : PL ∈ (treePath CT.isTree L Q).support.tail := by
        rw [h2, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
      exact hnd.2.2 PL hP1 PL hP2 rfl
    have hW'_int : ∀ k ∈ W', ¬ IsLeaf CT k := by
      intro k hk ⟨RK, hKR, huniqK⟩
      rcases Finset.mem_union.mp hk with hkW | hkP
      · exact hWint k hkW ⟨RK, hKR, huniqK⟩
      · obtain ⟨hkQ, hk_on⟩ := Finset.mem_erase.mp hkP
        rw [List.mem_toFinset] at hk_on
        by_cases hkq : k = q
        · subst k; exact hqLeaf ⟨RK, hKR, huniqK⟩
        · have hsplit := treePath_eq_append CT.isTree hk_on
          have hnd := (treePath_isPath CT.isTree q Q).support_nodup
          obtain ⟨R1, hKR1, _, h1⟩ := walk_cases_ne (treePath CT.isTree q k).reverse hkq
          obtain ⟨R2, hKR2, _, h2⟩ := walk_cases_ne (treePath CT.isTree k Q) hkQ
          have hR12 : R1 = R2 := (huniqK R1 hKR1).trans (huniqK R2 hKR2).symm
          subst R2
          rw [hsplit, Walk.support_append, List.nodup_append] at hnd
          have hP1 : R1 ∈ (treePath CT.isTree q k).support := by
            have : R1 ∈ (treePath CT.isTree q k).reverse.support := by rw [h1]; simp
            rwa [Walk.support_reverse, List.mem_reverse] at this
          have hP2 : R1 ∈ (treePath CT.isTree k Q).support.tail := by
            rw [h2, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
          exact hnd.2.2 R1 hP1 R1 hP2 rfl
    have hW'_wit : W' ⊆ witnessRegion CT L y z :=
      Finset.union_subset
        ((hWocc y (Finset.mem_sdiff.mp hyTop).1 (Finset.mem_inter.mp hyBL).2).trans
          (Finset.erase_subset_erase L Finset.subset_union_left))
        (hPpre_z.trans (Finset.erase_subset_erase L Finset.subset_union_right))
    -- Let `Q_prev` be the predecessor of `Q` on `treePath q Q` (`Q_prev ∈ W'`, `CT.T.Adj Q_prev Q`, `Q ∉ W'`)!
    obtain ⟨Qprev, hQQprev, restQ, hrQ⟩ := walk_cases_ne (treePath CT.isTree q Q).reverse hQ_ne_q
    have hQprev_Ppre : Qprev ∈ P_pre := by
      refine Finset.mem_erase.mpr ⟨hQQprev.ne.symm, List.mem_toFinset.mpr ?_⟩
      have : Qprev ∈ (treePath CT.isTree q Q).reverse.support := by rw [hrQ]; simp
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have hQprev_W' : Qprev ∈ W' := Finset.mem_union_right _ hQprev_Ppre
    have hQ_not_W' : Q ∉ W' := by
      simp only [W', Finset.mem_union, P_pre, Finset.mem_erase, not_or]
      exact ⟨hQ_not_W, fun h => h.1 rfl⟩
    have hQ_down : (Qprev, Q) ∈ downEdges CT p q W' :=
      Finset.mem_erase.mpr ⟨fun h => left_not_mem_side CT.isTree p q ((Prod.mk.inj h).2 ▸ hQ_side),
        mem_boundaryEdges_iff.mpr ⟨hQprev_W', hQ_not_W', hQQprev.symm⟩⟩
    have hPLL_down' : (PL, L) ∈ downEdges CT p q W' :=
      Finset.mem_erase.mpr ⟨fun h => left_not_mem_side CT.isTree p q ((Prod.mk.inj h).2 ▸ hLs),
        mem_boundaryEdges_iff.mpr ⟨Finset.mem_union_left _ hPLW,
          fun h => hW'_int L h ⟨PL, hLP, huniqL⟩, hLP.symm⟩⟩
    have hQ_ne_PL : (Qprev, Q) ≠ (PL, L) := fun h => hQ_ne_L (Prod.mk.inj h).2
    have hbr' := hbranch PL L hLP huniqL hLs y z hyBL hzBL hyz_ne W'
      (Finset.mem_union_left _ hqW) (Finset.mem_union_left _ hPLW) hW'_conv hW'_sub hW'_int hW'_wit
    have hQ_er : (Qprev, Q) ∈ (downEdges CT p q W').erase (PL, L) :=
      Finset.mem_erase.mpr ⟨hQ_ne_PL, hQ_down⟩
    have hcard_er' : ((downEdges CT p q W').erase (PL, L)).card = 1 := by
      have hpos := Finset.card_pos.mpr ⟨(Qprev, Q), hQ_er⟩; omega
    have huW'_0 : unmarkedIntro CT p q W' = 0 := by omega
    have hdown'_eq : downEdges CT p q W' = {(PL, L), (Qprev, Q)} := by
      have her_eq : (downEdges CT p q W').erase (PL, L) = {(Qprev, Q)} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hQ_er, fun e he => by
          obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard_er'
          rw [he0, Finset.mem_singleton] at he hQ_er; exact he.trans hQ_er.symm⟩
      rw [← Finset.insert_erase hPLL_down', her_eq]
    -- Every surviving vertex of `introVerts CT p q W'` belongs to `C_y`!
    have hI'_in_Cy : ∀ (u : V) (hu : u ∈ introVerts CT p q W' \ D),
        (G.induce ((dirVerts CT p q \ D : Finset V) : Set V)).Reachable ⟨y, hy_in_rem⟩
          ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.biUnion_subset_biUnion_of_subset_left CT.bag hW'_sub (Finset.mem_sdiff.mp (Finset.sdiff_subset hu)).1,
             (Finset.mem_sdiff.mp (Finset.sdiff_subset hu)).2⟩, (Finset.mem_sdiff.mp hu).2⟩⟩ := by
      intro u hu
      obtain ⟨huI', huD⟩ := Finset.mem_sdiff.mp hu
      have hu_rem : u ∈ dirVerts CT p q \ D := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.biUnion_subset_biUnion_of_subset_left CT.bag hW'_sub
          (Finset.mem_sdiff.mp huI').1, (Finset.mem_sdiff.mp huI').2⟩, huD⟩
      obtain ⟨B, hBW', huB⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp huI').1
      rcases Finset.mem_union.mp hBW' with hBW | hBP
      · exact hW_in_Cy u hu_rem (Finset.mem_biUnion.mpr ⟨B, hBW, huB⟩)
      · -- `B ∈ P_pre` has `(treePath q B).length < (treePath q Q).length`, so `¬ BadBag B` by `hQ_min`!
        by_contra hnr
        obtain ⟨hBQ, hB_on_qQ⟩ := Finset.mem_erase.mp hBP
        rw [List.mem_toFinset] at hB_on_qQ
        have hB_on_qB' : onPath CT.isTree q B' B := onPath_trans CT.isTree hQ_on_qB' hB_on_qQ
        have hB_in_bad : B ∈ BadOnPath :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hB_on_qB', u, hu_rem, huB, hnr⟩
        have hle := hQ_min B hB_in_bad
        have hlen := treePath_length_eq_add CT.isTree hB_on_qQ
        have h0 : (treePath CT.isTree B Q).length = 0 := by omega
        exact hBQ ((treePath_length_eq_zero_iff CT.isTree).mp h0)
    -- No surviving vertex of `introVerts CT p q W' \ D` occurs in `Q`!
    have hI'_not_Q : ∀ u ∈ introVerts CT p q W' \ D, u ∉ CT.bag Q := by
      intro u hu huQ
      obtain ⟨vQ, hvQ_rem, hvQQ, hvQ_nr⟩ := hQ_bad
      have hu_Cy := hI'_in_Cy u hu
      have huv : u ≠ vQ := fun h => hvQ_nr (by
        have : (⟨vQ, hvQ_rem⟩ : ((dirVerts CT p q \ D : Finset V) : Set V)) =
          ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.biUnion_subset_biUnion_of_subset_left CT.bag hW'_sub
              (Finset.mem_sdiff.mp (Finset.sdiff_subset hu)).1,
             (Finset.mem_sdiff.mp (Finset.sdiff_subset hu)).2⟩, (Finset.mem_sdiff.mp hu).2⟩⟩ :=
          Subtype.ext h.symm
        rw [this]; exact hu_Cy)
      exact hvQ_nr (hu_Cy.trans (Adj.reachable (CT.bag_clique Q huQ hvQQ huv)))
    -- Equation (22) & (23): Every `u ∈ introVerts CT p q W' \ D` lies in `adhesion CT PL L`,
    -- AND `(occSubtree CT u).erase L ⊆ W' ⊆ witnessRegion CT L y z`!
    have hI'_sub_BL : introVerts CT p q W' \ D ⊆ adhesion CT PL L := by
      intro u hu
      have huI' := Finset.sdiff_subset hu
      have hu_mk : IsMarked CT u := by
        by_contra hnm
        have hpos : 0 < unmarkedIntro CT p q W' :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huI', hnm⟩⟩
        omega
      obtain ⟨Mu, PMu, hMPMu, huniqMu, huPMu⟩ := hu_mk
      -- `Mu ∈ side p q \ W' = {L} ∪ side Qprev Q`!
      have hMu_side : Mu ∈ side CT.isTree p q := by
        by_contra hns
        have hMu_opp : Mu ∈ side CT.isTree q p :=
          not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hpq Mu).not.mp hns)
        obtain ⟨i, hiW', hui⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp huI').1
        obtain ⟨hp_on, hq_on⟩ := onPath_of_opposite_sides CT.isTree hpq (hW'_sub hiW') hMu_opp
        have hup : u ∈ CT.bag p := by
          have := CT.rip u i (by simp [hui]) Mu (by simp [(Finset.mem_inter.mp huPMu).2]) p hp_on; simpa using this
        have huq : u ∈ CT.bag q := by
          have := CT.rip u i (by simp [hui]) Mu (by simp [(Finset.mem_inter.mp huPMu).2]) q hq_on; simpa using this
        exact (Finset.mem_sdiff.mp huI').2 (Finset.mem_inter.mpr ⟨hup, huq⟩)
      have hMu_sd : Mu ∈ side CT.isTree p q \ W' :=
        Finset.mem_sdiff.mpr ⟨hMu_side, fun h => hW'_int Mu h ⟨PMu, hMPMu, huniqMu⟩⟩
      rw [side_sdiff_eq_biUnion_downEdges CT hpq (Finset.mem_union_left _ hqW) hW'_conv hW'_sub,
        hdown'_eq, Finset.biUnion_insert, Finset.singleton_biUnion, side_leaf CT hLP huniqL,
        Finset.mem_union, Finset.mem_singleton] at hMu_sd
      rcases hMu_sd with rfl | hMu_Q
      · have hPM : PMu = PL := huniqL PMu hMPMu
        exact hPM ▸ huPMu
      · exfalso
        -- `u ∈ bagUnion W'` and `u ∈ bag Mu` (`Mu ∈ side Qprev Q`) forces `u ∈ bag Q`!
        obtain ⟨i, hiW', hui⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp huI').1
        have hi_opp : i ∈ side CT.isTree Q Qprev := by
          rw [mem_side_iff_not_mem_side_symm CT.isTree hQQprev]
          intro hi'
          exact hQ_not_W' (hW'_conv Qprev hQprev_W' i hiW' Q ((mem_side_iff_onPath CT.isTree hQQprev.symm i).mp hi'))
        have hQ_on := (onPath_of_opposite_sides CT.isTree hQQprev.symm hMu_Q hi_opp).2
        have huQ : u ∈ CT.bag Q := by
          have := CT.rip u Mu (by simp [(Finset.mem_inter.mp huPMu).2]) i (by simp [hui]) Q hQ_on
          simpa using this
        exact hI'_not_Q u hu huQ
    have hI'_occ : ∀ u ∈ introVerts CT p q W' \ D, (occSubtree CT u).erase L ⊆ W' := by
      intro u hu i hi
      obtain ⟨hiL, hiu⟩ := Finset.mem_erase.mp hi
      have huI' := Finset.sdiff_subset hu
      have hu_dir : u ∈ dirVerts CT p q := Finset.mem_sdiff.mpr
        ⟨Finset.biUnion_subset_biUnion_of_subset_left CT.bag hW'_sub (Finset.mem_sdiff.mp huI').1,
         (Finset.mem_sdiff.mp huI').2⟩
      have hi_side : i ∈ side CT.isTree p q :=
        (mem_dirVerts_iff_occSubtree_subset CT hpq u).mp hu_dir hiu
      by_contra hiW'
      have hi_sd : i ∈ side CT.isTree p q \ W' := Finset.mem_sdiff.mpr ⟨hi_side, hiW'⟩
      rw [side_sdiff_eq_biUnion_downEdges CT hpq (Finset.mem_union_left _ hqW) hW'_conv hW'_sub,
        hdown'_eq, Finset.biUnion_insert, Finset.singleton_biUnion, side_leaf CT hLP huniqL,
        Finset.mem_union, Finset.mem_singleton] at hi_sd
      have hi_Q := hi_sd.resolve_left hiL
      obtain ⟨j, hjW', huj⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp huI').1
      have hj_opp : j ∈ side CT.isTree Q Qprev := by
        rw [mem_side_iff_not_mem_side_symm CT.isTree hQQprev]
        intro hj'
        exact hQ_not_W' (hW'_conv Qprev hQprev_W' j hjW' Q ((mem_side_iff_onPath CT.isTree hQQprev.symm j).mp hj'))
      have hQ_on := (onPath_of_opposite_sides CT.isTree hQQprev.symm hi_Q hj_opp).2
      have huQ : u ∈ CT.bag Q := by
        have := CT.rip u i hiu j (by simp [huj]) Q hQ_on; simpa using this
      exact hI'_not_Q u hu huQ
    -- Equation (24)–(25): Lower bound `a = |I(W') \ D| > t`!
    let a := (introVerts CT p q W' \ D).card
    have ha_gt_t : t < (a : ℝ) := by
      -- Disjoint decomposition `dirVerts p q = introVerts W' ⊔ dirVerts PL L ⊔ dirVerts Qprev Q`!
      have hX_sub_union : dirVerts CT p q ⊆
          (introVerts CT p q W' ∪ dirVerts CT PL L) ∪ dirVerts CT Qprev Q := by
        intro v hv
        by_cases hvW' : v ∈ bagUnion CT W'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hvW', (Finset.mem_sdiff.mp hv).2⟩))
        · have hmem : v ∈ Finset.univ \ bagUnion CT W' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW'⟩
          rw [bagUnion_compl_partition CT ⟨q, Finset.mem_union_left _ hqW⟩ hW'_conv, Finset.mem_biUnion] at hmem
          obtain ⟨e, hebd, hve⟩ := hmem
          have hene : e ≠ (q, p) := by
            intro h; subst h
            exact Finset.disjoint_left.mp (dirVerts_disjoint_symm CT hpq) hv hve
          have hedown : e ∈ downEdges CT p q W' := Finset.mem_erase.mpr ⟨hene, hebd⟩
          rw [hdown'_eq, Finset.mem_insert, Finset.mem_singleton] at hedown
          rcases hedown with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hve)
          · exact Finset.mem_union_right _ hve
      have hrem_sub : dirVerts CT p q \ D ⊆
          ((introVerts CT p q W' \ D) ∪ (dirVerts CT PL L \ D)) ∪ (dirVerts CT Qprev Q \ (D ∩ dirVerts CT Qprev Q)) := by
        intro v hv
        obtain ⟨hvX, hvD⟩ := Finset.mem_sdiff.mp hv
        rcases Finset.mem_union.mp (hX_sub_union hvX) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hI | hL
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hI, hvD⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL, hvD⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, fun h => hvD (Finset.mem_inter.mp h).1⟩)
      have hrem_eq : dirVerts CT p q \ D =
          ((introVerts CT p q W' \ D) ∪ (dirVerts CT PL L \ D)) ∪ (dirVerts CT Qprev Q \ (D ∩ dirVerts CT Qprev Q)) := by
        refine Finset.Subset.antisymm hrem_sub ?_
        refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
        · intro v hv
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.biUnion_subset_biUnion_of_subset_left CT.bag hW'_sub (Finset.mem_sdiff.mp (Finset.sdiff_subset hv)).1,
             (Finset.mem_sdiff.mp (Finset.sdiff_subset hv)).2⟩, (Finset.mem_sdiff.mp hv).2⟩
        · intro v hv
          have hL_sub_pq : dirVerts CT PL L ⊆ dirVerts CT p q := fun u hu =>
            (mem_dirVerts_iff_occSubtree_subset CT hpq u).mpr
              (((mem_dirVerts_iff_occSubtree_subset CT hLP.symm u).mp hu).trans
                (downEdge_side_ssubset CT hpq (Finset.mem_union_left _ hqW) hW'_conv hW'_sub hPLL_down').1)
          exact Finset.mem_sdiff.mpr ⟨hL_sub_pq (Finset.sdiff_subset hv), (Finset.mem_sdiff.mp hv).2⟩
        · intro v hv
          have hQ_sub_pq : dirVerts CT Qprev Q ⊆ dirVerts CT p q := fun u hu =>
            (mem_dirVerts_iff_occSubtree_subset CT hpq u).mpr
              (((mem_dirVerts_iff_occSubtree_subset CT hQQprev.symm u).mp hu).trans
                (downEdge_side_ssubset CT hpq (Finset.mem_union_left _ hqW) hW'_conv hW'_sub hQ_down).1)
          exact Finset.mem_sdiff.mpr ⟨hQ_sub_pq (Finset.sdiff_subset hv),
            fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨h, Finset.sdiff_subset hv⟩)⟩
      have hcl_IL : G.IsClique ((((introVerts CT p q W' \ D) ∪ (dirVerts CT PL L \ D)) : Finset V) : Set V) := by
        refine (CT.bag_clique L).subset (Finset.union_subset ?_ ?_)
        · exact fun u hu => (Finset.mem_inter.mp (hI'_sub_BL hu)).2
        · rw [dirVerts_leaf CT hLP huniqL]; exact Finset.sdiff_subset.trans Finset.sdiff_subset
      have hc_le : compCount G (dirVerts CT p q \ D) ≤
          1 + compCount G (dirVerts CT Qprev Q \ (D ∩ dirVerts CT Qprev Q)) := by
        rw [hrem_eq]
        calc compCount G _
            ≤ compCount G ((introVerts CT p q W' \ D) ∪ (dirVerts CT PL L \ D)) +
              compCount G (dirVerts CT Qprev Q \ (D ∩ dirVerts CT Qprev Q)) := compCount_union_le G _ _
          _ ≤ 1 + compCount G (dirVerts CT Qprev Q \ (D ∩ dirVerts CT Qprev Q)) :=
              Nat.add_le_add_right (compCount_le_one_of_clique G hcl_IL) _
      have hD_ge : ((introVerts CT p q W').card - a) + (D ∩ dirVerts CT Qprev Q).card ≤ D.card := by
        have hdisj_IQ : Disjoint (introVerts CT p q W' ∩ D) (D ∩ dirVerts CT Qprev Q) := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          exact (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hW'_conv
            (Finset.mem_of_mem_erase hQ_down) (Finset.mem_inter.mp h2).2)).2
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1
        have hsub_D : (introVerts CT p q W' ∩ D) ∪ (D ∩ dirVerts CT Qprev Q) ⊆ D :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
        have hsplit_I : (introVerts CT p q W' ∩ D).card + a = (introVerts CT p q W').card :=
          Finset.card_inter_add_card_sdiff _ _
        have hcard_u := Finset.card_le_card hsub_D
        rw [Finset.card_union_of_disjoint hdisj_IQ] at hcard_u
        omega
      have ha_le_I : a ≤ (introVerts CT p q W').card := Finset.card_le_card Finset.sdiff_subset
      have hqK_ge := le_qDir CT t Qprev Q (D := D ∩ dirVerts CT Qprev Q) Finset.inter_subset_right
      have hc_leR : (compCount G (dirVerts CT p q \ D) : ℝ) ≤
          1 + (compCount G (dirVerts CT Qprev Q \ (D ∩ dirVerts CT Qprev Q)) : ℝ) := by exact_mod_cast hc_le
      have hD_geR : ((introVerts CT p q W').card : ℝ) - (a : ℝ) +
          ((D ∩ dirVerts CT Qprev Q).card : ℝ) ≤ (D.card : ℝ) := by
        have hnat : (((introVerts CT p q W').card - a + (D ∩ dirVerts CT Qprev Q).card : ℕ) : ℝ) ≤ (D.card : ℝ) := by
          exact_mod_cast hD_ge
        rw [Nat.cast_add, Nat.cast_sub ha_le_I] at hnat
        exact hnat
      have hqJ_le : qDir CT t p q ≤ t + qDir CT t Qprev Q - ((introVerts CT p q W').card : ℝ) + (a : ℝ) := by
        rw [← hDopt]
        have hmul : t * (compCount G (dirVerts CT p q \ D) : ℝ) ≤
            t * (1 + (compCount G (dirVerts CT Qprev Q \ (D ∩ dirVerts CT Qprev Q)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hc_leR (by linarith)
        linarith
      have hhW'_le_a : hDir CT t p q W' ≤ (a : ℝ) := by
        rw [hDir, hdown'_eq, Finset.sum_pair hQ_ne_PL.symm, qDir_leaf CT (by linarith : 0 < t) hLP huniqL]
        linarith
      have hhW'_gt_t : t < hDir CT t p q W' := by
        have hacc := hDir_eq_accounting CT ht hT hMin hpq (Finset.mem_union_left _ hqW)
          hW'_conv hW'_sub hW'_int
        rw [hdown'_eq, Finset.sum_pair hQ_ne_PL.symm] at hacc
        have hEL := (EDir_leaf CT ht hT hLP huniqL).1
        have hEK := hIH Qprev Q hQQprev.symm
          (downEdge_side_ssubset CT hpq (Finset.mem_union_left _ hqW) hW'_conv hW'_sub hQ_down)
        have hu_nn : (0 : ℝ) ≤ (unmarkedIntro CT p q W' : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    -- Contradictory upper bound `a < t` via Lemma 5 on `Z = insert z (introVerts W' \ D)`!
    let Z := insert z (introVerts CT p q W' \ D)
    have hz_not_I' : z ∉ introVerts CT p q W' \ D := fun h =>
      (Finset.mem_sdiff.mp (Finset.sdiff_subset h)).2 hzA
    have hZ_card : Z.card = a + 1 := Finset.card_insert_of_notMem hz_not_I'
    have hZ_sub : Z ⊆ adhesion CT PL L := Finset.insert_subset hzBL hI'_sub_BL
    have hZ_cov : ∀ b ∈ Z, (occSubtree CT b).erase L ⊆ witnessRegion CT L y z := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbI'
      · exact Finset.erase_subset_erase L Finset.subset_union_right
      · exact (hI'_occ b hbI').trans hW'_wit
    have hsr := simultaneous_restoration CT ht hT hMin hnc hLP huniqL hyBL hzBL hyz_ne hZ_sub hZ_cov
    rw [hZ_card, Nat.cast_add, Nat.cast_one] at hsr
    linarith

/-! ### Section 8: Contradiction at an internal root -/

/-- Every tree on `n ≥ 3` vertices has a non-leaf vertex (degree ≥ 2). -/
lemma exists_non_leaf (h3 : 3 ≤ CT.n) : ∃ P₀ : Fin CT.n, ¬ IsLeaf CT P₀ := by
  -- Pick a leaf `L`, take its unique neighbor `P₀`: since `n ≥ 3`, `P₀` cannot be a leaf!
  have : Nonempty (Fin CT.n) := ⟨⟨0, CT.hn⟩⟩
  obtain ⟨L, _, P₀, hLP₀, huniqL⟩ := exists_leaf_ne CT (r := ⟨0, CT.hn⟩) (by omega)
  refine ⟨P₀, fun ⟨R, hP₀R, huniqP₀⟩ => ?_⟩
  have hRL : R = L := (huniqP₀ L hLP₀.symm).symm
  subst R
  -- Then every vertex of `CT.T` is `L` or `P₀`, contradicting `3 ≤ CT.n`!
  have hle2 : ∀ k : Fin CT.n, k = L ∨ k = P₀ := by
    intro k
    by_cases hkL : k = L
    · exact Or.inl hkL
    · obtain ⟨Q, hLQ, rest, hp⟩ := walk_cases_ne (treePath CT.isTree L k) (Ne.symm hkL)
      have hQP₀ := huniqL Q hLQ; subst Q
      cases rest with
      | nil => exact Or.inr rfl
      | @cons _ S _ hP₀S _ =>
        have hSL := huniqP₀ S hP₀S; subst S
        have hnd := (treePath_isPath CT.isTree L k).support_nodup
        rw [hp] at hnd; simp at hnd
  have huniv : (Finset.univ : Finset (Fin CT.n)) ⊆ {L, P₀} := fun k _ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hle2 k
  have hcard := Finset.card_le_card huniv
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hpair : ({L, P₀} : Finset (Fin CT.n)).card ≤ 2 := Finset.card_le_two
  omega

include CT in
/-- Root contradiction: no finite non-complete chordal graph is `t`-tough with every edge
critical for any `t > 1`. -/
lemma contradiction_at_root {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    (hnc : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) : False := by
  have h3 := three_le_n CT ht hT hMin hnc
  obtain ⟨P₀, hP₀_not_leaf⟩ := exists_non_leaf CT h3
  -- `P₀` has at least two distinct neighbors `q1 ≠ q2`!
  have htwo_nbrs : ∃ q1 q2 : Fin CT.n, q1 ≠ q2 ∧ CT.T.Adj P₀ q1 ∧ CT.T.Adj P₀ q2 := by
    have h1 : ∃ q1, CT.T.Adj P₀ q1 := by
      have hex : ∃ y : Fin CT.n, y ≠ P₀ := by
        by_contra hall; push Not at hall
        have : Fintype.card (Fin CT.n) ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
        rw [Fintype.card_fin] at this; omega
      obtain ⟨y, hy⟩ := hex
      obtain ⟨q1, hq1, _, _⟩ := walk_cases_ne (treePath CT.isTree P₀ y) (Ne.symm hy)
      exact ⟨q1, hq1⟩
    obtain ⟨q1, hq1⟩ := h1
    by_contra hno2
    push Not at hno2
    exact hP₀_not_leaf ⟨q1, hq1, fun q2 hq2 => by
      by_contra hne; exact hno2 q1 q2 (Ne.symm hne) hq1 hq2⟩
  obtain ⟨q1, q2, hq12, hP₀q1, hP₀q2⟩ := htwo_nbrs
  -- By Section 7 (`one_le_EDir`), `EDir CT t P₀ q1 ≥ 1`, so `mDir CT P₀ q1 ≥ 1 + t > 0`!
  have hE1 : 1 ≤ EDir CT t P₀ q1 := one_le_EDir CT ht hT hMin hnc CT.n P₀ q1 hP₀q1
    (by have := Finset.card_le_univ (side CT.isTree P₀ q1); rwa [Fintype.card_fin] at this)
  have hq1_ge := le_qDir_of_adj CT (by linarith : 0 < t) hP₀q1
  have hm1_pos : 0 < mDir CT P₀ q1 := by
    have : (0 : ℝ) < (mDir CT P₀ q1 : ℝ) := by unfold EDir at hE1; linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hm1_pos
  obtain ⟨hxA1, L, hL_side1, PL, hLP, huniqL, hxBL⟩ := Finset.mem_filter.mp hx
  -- Let `W = (treePath CT.isTree P₀ PL).support.toFinset`!
  let W := (treePath CT.isTree P₀ PL).support.toFinset
  have hP₀W : P₀ ∈ W := by simp [W, Walk.start_mem_support]
  have hPLW : PL ∈ W := by simp [W, Walk.end_mem_support]
  have hWconv : TreeConn CT.isTree W := by
    intro u hu v hv w hw
    rw [List.mem_toFinset] at hu hv ⊢
    rcases onPath_or_of_onPath CT.isTree hw P₀ with h1 | h2
    · exact onPath_trans CT.isTree hu ((onPath_symm CT.isTree).mp h1)
    · exact onPath_trans CT.isTree hv h2
  have hL_not_W : L ∉ W := by
    intro hLW
    rw [List.mem_toFinset] at hLW
    have hP₀L : P₀ ≠ L := fun h => hP₀_not_leaf (h ▸ ⟨PL, hLP, huniqL⟩)
    have hsplit := treePath_eq_append CT.isTree hLW
    obtain ⟨R, hLR, _, h1⟩ := walk_cases_ne (treePath CT.isTree P₀ L).reverse (Ne.symm hP₀L)
    have hRPL := huniqL R hLR; subst R
    have hnd := (treePath_isPath CT.isTree P₀ PL).support_nodup
    rw [hsplit, Walk.support_append, List.nodup_append] at hnd
    have hPL1 : PL ∈ (treePath CT.isTree P₀ L).support := by
      have : PL ∈ (treePath CT.isTree P₀ L).reverse.support := by rw [h1]; simp
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have hPL2 : PL ∈ (treePath CT.isTree L PL).support.tail := by
      rw [treePath_adj CT.isTree hLP]; simp
    exact hnd.2.2 PL hPL1 PL hPL2 rfl
  have hWint : ∀ k ∈ W, ¬ IsLeaf CT k := by
    intro k hk ⟨R, hKR, huniqK⟩
    by_cases hkP₀ : k = P₀
    · subst k; exact hP₀_not_leaf ⟨R, hKR, huniqK⟩
    · by_cases hkPL : k = PL
      · subst k
        obtain ⟨S, hPLS, _, h1⟩ := walk_cases_ne (treePath CT.isTree PL P₀) hkP₀
        have hSL : S = L := (huniqK S hPLS).trans (huniqK L hLP.symm).symm
        subst S
        have hLmem : L ∈ W := by
          rw [List.mem_toFinset]
          have : L ∈ (treePath CT.isTree PL P₀).support := by rw [h1]; simp
          exact (onPath_symm CT.isTree).mp this
        exact hL_not_W hLmem
      · rw [List.mem_toFinset] at hk
        have hsplit := treePath_eq_append CT.isTree hk
        have hnd := (treePath_isPath CT.isTree P₀ PL).support_nodup
        obtain ⟨S1, hkS1, _, h1⟩ := walk_cases_ne (treePath CT.isTree P₀ k).reverse hkP₀
        obtain ⟨S2, hkS2, _, h2⟩ := walk_cases_ne (treePath CT.isTree k PL) hkPL
        have hS12 : S1 = S2 := (huniqK S1 hkS1).trans (huniqK S2 hkS2).symm
        subst S2
        rw [hsplit, Walk.support_append, List.nodup_append] at hnd
        have h1' : S1 ∈ (treePath CT.isTree P₀ k).support := by
          have : S1 ∈ (treePath CT.isTree P₀ k).reverse.support := by rw [h1]; simp
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have h2' : S1 ∈ (treePath CT.isTree k PL).support.tail := by
          rw [h2, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
        exact hnd.2.2 S1 h1' S1 h2' rfl
  -- Upper bound (27): `W ⊆ witnessRegion CT L x y`, so `Δ(W) < t + 1`!
  have hcardL := leaf_sep_ge_two_mul CT (by linarith) hT hLP
  have hcardL_gt1 : 1 < (adhesion CT PL L).card := by
    have h2 : 2 < (adhesion CT PL L).card := by
      have : (2 : ℝ) < ((adhesion CT PL L).card : ℝ) := by linarith
      exact_mod_cast this
    omega
  obtain ⟨y, hyBL, hxy⟩ := Finset.exists_mem_ne hcardL_gt1 x
  have hW_wit : W ⊆ witnessRegion CT L x y := by
    intro k hk
    refine Finset.mem_erase.mpr ⟨fun h => hL_not_W (h ▸ hk), Finset.mem_union_left _ ?_⟩
    rw [List.mem_toFinset] at hk
    have hPL_on : onPath CT.isTree P₀ L PL := by
      have hpath : ((treePath CT.isTree P₀ PL).append (Walk.cons hLP.symm Walk.nil)).IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
        rw [List.nodup_append]
        refine ⟨(treePath_isPath CT.isTree P₀ PL).support_nodup, List.nodup_singleton L, ?_⟩
        intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb; subst hab
        exact hL_not_W (List.mem_toFinset.mpr ha)
      have heq := treePath_eq_of_isPath CT.isTree hpath
      unfold onPath; rw [← heq, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support _)
    exact CT.rip x P₀ (by simp [(Finset.mem_inter.mp hxA1).1]) L
      (by simp [(Finset.mem_inter.mp hxBL).2]) k (onPath_trans CT.isTree hPL_on hk)
  have hDelta_lt : Delta CT t W < t + 1 :=
    (delta_mono CT t ⟨P₀, hP₀W⟩ hWconv (witnessRegion_treeConn CT hLP huniqL hxBL hyBL) hW_wit).trans_lt
      (delta_witnessRegion_lt CT ht hT hMin hLP huniqL hxBL hyBL hxy.symm)
  -- Root counting identity: `Δ(W) = u_root(W) + ∑_{e ∈ ∂W} EDir e.1 e.2`!
  let M_all : Finset V := (bagUnion CT W).filter (fun v => IsMarked CT v)
  let M_e : (Fin CT.n × Fin CT.n) → Finset V := fun e =>
    (adhesion CT e.1 e.2).filter fun v => ∃ M ∈ side CT.isTree e.1 e.2, MarkedBy CT v M
  have hpart_root : M_all = (boundaryEdges CT.T W).biUnion M_e := by
    ext v
    simp only [M_all, M_e, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hvW, M, hMM⟩
      obtain ⟨PM, hMPM, huniqM, hvPM⟩ := hMM
      have hM_not_W : M ∉ W := fun h => hWint M h ⟨PM, hMPM, huniqM⟩
      obtain ⟨e, ⟨hebd, hMe⟩, _⟩ := existsUnique_boundary_of_not_mem CT.isTree ⟨P₀, hP₀W⟩ hWconv hM_not_W
      have hebd' := mem_boundaryEdges_iff.mp hebd
      obtain ⟨i, hiW, hvi⟩ := Finset.mem_biUnion.mp hvW
      have hi_opp : i ∈ side CT.isTree e.2 e.1 := by
        rw [mem_side_iff_not_mem_side_symm CT.isTree hebd'.2.2.symm]
        intro hi'
        exact hebd'.2.1 (hWconv e.1 hebd'.1 i hiW e.2 ((mem_side_iff_onPath CT.isTree hebd'.2.2 i).mp hi'))
      obtain ⟨he1_on, he2_on⟩ := onPath_of_opposite_sides CT.isTree hebd'.2.2 hMe hi_opp
      have hve1 : v ∈ CT.bag e.1 := by
        have := CT.rip v M (by simp [(Finset.mem_inter.mp hvPM).2]) i (by simp [hvi]) e.1 he1_on; simpa using this
      have hve2 : v ∈ CT.bag e.2 := by
        have := CT.rip v M (by simp [(Finset.mem_inter.mp hvPM).2]) i (by simp [hvi]) e.2 he2_on; simpa using this
      exact ⟨e, hebd, Finset.mem_inter.mpr ⟨hve1, hve2⟩, M, hMe, PM, hMPM, huniqM, hvPM⟩
    · rintro ⟨e, hebd, hvAe, M, _, hMM⟩
      exact ⟨Finset.mem_biUnion.mpr ⟨e.1, (mem_boundaryEdges_iff.mp hebd).1,
        (Finset.mem_inter.mp hvAe).1⟩, M, hMM⟩
  have hdisj_Me : (boundaryEdges CT.T W : Set (Fin CT.n × Fin CT.n)).PairwiseDisjoint M_e := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨_, M1, hM1, hMM1⟩ := Finset.mem_filter.mp hv1
    obtain ⟨_, M2, hM2, hMM2⟩ := Finset.mem_filter.mp hv2
    have hMeq := markedBy_unique CT ht hT hMin hMM1 hMM2
    subst hMeq
    exact Finset.disjoint_left.mp
      (boundary_sides_pairwiseDisjoint CT.isTree ⟨P₀, hP₀W⟩ hWconv he1 he2 hne) hM1 hM2
  have hcard_root : ∑ e ∈ boundaryEdges CT.T W, mDir CT e.1 e.2 ≤ (bagUnion CT W).card := by
    have h1 : M_all.card = ∑ e ∈ boundaryEdges CT.T W, (M_e e).card := by
      rw [hpart_root, Finset.card_biUnion (fun e1 he1 e2 he2 hne => hdisj_Me he1 he2 hne)]
    have h2 : M_all.card ≤ (bagUnion CT W).card := Finset.card_le_card (Finset.filter_subset _ _)
    change ∑ e ∈ boundaryEdges CT.T W, (M_e e).card ≤ _
    omega
  have hDelta_ge : ∑ e ∈ boundaryEdges CT.T W, EDir CT t e.1 e.2 ≤ Delta CT t W := by
    have hcardR : (∑ e ∈ boundaryEdges CT.T W, (mDir CT e.1 e.2 : ℝ)) ≤ ((bagUnion CT W).card : ℝ) := by
      exact_mod_cast hcard_root
    rw [Delta]
    simp only [EDir, Finset.sum_sub_distrib]
    linarith
  -- Both `(PL, L)` and `(P₀, q2)` are distinct boundary edges of `W`!
  have hPLL_bd : (PL, L) ∈ boundaryEdges CT.T W :=
    mem_boundaryEdges_iff.mpr ⟨hPLW, hL_not_W, hLP.symm⟩
  -- Check `q2 ∉ W` (because `W ⊆ insert P₀ (side P₀ q1)` while `q2 ∈ side q1 P₀`!)
  have hq2_not_W : q2 ∉ W := by
    intro hq2W
    -- `PL ∈ insert P₀ (side P₀ q1)`, so every bag of `W` lies in `insert P₀ (side P₀ q1)`!
    have hPL_in : PL = P₀ ∨ PL ∈ side CT.isTree P₀ q1 := by
      by_cases h : PL = P₀
      · exact Or.inl h
      · right
        by_contra hns
        have hPL_opp : PL ∈ side CT.isTree q1 P₀ :=
          not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hP₀q1 PL).not.mp hns)
        obtain ⟨hL_eq, hPL_eq⟩ := adj_across_side_eq CT.isTree hP₀q1 hL_side1 hPL_opp hLP
        exact h hPL_eq
    have hq2_side : q2 ∈ side CT.isTree q1 P₀ := by
      rw [mem_side_iff]
      intro hq1_on
      rw [onPath, treePath_adj CT.isTree hP₀q2] at hq1_on
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hq1_on
      rcases hq1_on with h | h
      · exact hP₀q1.ne.symm h
      · exact hq12 h
    rw [List.mem_toFinset] at hq2W
    rcases hPL_in with rfl | hPL_s1
    · rw [treePath_self, Walk.support_nil, List.mem_singleton] at hq2W
      exact hP₀q2.ne.symm hq2W
    · -- `P₀` is on `q2 - PL` (since `q2 ∈ side q1 P₀` and `PL ∈ side P₀ q1`), contradicting `q2 ∈ (treePath P₀ PL).support`!
      have hP₀_on := (onPath_of_opposite_sides CT.isTree hP₀q1 hPL_s1 hq2_side).1
      have hl1 := treePath_length_eq_add CT.isTree hq2W
      have hl2 := treePath_length_eq_add CT.isTree ((onPath_symm CT.isTree).mp hP₀_on)
      rw [treePath_adj CT.isTree hP₀q2, Walk.length_cons, Walk.length_nil] at hl1
      rw [treePath_adj CT.isTree hP₀q2.symm, Walk.length_cons, Walk.length_nil] at hl2
      omega
  have hP₀q2_bd : (P₀, q2) ∈ boundaryEdges CT.T W :=
    mem_boundaryEdges_iff.mpr ⟨hP₀W, hq2_not_W, hP₀q2⟩
  have hbd_ne : (PL, L) ≠ (P₀, q2) := by
    intro h
    have hLq2 : L = q2 := (Prod.mk.inj h).2
    subst hLq2
    -- `L ∈ side P₀ q1`, while `q2 ∉ side P₀ q1`!
    have hq2_ns : L ∉ side CT.isTree P₀ q1 := by
      rw [mem_side_iff_not_mem_side_symm CT.isTree hP₀q1, not_not, mem_side_iff]
      intro hq1_on
      rw [onPath, treePath_adj CT.isTree hP₀q2] at hq1_on
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hq1_on
      rcases hq1_on with h | h
      · exact hP₀q1.ne.symm h
      · exact hq12 h
    exact hq2_ns hL_side1
  have hE_all_nn : ∀ e ∈ boundaryEdges CT.T W, 0 ≤ EDir CT t e.1 e.2 := fun e he => by
    have hge1 := one_le_EDir CT ht hT hMin hnc CT.n e.1 e.2 (mem_boundaryEdges_iff.mp he).2.2
      (by have := Finset.card_le_univ (side CT.isTree e.1 e.2); rwa [Fintype.card_fin] at this)
    linarith
  have hE_q2 : 1 ≤ EDir CT t P₀ q2 := one_le_EDir CT ht hT hMin hnc CT.n P₀ q2 hP₀q2
    (by have := Finset.card_le_univ (side CT.isTree P₀ q2); rwa [Fintype.card_fin] at this)
  have hE_L := (EDir_leaf CT ht hT hLP huniqL).1
  have hpair_sub : ({(PL, L), (P₀, q2)} : Finset _) ⊆ boundaryEdges CT.T W := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hsum_ge : EDir CT t PL L + EDir CT t P₀ q2 ≤ ∑ e ∈ boundaryEdges CT.T W, EDir CT t e.1 e.2 := by
    calc EDir CT t PL L + EDir CT t P₀ q2
        = ∑ e ∈ ({(PL, L), (P₀, q2)} : Finset _), EDir CT t e.1 e.2 :=
            (Finset.sum_pair (f := fun e : Fin CT.n × Fin CT.n => EDir CT t e.1 e.2) hbd_ne).symm
      _ ≤ ∑ e ∈ boundaryEdges CT.T W, EDir CT t e.1 e.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun e he _ => hE_all_nn e he)
  linarith

end Induction

end PresencisProofs.Arxiv260305100

namespace Arxiv.«2603.05100»

open SimpleGraph Mathoverflow210811 PresencisProofs.Arxiv260305100

/-- No finite non-complete chordal graph is minimally $t$-tough for any $t > 1$.
`IsMinimallyTough` already excludes complete graphs. -/
theorem no_minimally_tough_chordal_above_one :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsChordal →
      ∀ t : ℝ, 1 < t → ¬ IsMinimallyTough G t := by
  intro V _ G hChordal t ht hMinTough
  have hnc := exists_nonadj_of_isMinimallyTough hMinTough
  have ⟨a, _, _, _⟩ := hnc
  have hconn := connected_of_isTough (by linarith) hMinTough.1.1 ⟨a⟩
  obtain ⟨CT⟩ := exists_cliqueTree G hChordal hconn ⟨a⟩
  exact contradiction_at_root CT ht hMinTough.1.1 hMinTough.2 hnc

end Arxiv.«2603.05100»
