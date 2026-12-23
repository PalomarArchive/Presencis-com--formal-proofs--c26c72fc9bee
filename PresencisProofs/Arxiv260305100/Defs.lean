module

public import Mathlib

@[expose] public section

/-!
# Definitions and Basic Graph Lemmas for `arXiv:2603.05100`

Contains the verbatim definitions of `SimpleGraph.IsChordal` and
`Mathoverflow210811.{numComponents, IsTough, HasToughness, IsMinimallyTough}` together with
foundational helpers on induced subgraphs, connected-component counting, and toughness.
-/

namespace SimpleGraph

variable {V : Type*}

/-- A graph is *chordal* if it contains no induced cycle of length `k ≥ 4`. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G

end SimpleGraph

namespace Mathoverflow210811

open SimpleGraph

variable {V : Type*}

/-- The number of connected components of the graph $G - S$ obtained from $G$ by deleting the
vertices in $S$. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- A graph $G$ is $t$-tough if deleting any set $S$ of vertices that disconnects the graph
leaves at most $|S| / t$ components, that is, $t \cdot c(G - S) \leq |S|$ whenever
$c(G - S) > 1$ [KaVa18]. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The toughness of $G$ is $t$: the graph is $t$-tough, but not $t'$-tough for any $t' > t$. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- A graph $G$ is minimally $t$-tough if the toughness of $G$ is $t$ and the deletion of any
edge from $G$ decreases the toughness [KSV18]. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

end Mathoverflow210811

namespace PresencisProofs.Arxiv260305100

open SimpleGraph Mathoverflow210811
open scoped Classical

/-- Number of connected components of the induced subgraph `G[X]` for a finite set `X : Finset V`. -/
noncomputable def compCount {V : Type*} (G : SimpleGraph V) (X : Finset V) : ℕ :=
  Nat.card (G.induce (X : Set V)).ConnectedComponent

lemma compCount_eq_numComponents_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    numComponents G (S : Set V) = compCount G Sᶜ := by
  unfold numComponents compCount
  rw [Finset.coe_compl]

lemma numComponents_eq_compCount_sdiff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    numComponents G (S : Set V) = compCount G (Finset.univ \ S) := by
  rw [compCount_eq_numComponents_compl, Finset.compl_eq_univ_sdiff]

/-- Lift a vertex function constant on adjacent vertices to connected components. -/
def compLift {V α : Type*} {G : SimpleGraph V}
    (f : V → α) (hf : ∀ u v, G.Adj u v → f u = f v) : G.ConnectedComponent → α :=
  Quot.lift f (fun _ _ ⟨p⟩ => by
    induction p with
    | nil => rfl
    | cons hab p ih => exact (hf _ _ hab).trans (ih ⟨p⟩))

@[simp] lemma compLift_mk {V α : Type*} {G : SimpleGraph V}
    (f : V → α) (hf : ∀ u v, G.Adj u v → f u = f v) (v : V) :
    compLift f hf (G.connectedComponentMk v) = f v := rfl

lemma compCount_empty {V : Type*} (G : SimpleGraph V) : compCount G ∅ = 0 := by
  unfold compCount
  rw [Finset.coe_empty]
  have : IsEmpty (G.induce (∅ : Set V)).ConnectedComponent := by
    refine ⟨fun c => ?_⟩
    induction c using ConnectedComponent.ind with | _ v => exact v.2
  exact Nat.card_eq_zero.mpr (Or.inl this)

lemma compCount_pos_of_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) {X : Finset V} (hX : X.Nonempty) :
    0 < compCount G X := by
  unfold compCount
  obtain ⟨v, hv⟩ := hX
  have : Nonempty (G.induce (X : Set V)).ConnectedComponent :=
    ⟨(G.induce (X : Set V)).connectedComponentMk ⟨v, hv⟩⟩
  exact Nat.card_pos

lemma compCount_eq_one_of_clique {V : Type*} [Fintype V]
    (G : SimpleGraph V) {X : Finset V} (hX : X.Nonempty) (hcl : G.IsClique (X : Set V)) :
    compCount G X = 1 := by
  unfold compCount
  obtain ⟨v0, hv0⟩ := hX
  have : Nonempty (G.induce (X : Set V)).ConnectedComponent :=
    ⟨(G.induce (X : Set V)).connectedComponentMk ⟨v0, hv0⟩⟩
  have : Subsingleton (G.induce (X : Set V)).ConnectedComponent := by
    refine ⟨fun c d => ?_⟩
    induction c using ConnectedComponent.ind with | _ u =>
    induction d using ConnectedComponent.ind with | _ w =>
    by_cases h : u = w
    · rw [h]
    · exact ConnectedComponent.sound (Adj.reachable (hcl u.2 w.2 (fun heq => h (Subtype.ext heq))))
  exact Nat.card_unique

lemma compCount_le_one_of_clique {V : Type*} [Fintype V]
    (G : SimpleGraph V) {X : Finset V} (hcl : G.IsClique (X : Set V)) :
    compCount G X ≤ 1 := by
  by_cases hX : X.Nonempty
  · exact (compCount_eq_one_of_clique G hX hcl).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, compCount_empty]
    omega

/-- Any `IsTough` complete graph is `t`-tough for all `t`. -/
lemma isTough_top_aux {V : Type*} (t : ℝ) : IsTough (⊤ : SimpleGraph V) t := by
  intro S hS
  exfalso
  have hsub : Subsingleton ((⊤ : SimpleGraph V).induce Sᶜ).ConnectedComponent := by
    refine ⟨fun c d => ?_⟩
    induction c using ConnectedComponent.ind with | _ v =>
    induction d using ConnectedComponent.ind with | _ w =>
    by_cases hvw : v = w
    · rw [hvw]
    · exact ConnectedComponent.sound (Adj.reachable (by simpa [Subtype.ext_iff] using hvw))
  have : numComponents (⊤ : SimpleGraph V) S ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- A minimally `t`-tough graph is non-complete, hence has two distinct non-adjacent vertices. -/
lemma exists_nonadj_of_isMinimallyTough {V : Type*} {G : SimpleGraph V} {t : ℝ}
    (h : IsMinimallyTough G t) : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra hno
  push Not at hno
  have htop : G = ⊤ := by
    ext a b
    simp only [top_adj]
    exact ⟨fun hab => hab.ne, fun hne => hno a b hne⟩
  rw [htop] at h
  exact h.1.2 (t + 1) (lt_add_one t) (isTough_top_aux (t + 1))

/-- A finite `t`-tough graph (`t > 0`) on a nonempty vertex set is connected. -/
lemma connected_of_isTough {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℝ}
    (ht : 0 < t) (hT : IsTough G t) (hne : Nonempty V) : G.Connected := by
  have hle : numComponents G ∅ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 := hT ∅ hgt
    simp only [Set.ncard_empty, Nat.cast_zero] at h1
    have hc : (0 : ℝ) < (numComponents G ∅ : ℝ) := by exact_mod_cast (by omega : 0 < numComponents G ∅)
    nlinarith
  have hsub : Subsingleton (G.induce (∅ : Set V)ᶜ).ConnectedComponent := by
    unfold numComponents at hle
    exact Finite.card_le_one_iff_subsingleton.mp hle
  refine ⟨fun u v => ?_⟩
  have hcomp : (G.induce (∅ : Set V)ᶜ).connectedComponentMk ⟨u, by simp⟩ =
      (G.induce (∅ : Set V)ᶜ).connectedComponentMk ⟨v, by simp⟩ := Subsingleton.elim _ _
  have hreach := ConnectedComponent.exact hcomp
  obtain ⟨w⟩ := hreach
  exact ⟨w.map (Embedding.induce _).toHom⟩

/-- An induced subgraph of a chordal graph is chordal. -/
lemma isChordal_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) (S : Set V) :
    (G.induce S).IsChordal := by
  intro k hk ⟨f⟩
  exact hG k hk ⟨(Embedding.induce S).comp f⟩

/-- Component count of a disjoint union of sets with no edges between them is the sum. -/
lemma compCount_union_of_no_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    compCount G (X ∪ Y) = compCount G X + compCount G Y := by
  unfold compCount
  let e : (G.induce ((X ∪ Y : Finset V) : Set V)).ConnectedComponent ≃
      (G.induce (X : Set V)).ConnectedComponent ⊕ (G.induce (Y : Set V)).ConnectedComponent :=
    { toFun := compLift
        (fun v =>
          if hv : v.1 ∈ X then
            Sum.inl ((G.induce (X : Set V)).connectedComponentMk ⟨v.1, hv⟩)
          else
            Sum.inr ((G.induce (Y : Set V)).connectedComponentMk ⟨v.1, by
              have hmem : v.1 ∈ X ∪ Y := v.2
              exact (Finset.mem_union.mp hmem).resolve_left hv⟩))
        (by
          intro u w huw
          by_cases hu : u.1 ∈ X
          · have hw : w.1 ∈ X := by
              by_contra hwn
              have hwy : w.1 ∈ Y := (Finset.mem_union.mp w.2).resolve_left hwn
              exact hno u.1 hu w.1 hwy huw
            simp only [hu, hw, dite_true]
            exact congrArg Sum.inl (ConnectedComponent.sound (Adj.reachable huw))
          · have huy : u.1 ∈ Y := (Finset.mem_union.mp u.2).resolve_left hu
            have hw : w.1 ∉ X := by
              intro hwx
              exact hno w.1 hwx u.1 huy huw.symm
            simp only [hu, hw, dite_false]
            exact congrArg Sum.inr (ConnectedComponent.sound (Adj.reachable huw)))
      invFun := fun s =>
        match s with
        | Sum.inl c =>
            compLift
              (fun v => (G.induce ((X ∪ Y : Finset V) : Set V)).connectedComponentMk
                ⟨v.1, Finset.mem_union_left Y v.2⟩)
              (fun _ _ huw => ConnectedComponent.sound (Adj.reachable huw)) c
        | Sum.inr c =>
            compLift
              (fun v => (G.induce ((X ∪ Y : Finset V) : Set V)).connectedComponentMk
                ⟨v.1, Finset.mem_union_right X v.2⟩)
              (fun _ _ huw => ConnectedComponent.sound (Adj.reachable huw)) c
      left_inv := fun c => by
        induction c using ConnectedComponent.ind with | _ v =>
        by_cases hv : v.1 ∈ X <;> simp [hv]
      right_inv := fun s => by
        rcases s with c | c
        · induction c using ConnectedComponent.ind with | _ v =>
          have hv : v.1 ∈ X := v.2
          simp [hv]
        · induction c using ConnectedComponent.ind with | _ v =>
          have hv : v.1 ∉ X := fun hx => Finset.disjoint_left.mp hdisj hx v.2
          simp [hv] }
  rw [Nat.card_congr e, Nat.card_sum]

/-- Component count of a finite disjoint union with no cross-edges is the sum of component counts. -/
lemma compCount_biUnion_of_no_edges {V ι : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset ι) (f : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint f)
    (hno : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, ¬ G.Adj x y) :
    compCount G (I.biUnion f) = ∑ i ∈ I, compCount G (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [compCount_empty]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj_as : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (fun heq => ha (heq ▸ hb))
    have hno_as : ∀ x ∈ f a, ∀ y ∈ s.biUnion f, ¬ G.Adj x y := by
      intro x hx y hy
      obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy
      exact hno a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun heq => ha (heq ▸ hb)) x hx y hyb
    rw [compCount_union_of_no_edges G hdisj_as hno_as]
    congr 1
    exact ih (hdisj.subset (Finset.subset_insert a s))
      (fun i hi j hj hij => hno i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)

/-- Component count of a union `X ∪ Y` is at most `compCount G X + compCount G Y` (subadditivity). -/
lemma compCount_union_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X Y : Finset V) :
    compCount G (X ∪ Y) ≤ compCount G X + compCount G Y := by
  unfold compCount
  let f : (G.induce (X : Set V)).ConnectedComponent ⊕ (G.induce (Y : Set V)).ConnectedComponent →
      (G.induce ((X ∪ Y : Finset V) : Set V)).ConnectedComponent :=
    Sum.elim
      (compLift
        (fun v => (G.induce ((X ∪ Y : Finset V) : Set V)).connectedComponentMk
          ⟨v.1, Finset.mem_union_left Y v.2⟩)
        (fun _ _ h => ConnectedComponent.sound (Adj.reachable h)))
      (compLift
        (fun v => (G.induce ((X ∪ Y : Finset V) : Set V)).connectedComponentMk
          ⟨v.1, Finset.mem_union_right X v.2⟩)
        (fun _ _ h => ConnectedComponent.sound (Adj.reachable h)))
  have hsurj : Function.Surjective f := by
    intro c
    induction c using ConnectedComponent.ind with | _ v =>
    rcases Finset.mem_union.mp v.2 with hv | hv
    · exact ⟨Sum.inl ((G.induce (X : Set V)).connectedComponentMk ⟨v.1, hv⟩), rfl⟩
    · exact ⟨Sum.inr ((G.induce (Y : Set V)).connectedComponentMk ⟨v.1, hv⟩), rfl⟩
  calc Nat.card (G.induce ((X ∪ Y : Finset V) : Set V)).ConnectedComponent
      ≤ Nat.card ((G.induce (X : Set V)).ConnectedComponent ⊕
          (G.induce (Y : Set V)).ConnectedComponent) := Nat.card_le_card_of_surjective f hsurj
    _ = Nat.card (G.induce (X : Set V)).ConnectedComponent +
        Nat.card (G.induce (Y : Set V)).ConnectedComponent := Nat.card_sum

lemma walk_cases_ne {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hne : a ≠ b) :
    ∃ u, ∃ h : G.Adj a u, ∃ rest : G.Walk u b, p = Walk.cons h rest := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h rest => exact ⟨_, h, rest, rfl⟩

@[simp] lemma walk_head?_support {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.support.head? = some a := by
  cases p <;> rfl

lemma walk_support_eq_cons_tail {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> rfl

lemma walk_support_getElem_zero {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (h0 : 0 < p.support.length) : p.support[0]'h0 = a := by
  cases p <;> rfl

end PresencisProofs.Arxiv260305100
