module

public import PresencisProofs.Arxiv260305100.Defs

@[expose] public section

/-!
# Chordal Graphs, Simplicial Vertices, and Clique Trees

Proves:
1. Unique-path geometry of finite trees (`treePath`, `onPath`, `side`, `TreeConn`, `boundaryEdges`).
2. Helly property for subtrees of a finite tree.
3. Every inclusion-minimal separator in a finite chordal graph is a clique.
4. Every finite connected non-complete chordal graph has two non-adjacent simplicial vertices.
5. Every nonempty finite connected chordal graph admits a clique tree `(T, bag)` whose bags
   are pairwise incomparable cliques covering all vertices and edges with running intersection.
-/

namespace PresencisProofs.Arxiv260305100

open SimpleGraph
open scoped Classical

/-! ### Part 1: Unique-path geometry of finite trees -/

section TreeAPI

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath {T : SimpleGraph ι} (hT : T.IsTree) (u v : ι) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma treePath_isPath {T : SimpleGraph ι} (hT : T.IsTree) (u v : ι) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma treePath_eq_of_isPath {T : SimpleGraph ι} (hT : T.IsTree) {u v : ι}
    {p : T.Walk u v} (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

lemma treePath_self {T : SimpleGraph ι} (hT : T.IsTree) (u : ι) :
    treePath hT u u = Walk.nil :=
  (treePath_eq_of_isPath hT Walk.IsPath.nil).symm

lemma treePath_adj {T : SimpleGraph ι} (hT : T.IsTree) {u v : ι} (h : T.Adj u v) :
    treePath hT u v = Walk.cons h Walk.nil :=
  (treePath_eq_of_isPath hT (Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]))).symm

lemma treePath_reverse {T : SimpleGraph ι} (hT : T.IsTree) (u v : ι) :
    (treePath hT u v).reverse = treePath hT v u :=
  treePath_eq_of_isPath hT (treePath_isPath hT u v).reverse

/-- `w` lies on the unique path from `u` to `v` in tree `T`. -/
def onPath {T : SimpleGraph ι} (hT : T.IsTree) (u v w : ι) : Prop :=
  w ∈ (treePath hT u v).support

lemma onPath_left {T : SimpleGraph ι} (hT : T.IsTree) (u v : ι) : onPath hT u v u :=
  Walk.start_mem_support _

lemma onPath_right {T : SimpleGraph ι} (hT : T.IsTree) (u v : ι) : onPath hT u v v :=
  Walk.end_mem_support _

lemma onPath_symm {T : SimpleGraph ι} (hT : T.IsTree) {u v w : ι} :
    onPath hT u v w ↔ onPath hT v u w := by
  unfold onPath
  rw [← treePath_reverse hT u v, Walk.support_reverse, List.mem_reverse]

lemma onPath_self_iff {T : SimpleGraph ι} (hT : T.IsTree) (u w : ι) :
    onPath hT u u w ↔ w = u := by
  simp [onPath, treePath_self]

/-- Splitting the unique path at an interior vertex `w`. -/
lemma treePath_eq_append {T : SimpleGraph ι} (hT : T.IsTree) {u v w : ι}
    (hw : onPath hT u v w) :
    treePath hT u v = (treePath hT u w).append (treePath hT w v) := by
  have hp := treePath_isPath hT u v
  have h1 : ((treePath hT u v).takeUntil w hw).IsPath := hp.takeUntil hw
  have h2 : ((treePath hT u v).dropUntil w hw).IsPath := hp.dropUntil hw
  rw [← treePath_eq_of_isPath hT h1, ← treePath_eq_of_isPath hT h2]
  exact (Walk.take_spec (treePath hT u v) hw).symm

lemma treePath_length_eq_add {T : SimpleGraph ι} (hT : T.IsTree) {u v w : ι}
    (hw : onPath hT u v w) :
    (treePath hT u v).length = (treePath hT u w).length + (treePath hT w v).length := by
  have h := congrArg Walk.length (treePath_eq_append hT hw)
  rwa [Walk.length_append] at h

lemma treePath_length_eq_zero_iff {T : SimpleGraph ι} (hT : T.IsTree) {u v : ι} :
    (treePath hT u v).length = 0 ↔ u = v := by
  constructor
  · intro h
    cases hp : treePath hT u v with
    | nil => rfl
    | cons _ _ => rw [hp] at h; simp at h
  · rintro rfl; simp [treePath_self]

lemma onPath_trans {T : SimpleGraph ι} (hT : T.IsTree) {u v w x : ι}
    (hw : onPath hT u v w) (hx : onPath hT u w x) : onPath hT u v x := by
  unfold onPath
  rw [treePath_eq_append hT hw, Walk.mem_support_append_iff]
  exact Or.inl hx

lemma onPath_trans_right {T : SimpleGraph ι} (hT : T.IsTree) {u v w x : ι}
    (hw : onPath hT u v w) (hx : onPath hT w v x) : onPath hT u v x := by
  unfold onPath
  rw [treePath_eq_append hT hw, Walk.mem_support_append_iff]
  exact Or.inr hx

/-- Triangle property: if `x` lies on the `u-v` path and `w` is any vertex, then `x` lies on
either the `u-w` path or the `w-v` path. -/
lemma onPath_or_of_onPath {T : SimpleGraph ι} (hT : T.IsTree) {u v x : ι}
    (hx : onPath hT u v x) (w : ι) : onPath hT u w x ∨ onPath hT w v x := by
  have hpeq : ((treePath hT u w).append (treePath hT w v)).bypass = treePath hT u v :=
    treePath_eq_of_isPath hT ((treePath hT u w).append (treePath hT w v)).bypass_isPath
  have hsub := Walk.support_bypass_subset_support ((treePath hT u w).append (treePath hT w v))
  rw [hpeq] at hsub
  have hmem := hsub hx
  rw [Walk.mem_support_append_iff] at hmem
  exact hmem

/-- For an edge `p - q` of a tree `T`, `side hT p q` is the set of vertices on the `q`-side of
the edge `pq` (those whose unique path from `q` does not pass through `p`). -/
noncomputable def side {T : SimpleGraph ι} (hT : T.IsTree) (p q : ι) : Finset ι :=
  Finset.univ.filter fun k => ¬ onPath hT q k p

lemma mem_side_iff {T : SimpleGraph ι} (hT : T.IsTree) (p q k : ι) :
    k ∈ side hT p q ↔ ¬ onPath hT q k p := by
  simp [side]

lemma right_mem_side {T : SimpleGraph ι} (hT : T.IsTree) {p q : ι} (hadj : T.Adj p q) :
    q ∈ side hT p q := by
  rw [mem_side_iff, onPath_self_iff]
  exact hadj.ne

lemma left_not_mem_side {T : SimpleGraph ι} (hT : T.IsTree) (p q : ι) :
    p ∉ side hT p q := by
  rw [mem_side_iff]
  push Not
  exact onPath_right hT q p

lemma mem_side_iff_onPath {T : SimpleGraph ι} (hT : T.IsTree) {p q : ι} (hadj : T.Adj p q)
    (k : ι) : k ∈ side hT p q ↔ onPath hT p k q := by
  constructor
  · intro hk
    rw [mem_side_iff] at hk
    have hp : (Walk.cons hadj (treePath hT q k)).IsPath :=
      Walk.IsPath.cons (treePath_isPath hT q k) hk
    have heq := treePath_eq_of_isPath hT hp
    unfold onPath
    rw [← heq]
    simp
  · intro hq
    rw [mem_side_iff]
    intro hp
    have hlen1 := treePath_length_eq_add hT hq
    have hlen2 := treePath_length_eq_add hT hp
    rw [treePath_adj hT hadj] at hlen1
    rw [treePath_adj hT hadj.symm] at hlen2
    simp only [Walk.length_cons, Walk.length_nil] at hlen1 hlen2
    omega

lemma treePath_eq_cons_of_mem_side {T : SimpleGraph ι} (hT : T.IsTree) {p q k : ι}
    (hadj : T.Adj p q) (hk : k ∈ side hT p q) :
    treePath hT p k = Walk.cons hadj (treePath hT q k) := by
  have hp : (Walk.cons hadj (treePath hT q k)).IsPath :=
    Walk.IsPath.cons (treePath_isPath hT q k) ((mem_side_iff hT p q k).mp hk)
  exact (treePath_eq_of_isPath hT hp).symm

lemma mem_side_iff_not_mem_side_symm {T : SimpleGraph ι} (hT : T.IsTree) {p q : ι}
    (hadj : T.Adj p q) (k : ι) : k ∈ side hT p q ↔ k ∉ side hT q p := by
  rw [mem_side_iff_onPath hT hadj, mem_side_iff, not_not]

lemma side_disjoint_symm {T : SimpleGraph ι} (hT : T.IsTree) {p q : ι} (hadj : T.Adj p q) :
    Disjoint (side hT p q) (side hT q p) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  exact ((mem_side_iff_not_mem_side_symm hT hadj k).mp hk1) hk2

lemma side_union_symm {T : SimpleGraph ι} (hT : T.IsTree) {p q : ι} (hadj : T.Adj p q) :
    side hT p q ∪ side hT q p = Finset.univ := by
  ext k
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases h : k ∈ side hT q p
  · exact Or.inr h
  · exact Or.inl ((mem_side_iff_not_mem_side_symm hT hadj k).mpr h)

lemma onPath_of_opposite_sides {T : SimpleGraph ι} (hT : T.IsTree) {p q a b : ι}
    (hadj : T.Adj p q) (ha : a ∈ side hT p q) (hb : b ∈ side hT q p) :
    onPath hT a b p ∧ onPath hT a b q := by
  have h1 : (Walk.cons hadj.symm (treePath hT p b)).IsPath :=
    Walk.IsPath.cons (treePath_isPath hT p b) ((mem_side_iff hT q p b).mp hb)
  have hqa : ¬ onPath hT q a p := (mem_side_iff hT p q a).mp ha
  have hdisj : ∀ x, x ∈ (treePath hT a q).support → x ∈ (treePath hT p b).support → False := by
    intro x hxa hxb
    have hxq : x ∈ side hT p q := by
      rw [mem_side_iff]
      intro hpx
      exact hqa (onPath_trans hT ((onPath_symm hT).mp hxa) hpx)
    have hxp : x ∈ side hT q p := by
      rw [mem_side_iff]
      intro hqx
      exact ((mem_side_iff hT q p b).mp hb) (onPath_trans hT hxb hqx)
    exact Finset.disjoint_left.mp (side_disjoint_symm hT hadj) hxq hxp
  have hwalk : ((treePath hT a q).append (Walk.cons hadj.symm (treePath hT p b))).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    simp only [Walk.support_cons, List.tail_cons]
    rw [List.nodup_append]
    refine ⟨(treePath_isPath hT a q).support_nodup, (treePath_isPath hT p b).support_nodup, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    exact hdisj x hx1 hy2
  have heq := treePath_eq_of_isPath hT hwalk
  constructor
  · unfold onPath
    rw [← heq, Walk.mem_support_append_iff]
    exact Or.inr (by simp)
  · unfold onPath
    rw [← heq, Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)

lemma adj_across_side_eq {T : SimpleGraph ι} (hT : T.IsTree) {p q a b : ι}
    (hadj : T.Adj p q) (ha : a ∈ side hT p q) (hb : b ∈ side hT q p) (hab : T.Adj a b) :
    a = q ∧ b = p := by
  obtain ⟨hp, hq⟩ := onPath_of_opposite_sides hT hadj ha hb
  rw [onPath, treePath_adj hT hab] at hp hq
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  have hap : a ≠ p := fun h => left_not_mem_side hT p q (h ▸ ha)
  have hbq : b ≠ q := fun h => left_not_mem_side hT q p (h ▸ hb)
  exact ⟨(hq.resolve_right (Ne.symm hbq)).symm, (hp.resolve_left (Ne.symm hap)).symm⟩

/-- A subset `U : Finset ι` is tree-convex (equivalently connected in `T`). -/
def TreeConn {T : SimpleGraph ι} (hT : T.IsTree) (U : Finset ι) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ∀ w, onPath hT u v w → w ∈ U

lemma treeConn_singleton {T : SimpleGraph ι} (hT : T.IsTree) (u : ι) :
    TreeConn hT {u} := by
  intro a ha b hb w hw
  simp only [Finset.mem_singleton] at ha hb ⊢
  rw [ha, hb] at hw
  exact (onPath_self_iff hT u w).mp hw

lemma treeConn_side {T : SimpleGraph ι} (hT : T.IsTree) {p q : ι} (_hadj : T.Adj p q) :
    TreeConn hT (side hT p q) := by
  intro u hu v hv w hw
  rw [mem_side_iff] at hu hv ⊢
  intro hwp
  rcases onPath_or_of_onPath hT hw q with h1 | h2
  · exact hu (onPath_trans hT ((onPath_symm hT).mp h1) hwp)
  · exact hv (onPath_trans hT h2 hwp)

lemma treeConn_union_of_inter_nonempty {T : SimpleGraph ι} (hT : T.IsTree)
    {U₁ U₂ : Finset ι} (h1 : TreeConn hT U₁) (h2 : TreeConn hT U₂)
    {r : ι} (hr1 : r ∈ U₁) (hr2 : r ∈ U₂) :
    TreeConn hT (U₁ ∪ U₂) := by
  intro u hu v hv w hw
  rcases onPath_or_of_onPath hT hw r with h | h
  · rcases Finset.mem_union.mp hu with hu1 | hu2
    · exact Finset.mem_union_left _ (h1 u hu1 r hr1 w h)
    · exact Finset.mem_union_right _ (h2 u hu2 r hr2 w h)
  · rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact Finset.mem_union_left _ (h1 r hr1 v hv1 w h)
    · exact Finset.mem_union_right _ (h2 r hr2 v hv2 w h)

lemma treeConn_union_of_adj {T : SimpleGraph ι} (hT : T.IsTree)
    {U₁ U₂ : Finset ι} (h1 : TreeConn hT U₁) (h2 : TreeConn hT U₂)
    {a b : ι} (ha : a ∈ U₁) (hb : b ∈ U₂) (hab : T.Adj a b) :
    TreeConn hT (U₁ ∪ U₂) := by
  intro u hu v hv w hw
  rcases onPath_or_of_onPath hT hw a with h | h
  · rcases Finset.mem_union.mp hu with hu1 | hu2
    · exact Finset.mem_union_left _ (h1 u hu1 a ha w h)
    · rcases onPath_or_of_onPath hT h b with h' | h'
      · exact Finset.mem_union_right _ (h2 u hu2 b hb w h')
      · rw [onPath, treePath_adj hT hab.symm] at h'
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h'
        rcases h' with rfl | rfl
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ ha
  · rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact Finset.mem_union_left _ (h1 a ha v hv1 w h)
    · rcases onPath_or_of_onPath hT h b with h' | h'
      · rw [onPath, treePath_adj hT hab] at h'
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h'
        rcases h' with rfl | rfl
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_right _ (h2 b hb v hv2 w h')

lemma treeConn_inter {T : SimpleGraph ι} (hT : T.IsTree) {U₁ U₂ : Finset ι}
    (h1 : TreeConn hT U₁) (h2 : TreeConn hT U₂) : TreeConn hT (U₁ ∩ U₂) := by
  intro u hu v hv w hw
  rw [Finset.mem_inter] at hu hv ⊢
  exact ⟨h1 u hu.1 v hv.1 w hw, h2 u hu.2 v hv.2 w hw⟩

/-- Boundary directed edges leaving a nonempty tree-convex set `U`:
pairs `(p, q)` with `p ∈ U`, `q ∉ U`, `T.Adj p q`. -/
noncomputable def boundaryEdges (T : SimpleGraph ι) (U : Finset ι) : Finset (ι × ι) :=
  (U ×ˢ (Finset.univ \ U)).filter fun e => T.Adj e.1 e.2

lemma mem_boundaryEdges_iff {T : SimpleGraph ι} {U : Finset ι} {e : ι × ι} :
    e ∈ boundaryEdges T U ↔ e.1 ∈ U ∧ e.2 ∉ U ∧ T.Adj e.1 e.2 := by
  simp [boundaryEdges, and_assoc]

/-- Along any walk starting in `U` and ending outside `U`, there is a boundary step `(x, y)`
such that the remaining suffix stays outside `U`... in fact simply a step `(x, y)` with `x ∈ U`,
`y ∉ U` along the walk. -/
lemma exists_boundary_step_on_walk {T : SimpleGraph ι} {U : Finset ι} {a b : ι}
    (w : T.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ x y, T.Adj x y ∧ x ∈ U ∧ y ∉ U ∧ x ∈ w.support ∧ y ∈ w.support ∧
      ∃ w' : T.Walk y b, w'.support ⊆ w.support := by
  induction w with
  | nil => exact absurd ha hb
  | @cons u v c huv w ih =>
    by_cases hv : v ∈ U
    · obtain ⟨x, y, hxy, hxU, hyU, hxw, hyw, w', hw'⟩ := ih hv hb
      exact ⟨x, y, hxy, hxU, hyU, List.mem_cons_of_mem _ hxw, List.mem_cons_of_mem _ hyw,
        w', fun z hz => List.mem_cons_of_mem _ (hw' hz)⟩
    · exact ⟨u, v, huv, ha, hv, List.mem_cons_self, List.mem_cons_of_mem _ (Walk.start_mem_support _),
        w, fun z hz => List.mem_cons_of_mem _ hz⟩

/-- Every vertex outside a nonempty tree-convex `U` lies in `side hT e.1 e.2` for a unique
boundary edge `e ∈ boundaryEdges T U`. -/
lemma existsUnique_boundary_of_not_mem {T : SimpleGraph ι} (hT : T.IsTree)
    {U : Finset ι} (hU : U.Nonempty) (hconv : TreeConn hT U) {k : ι} (hk : k ∉ U) :
    ∃! e, e ∈ boundaryEdges T U ∧ k ∈ side hT e.1 e.2 := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨x, y, hxy, hxU, hyU, _, hyw, _, _⟩ :=
    exists_boundary_step_on_walk (treePath hT u k) hu hk
  have hk_side : k ∈ side hT x y := by
    rw [mem_side_iff]
    intro hx_on
    have hu_side : u ∈ side hT y x := by
      rw [mem_side_iff_not_mem_side_symm hT hxy.symm]
      intro hu'
      exact hyU (hconv x hxU u hu y ((mem_side_iff_onPath hT hxy u).mp hu'))
    have hk_other : k ∈ side hT y x := (mem_side_iff_not_mem_side_symm hT hxy.symm k).mpr (by
      rw [mem_side_iff]; push Not; exact hx_on)
    have hy_in : y ∈ side hT y x := treeConn_side hT hxy.symm u hu_side k hk_other y hyw
    exact left_not_mem_side hT y x hy_in
  refine ⟨(x, y), ⟨mem_boundaryEdges_iff.mpr ⟨hxU, hyU, hxy⟩, hk_side⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨he, hkpq⟩
  rw [mem_boundaryEdges_iff] at he
  obtain ⟨hpU, hqU, hpq⟩ := he
  have hp_side_yx : p ∈ side hT y x := by
    rw [mem_side_iff_not_mem_side_symm hT hxy.symm]
    intro hp'
    exact hyU (hconv x hxU p hpU y ((mem_side_iff_onPath hT hxy p).mp hp'))
  have hx_side_qp : x ∈ side hT q p := by
    rw [mem_side_iff_not_mem_side_symm hT hpq.symm]
    intro hx'
    exact hqU (hconv p hpU x hxU q ((mem_side_iff_onPath hT hpq x).mp hx'))
  have hx_on_pk : onPath hT p k x :=
    ((onPath_symm hT).mp (onPath_of_opposite_sides hT hxy hk_side hp_side_yx).1)
  have hp_on_xk : onPath hT x k p :=
    ((onPath_symm hT).mp (onPath_of_opposite_sides hT hpq hkpq hx_side_qp).1)
  have hlen1 := treePath_length_eq_add hT hx_on_pk
  have hlen2 := treePath_length_eq_add hT hp_on_xk
  have hpx_len : (treePath hT p x).length = 0 := by omega
  have hpx : p = x := (treePath_length_eq_zero_iff hT).mp hpx_len
  subst hpx
  have h1 := treePath_eq_cons_of_mem_side hT hpq hkpq
  have h2 := treePath_eq_cons_of_mem_side hT hxy hk_side
  have h12 : (Walk.cons hpq (treePath hT q k)).support = (Walk.cons hxy (treePath hT y k)).support := by
    rw [← h1, ← h2]
  simp only [Walk.support_cons, List.cons.injEq] at h12
  have hqy : q = y := by
    have := congrArg List.head? h12.2
    simp only [walk_head?_support, Option.some.injEq] at this
    exact this
  subst hqy
  rfl

/-- All `side hT e.1 e.2` for `e ∈ boundaryEdges T U` are pairwise disjoint and stay outside `U`. -/
lemma side_subset_compl_of_boundary {T : SimpleGraph ι} (hT : T.IsTree)
    {U : Finset ι} (hconv : TreeConn hT U) {e : ι × ι} (he : e ∈ boundaryEdges T U) :
    side hT e.1 e.2 ⊆ Finset.univ \ U := by
  rw [mem_boundaryEdges_iff] at he
  intro k hk
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ k, fun hkU => ?_⟩
  exact he.2.1 (hconv e.1 he.1 k hkU e.2 ((mem_side_iff_onPath hT he.2.2 k).mp hk))

lemma boundary_sides_pairwiseDisjoint {T : SimpleGraph ι} (hT : T.IsTree)
    {U : Finset ι} (hU : U.Nonempty) (hconv : TreeConn hT U) :
    ((boundaryEdges T U : Finset (ι × ι)) : Set (ι × ι)).PairwiseDisjoint
      (fun e => side hT e.1 e.2) := by
  intro e1 he1 e2 he2 hne
  rw [Function.onFun, Finset.disjoint_left]
  intro k hk1 hk2
  have hkU : k ∉ U := (Finset.mem_sdiff.mp (side_subset_compl_of_boundary hT hconv he1 hk1)).2
  obtain ⟨e, _, huniq⟩ := existsUnique_boundary_of_not_mem hT hU hconv hkU
  exact hne ((huniq e1 ⟨he1, hk1⟩).trans (huniq e2 ⟨he2, hk2⟩).symm)

lemma biUnion_boundary_sides {T : SimpleGraph ι} (hT : T.IsTree)
    {U : Finset ι} (hU : U.Nonempty) (hconv : TreeConn hT U) :
    (boundaryEdges T U).biUnion (fun e => side hT e.1 e.2) = Finset.univ \ U := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, hk⟩
    exact (Finset.mem_sdiff.mp (side_subset_compl_of_boundary hT hconv he hk)).2
  · intro hk
    obtain ⟨e, he, _⟩ := existsUnique_boundary_of_not_mem hT hU hconv hk
    exact ⟨e, he.1, he.2⟩

/-- Enlarging `U` by an adjacent vertex `q` (`p ∈ U, q ∉ U, T.Adj p q`) replaces `(p, q)` in
`boundaryEdges T U` by all `(q, r)` with `T.Adj q r` and `r ≠ p`. -/
lemma boundaryEdges_insert_adj {T : SimpleGraph ι} (hT : T.IsTree)
    {U : Finset ι} (hU : U.Nonempty) (hconv : TreeConn hT U)
    {p q : ι} (hp : p ∈ U) (hq : q ∉ U) (hpq : T.Adj p q) :
    boundaryEdges T (insert q U) =
      (boundaryEdges T U).erase (p, q) ∪
        ((Finset.univ.filter fun r => T.Adj q r ∧ r ≠ p).image fun r => (q, r)) := by
  ext ⟨a, b⟩
  simp only [mem_boundaryEdges_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, not_or]
  constructor
  · rintro ⟨haq | haU, ⟨hbq, hbU⟩, hab⟩
    · right
      refine ⟨b, ⟨haq ▸ hab, fun hbp => hbU (hbp ▸ hp)⟩, haq.symm, rfl⟩
    · left
      refine ⟨fun h => hbq (Prod.mk.inj h).2, haU, hbU, hab⟩
  · rintro (⟨hne, haU, hbU, hab⟩ | ⟨r, ⟨hqr, hrp⟩, rfl, rfl⟩)
    · have hbq : b ≠ q := by
        intro hbq
        have hab' : T.Adj a q := hbq ▸ hab
        have hp_mem : q ∈ side hT p q := right_mem_side hT hpq
        have ha_mem : q ∈ side hT a q := right_mem_side hT hab'
        obtain ⟨e, _, huniq⟩ := existsUnique_boundary_of_not_mem hT hU hconv hq
        have he1 := huniq (p, q) ⟨mem_boundaryEdges_iff.mpr ⟨hp, hq, hpq⟩, hp_mem⟩
        have he2 := huniq (a, q) ⟨mem_boundaryEdges_iff.mpr ⟨haU, hq, hab'⟩, ha_mem⟩
        have heq := he2.trans he1.symm
        exact hne (hbq.symm ▸ heq)
      exact ⟨Or.inr haU, ⟨hbq, hbU⟩, hab⟩
    · refine ⟨Or.inl rfl, ⟨hqr.ne.symm, ?_⟩, hqr⟩
      intro hrU
      have hpath : (Walk.cons hpq (Walk.cons hqr Walk.nil)).IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hqr.ne])) ?_
        simp [hpq.ne, hrp.symm]
      have hqon : onPath hT p r q := by
        unfold onPath
        rw [← treePath_eq_of_isPath hT hpath]
        simp
      exact hq (hconv p hp r hrU q hqon)

lemma treeConn_insert_adj {T : SimpleGraph ι} (hT : T.IsTree)
    {U : Finset ι} (hconv : TreeConn hT U) {p q : ι} (hp : p ∈ U) (hpq : T.Adj p q) :
    TreeConn hT (insert q U) := by
  have : insert q U = U ∪ {q} := by ext x; simp
  rw [this]
  exact treeConn_union_of_adj hT hconv (treeConn_singleton hT q) hp (Finset.mem_singleton_self q) hpq

/-! ### Part 2: Helly property for subtrees of a finite tree -/

/-- For any root `r` and nonempty tree-convex set `U`, the vertex `u ∈ U` minimizing
`(treePath hT r u).length` lies on `treePath hT r v` for EVERY `v ∈ U`. -/
lemma exists_closest_onPath {T : SimpleGraph ι} (hT : T.IsTree) (r : ι)
    {U : Finset ι} (hU : U.Nonempty) (hconv : TreeConn hT U) :
    ∃ u ∈ U, ∀ v ∈ U, onPath hT r v u := by
  obtain ⟨u, hu, hmin⟩ := U.exists_min_image (fun x => (treePath hT r x).length) hU
  refine ⟨u, hu, fun v hv => ?_⟩
  by_contra hnot
  -- Let `w` be the last vertex common to `treePath r u` and `treePath r v`...
  -- Even simpler: let `x` be the vertex of `U` closest to `r` on `treePath r v`? No:
  -- Every vertex `w` on `treePath u v` belongs to `U` (by `hconv`)!
  -- By `onPath_or_of_onPath`, `treePath r u` and `treePath r v` split at a vertex `w` on `treePath u v`!
  -- Specifically, take `w` on `treePath r u` minimizing `(treePath hT w v).length` (or maximizing `(treePath hT r w).length` among common vertices of `treePath r u` and `treePath r v`)!
  let S := Finset.univ.filter fun w => onPath hT r u w ∧ onPath hT r v w
  have hrS : r ∈ S := by simp [S, onPath_left]
  obtain ⟨w, hwS, hmax⟩ := S.exists_max_image (fun x => (treePath hT r x).length) ⟨r, hrS⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hwS
  -- Claim `w` lies on `treePath u v`!
  have hw_uv : onPath hT u v w := by
    have hdisj : ∀ z, onPath hT u w z → onPath hT w v z → z = w := by
      intro z hzu hzv
      have hzru : onPath hT r u z := onPath_trans_right hT hwS.1 ((onPath_symm hT).mp hzu)
      have hzrv : onPath hT r v z := onPath_trans_right hT hwS.2 hzv
      have hzS : z ∈ S := by simp [S, hzru, hzrv]
      have hle := hmax z hzS
      have hlen := treePath_length_eq_add hT (onPath_trans hT hzrv (onPath_left hT r z))
      -- Actually `w` lies on `treePath r z`!
      have hwrz : onPath hT r z w := by
        -- `w` is on `r-v`, `z` is on `w-v`, so `treePath r v = (r-w) ++ (w-z) ++ (z-v)`, hence `r-z = (r-w) ++ (w-z)`!
        have h1 := treePath_eq_append hT hwS.2
        have h2 := treePath_eq_append hT hzv
        have h3 : ((treePath hT r w).append (treePath hT w z)).IsPath := by
          have hp := (treePath_isPath hT r v).support_nodup
          rw [h1, h2, Walk.support_append, Walk.support_append] at hp
          rw [Walk.isPath_def, Walk.support_append]
          -- `((r-w).support ++ (w-z).support.tail)` is a prefix of `((r-w).support ++ ((w-z).support ++ (z-v).support.tail).tail)`!
          have htail : ((treePath hT w z).support ++ (treePath hT z v).support.tail).tail =
              (treePath hT w z).support.tail ++ (treePath hT z v).support.tail := by
            rw [walk_support_eq_cons_tail (treePath hT w z)]; rfl
          rw [htail, ← List.append_assoc] at hp
          exact hp.of_append_left
        have heq := treePath_eq_of_isPath hT h3
        unfold onPath
        rw [← heq, Walk.mem_support_append_iff]
        exact Or.inl (Walk.end_mem_support _)
      have hl := treePath_length_eq_add hT hwrz
      have h0 : (treePath hT w z).length = 0 := by omega
      exact ((treePath_length_eq_zero_iff hT).mp h0).symm
    have hpath : ((treePath hT u w).append (treePath hT w v)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨(treePath_isPath hT u w).support_nodup,
        (treePath_isPath hT w v).support_nodup.tail, ?_⟩
      intro x hx1 y hy2 hxy
      subst hxy
      have hy_mem : x ∈ (treePath hT w v).support := List.mem_of_mem_tail hy2
      have hxw : x = w := hdisj x hx1 hy_mem
      subst hxw
      have hnd := (treePath_isPath hT x v).support_nodup
      rw [walk_support_eq_cons_tail] at hnd
      exact (List.nodup_cons.mp hnd).1 hy2
    have heq := treePath_eq_of_isPath hT hpath
    unfold onPath
    rw [← heq, Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)
  have hwU : w ∈ U := hconv u hu v hv w hw_uv
  have hle_min := hmin w hwU
  have hlen := treePath_length_eq_add hT hwS.1
  have hwu0 : (treePath hT w u).length = 0 := by omega
  have hwu : w = u := (treePath_length_eq_zero_iff hT).mp hwu0
  exact hnot (hwu ▸ hwS.2)

/-- Helly property: a nonempty finite family of pairwise-intersecting nonempty tree-convex subsets
of a finite tree has a common vertex. -/
lemma helly_treeConn {T : SimpleGraph ι} (hT : T.IsTree) [Nonempty ι]
    {α : Type*} (I : Finset α) (hI : I.Nonempty) (F : α → Finset ι)
    (hFne : ∀ a ∈ I, (F a).Nonempty)
    (hFconv : ∀ a ∈ I, TreeConn hT (F a))
    (hpair : ∀ a ∈ I, ∀ b ∈ I, (F a ∩ F b).Nonempty) :
    ∃ x : ι, ∀ a ∈ I, x ∈ F a := by
  obtain ⟨r⟩ := ‹Nonempty ι›
  have htop : ∀ a ∈ I, ∃ u ∈ F a, ∀ v ∈ F a, onPath hT r v u :=
    fun a ha => exists_closest_onPath hT r (hFne a ha) (hFconv a ha)
  choose top htop_mem htop_on using htop
  -- Pick `a₀ ∈ I` maximizing `(treePath hT r (top a₀)).length`
  let f : α → ℕ := fun a => if ha : a ∈ I then (treePath hT r (top a ha)).length else 0
  obtain ⟨a₀, ha₀, hmax⟩ := I.exists_max_image f hI
  refine ⟨top a₀ ha₀, fun b hb => ?_⟩
  obtain ⟨w, hw⟩ := hpair a₀ ha₀ b hb
  rw [Finset.mem_inter] at hw
  have h1 : onPath hT r w (top a₀ ha₀) := htop_on a₀ ha₀ w hw.1
  have h2 : onPath hT r w (top b hb) := htop_on b hb w hw.2
  have hle : (treePath hT r (top b hb)).length ≤ (treePath hT r (top a₀ ha₀)).length := by
    have := hmax b hb
    simpa [f, ha₀, hb] using this
  -- Both `top a₀` and `top b` lie on `treePath r w`, and `dist(r, top b) ≤ dist(r, top a₀)`.
  -- Hence `top a₀` lies on `treePath (top b) w`, so by `hFconv b`, `top a₀ ∈ F b`!
  have hon : onPath hT (top b hb) w (top a₀ ha₀) := by
    have hsplit := treePath_eq_append hT h2
    have hmem : top a₀ ha₀ ∈ ((treePath hT r (top b hb)).append (treePath hT (top b hb) w)).support := by
      rw [← hsplit]; exact h1
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with hleft | hright
    · have hl := treePath_length_eq_add hT hleft
      have h0 : (treePath hT (top a₀ ha₀) (top b hb)).length = 0 := by omega
      have heq := (treePath_length_eq_zero_iff hT).mp h0
      rw [heq]; exact onPath_left hT _ _
    · exact hright
  exact hFconv b hb (top b hb) (htop_mem b hb) w hw.2 (top a₀ ha₀) hon

end TreeAPI

/-! ### Part 3: Minimal separators in chordal graphs are cliques -/

section Chordal

variable {V : Type*} [Fintype V]

/-- A vertex `v` is simplicial in `G[X]` if its neighbors in `X` form a clique. -/
def IsSimplicialIn (G : SimpleGraph V) (X : Finset V) (v : V) : Prop :=
  G.IsClique ((X.filter (G.Adj v)) : Set V)

/-- Induced subgraph of `G` on `X : Finset V` is connected. -/
abbrev SetConnected (G : SimpleGraph V) (X : Finset V) : Prop :=
  (G.induce (X : Set V)).Connected

/-- Helper: `cycleGraph k` adjacency on `Fin k` for `k ≥ 4`. -/
lemma cycleGraph_adj_iff_nat {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔
      (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) ∨
      (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  have h1val : (1 : Fin (m + 2)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · have hv := congrArg Fin.val h
      simp only [Fin.val_sub, h1val] at hv
      by_cases hij : j.val ≤ i.val
      · have : (i.val - j.val) % (m + 2) = 1 := by
          have : (m + 2 - j.val + i.val) % (m + 2) = (i.val - j.val) % (m + 2) := by
            have : m + 2 - j.val + i.val = (m + 2) + (i.val - j.val) := by omega
            rw [this, Nat.add_mod_left]
          simpa [Nat.add_comm] using this.symm.trans hv
        rw [Nat.mod_eq_of_lt (by omega)] at this
        exact Or.inr (Or.inl (by omega))
      · have : m + 2 - j.val + i.val < m + 2 := by omega
        have h1 : m + 2 - j.val + i.val = 1 := by
          have hmod : (m + 2 - j.val + i.val) % (m + 2) = 1 := by simpa [Nat.add_comm] using hv
          rwa [Nat.mod_eq_of_lt this] at hmod
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · have hv := congrArg Fin.val h
      simp only [Fin.val_sub, h1val] at hv
      by_cases hij : i.val ≤ j.val
      · have : (j.val - i.val) % (m + 2) = 1 := by
          have : (m + 2 - i.val + j.val) % (m + 2) = (j.val - i.val) % (m + 2) := by
            have : m + 2 - i.val + j.val = (m + 2) + (j.val - i.val) := by omega
            rw [this, Nat.add_mod_left]
          simpa [Nat.add_comm] using this.symm.trans hv
        rw [Nat.mod_eq_of_lt (by omega)] at this
        exact Or.inl (by omega)
      · have : m + 2 - i.val + j.val < m + 2 := by omega
        have h1 : m + 2 - i.val + j.val = 1 := by
          have hmod : (m + 2 - i.val + j.val) % (m + 2) = 1 := by simpa [Nat.add_comm] using hv
          rwa [Nat.mod_eq_of_lt this] at hmod
        exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · rintro (h | h | ⟨hi, hj⟩ | ⟨hj, hi⟩)
    · right; apply Fin.ext
      simp only [Fin.val_sub, h1val]
      rw [show m + 2 - i.val + j.val = (m + 2) + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · left; apply Fin.ext
      simp only [Fin.val_sub, h1val]
      rw [show m + 2 - j.val + i.val = (m + 2) + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · left; apply Fin.ext
      simp only [Fin.val_sub, h1val]
      rw [show m + 2 - j.val + i.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · right; apply Fin.ext
      simp only [Fin.val_sub, h1val]
      rw [show m + 2 - i.val + j.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-- A list `l : List V` is a valid path in `G` from `x` to `y` with nonempty interior inside `C`. -/
def IsInteriorWalk (G : SimpleGraph V) (C : Finset V) (x y : V) (l : List V) : Prop :=
  3 ≤ l.length ∧
  l.head? = some x ∧
  l.getLast? = some y ∧
  (∀ i (hi : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'hi)) ∧
  (∀ i (hi : i < l.length), 0 < i → i + 1 < l.length → l[i]'hi ∈ C)

omit [Fintype V] in
/-- A minimum-length interior walk from `x` to `y` (with `x ≠ y`, `¬ G.Adj x y`, `x, y ∉ C`)
has `Nodup` and NO chords between vertices at index distance `≥ 2`! -/
lemma min_interiorWalk_chordless (G : SimpleGraph V) (C : Finset V) {x y : V}
    (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y) (_hxC : x ∉ C) (hyC : y ∉ C)
    {l : List V} (hl : IsInteriorWalk G C x y l)
    (hmin : ∀ l', IsInteriorWalk G C x y l' → l.length ≤ l'.length) :
    l.Nodup ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), i + 2 ≤ j → ¬ G.Adj (l[i]'hi) (l[j]'hj) := by
  have hl3 : 3 ≤ l.length := hl.1
  have hl0 : l[0]'(by omega) = x := by
    have := hl.2.1; cases l with | nil => simp at this | cons a t => simpa using this
  have hllast : l[l.length - 1]'(by omega) = y := by
    have := hl.2.2.1
    rw [List.getLast?_eq_getElem?] at this
    simpa [List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)] using this
  have hnochord : ∀ i j (hi : i < l.length) (hj : j < l.length), i + 2 ≤ j →
      ¬ G.Adj (l[i]'hi) (l[j]'hj) := by
    intro i j hi hj hij hadj
    by_cases h0n : i = 0 ∧ j = l.length - 1
    · rcases h0n with ⟨rfl, rfl⟩
      rw [hl0, hllast] at hadj
      exact hxy_nadj hadj
    · let l' := l.take (i + 1) ++ l.drop j
      have hlen' : l'.length = i + 1 + (l.length - j) := by
        simp [l', List.length_take, List.length_drop]; omega
      have hlt : l'.length < l.length := by omega
      have hge3 : 3 ≤ l'.length := by omega
      have hget : ∀ m (hm : m < l'.length),
          l'[m]'hm = if hmi : m < i + 1 then l[m]'(by omega) else l[j + (m - (i + 1))]'(by omega) := by
        intro m hm
        dsimp only [l']
        by_cases hmi : m < i + 1
        · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          simp [hmi]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
          simp only [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length), hmi,
            dite_false]
      have hvalid : IsInteriorWalk G C x y l' := by
        refine ⟨hge3, ?_, ?_, ?_, ?_⟩
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < l'.length),
            hget 0 (by omega)]
          simp [hl0]
        · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : l'.length - 1 < l'.length),
            hget (l'.length - 1) (by omega)]
          have hnot : ¬ (l'.length - 1 < i + 1) := by omega
          simp only [hnot, dite_false]
          have : j + (l'.length - 1 - (i + 1)) = l.length - 1 := by omega
          simp [this, hllast]
        · intro m hm
          rw [hget m (by omega), hget (m + 1) hm]
          by_cases hm1 : m + 1 < i + 1
          · have hm0 : m < i + 1 := by omega
            simp only [hm0, hm1, dite_true]
            exact hl.2.2.2.1 m (by omega)
          · by_cases hm0 : m < i + 1
            · simp only [hm0, hm1, dite_true, dite_false]
              have hm_eq : m = i := by omega
              simp [hm_eq, hadj]
            · simp only [hm0, hm1, dite_false]
              have hidx : j + (m + 1 - (i + 1)) = (j + (m - (i + 1))) + 1 := by omega
              simp only [hidx]
              exact hl.2.2.2.1 (j + (m - (i + 1))) (by omega)
        · intro m hm hm0 hm1
          rw [hget m hm]
          by_cases hmi : m < i + 1
          · simp only [hmi, dite_true]
            exact hl.2.2.2.2 m (by omega) hm0 (by omega)
          · simp only [hmi, dite_false]
            exact hl.2.2.2.2 (j + (m - (i + 1))) (by omega) (by omega) (by omega)
      have := hmin l' hvalid
      omega
  refine ⟨?_, hnochord⟩
  -- Prove `l.Nodup`: if `l[i] = l[j]` for `i < j`, then shortcutting (or `G.loopless`) gives contradiction!
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [Fin.mk.injEq] at heq ⊢
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
  by_cases h1 : i + 1 = j
  · subst h1
    have hadj := hl.2.2.2.1 i hj
    rw [heq] at hadj
    exact G.loopless.irrefl _ hadj
  · -- `i + 2 ≤ j` and `l[i] = l[j]`, so `l[i]` is adjacent to `l[j - 1]` (or `l[i + 1]` is adjacent to `l[j]`)
    by_cases h2 : i + 2 = j
    · -- `l[i] = l[i + 2]`, so `l.take (i + 1) ++ l.drop (j + 1)`? Wait: if `i = 0` and `j = l.length - 1`, `x = y`!
      by_cases h0n : i = 0 ∧ j = l.length - 1
      · rcases h0n with ⟨rfl, rfl⟩
        rw [hl0, hllast] at heq
        exact hxy_ne heq
      · -- Drop `[i+1, ..., j]` -> `l' = l.take (i + 1) ++ l.drop (j + 1)` has `l'[i] = l[i] = l[j] ~ l[j+1]`!
        -- Wait: if `j = l.length - 1`, then `i > 0`, so `l[i] ∈ C`, while `l[j] = y ∉ C`! Impossible!
        by_cases hjlast : j = l.length - 1
        · subst hjlast
          have hi0 : 0 < i := by omega
          have hiC := hl.2.2.2.2 i hi hi0 (by omega)
          rw [heq, hllast] at hiC
          exact hyC hiC
        · -- `j + 1 < l.length`, so `l[j]` is adjacent to `l[j + 1]`, hence `l[i]` is adjacent to `l[j + 1]` with `i + 2 ≤ j + 1`!
          have hadj := hl.2.2.2.1 j (by omega)
          rw [← heq] at hadj
          exact hnochord i (j + 1) hi (by omega) (by omega) hadj
    · -- `i + 3 ≤ j`: `l[i]` (= `l[j]`) is adjacent to `l[j - 1]`, and `i + 2 ≤ j - 1`!
      have hadj := (hl.2.2.2.1 (j - 1) (by omega)).symm
      have hidx : j - 1 + 1 = j := by omega
      simp only [hidx, ← heq] at hadj
      exact hnochord i (j - 1) hi (by omega) (by omega) hadj

omit [Fintype V] in
/-- Every inclusion-minimal `(a, b)`-separator `S` in a finite chordal graph `G[X]` is a clique. -/
lemma minimal_separator_isClique (G : SimpleGraph V) (hG : G.IsChordal)
    {X S : Finset V} {a b : V}
    (haX : a ∈ X) (hbX : b ∈ X) (hSX : S ⊆ X)
    (haS : a ∉ S) (hbS : b ∉ S)
    (hsep : ¬ (G.induce ((X \ S : Finset V) : Set V)).Reachable
      ⟨a, Finset.mem_sdiff.mpr ⟨haX, haS⟩⟩ ⟨b, Finset.mem_sdiff.mpr ⟨hbX, hbS⟩⟩)
    (hmin : ∀ s ∈ S, (G.induce ((X \ S.erase s : Finset V) : Set V)).Reachable
      ⟨a, Finset.mem_sdiff.mpr ⟨haX, fun h => haS (Finset.mem_of_mem_erase h)⟩⟩
      ⟨b, Finset.mem_sdiff.mpr ⟨hbX, fun h => hbS (Finset.mem_of_mem_erase h)⟩⟩) :
    G.IsClique (S : Set V) := by
  -- Define `Ca` and `Cb` = components of `a` and `b` in `G[X \ S]`
  let H := G.induce ((X \ S : Finset V) : Set V)
  let aH : ((X \ S : Finset V) : Set V) := ⟨a, Finset.mem_sdiff.mpr ⟨haX, haS⟩⟩
  let bH : ((X \ S : Finset V) : Set V) := ⟨b, Finset.mem_sdiff.mpr ⟨hbX, hbS⟩⟩
  let Ca : Finset V := (X \ S).filter fun v => ∃ hv : v ∈ X \ S, H.Reachable aH ⟨v, hv⟩
  let Cb : Finset V := (X \ S).filter fun v => ∃ hv : v ∈ X \ S, H.Reachable bH ⟨v, hv⟩
  have hCa_sub : Ca ⊆ X \ S := Finset.filter_subset _ _
  have hCb_sub : Cb ⊆ X \ S := Finset.filter_subset _ _
  have hno_ab : ∀ u ∈ Ca, ∀ v ∈ Cb, ¬ G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨huS, _, hru⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, _, hrv⟩ := Finset.mem_filter.mp hv
    exact hsep (hru.trans ((Adj.reachable (show H.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv)).trans hrv.symm))
  have hdisj_ab : Disjoint Ca Cb := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    obtain ⟨_, _, hru⟩ := Finset.mem_filter.mp hva
    obtain ⟨_, _, hrv⟩ := Finset.mem_filter.mp hvb
    exact hsep (hru.trans hrv.symm)
  -- Every `s ∈ S` has a neighbor in `Ca` and a neighbor in `Cb`
  have hnbr : ∀ s ∈ S, (∃ u ∈ Ca, G.Adj s u) ∧ (∃ v ∈ Cb, G.Adj s v) := by
    intro s hs
    obtain ⟨w⟩ := hmin s hs
    let p := w.bypass
    let sNode : ((X \ S.erase s : Finset V) : Set V) :=
      ⟨s, Finset.mem_sdiff.mpr ⟨hSX hs, Finset.notMem_erase s S⟩⟩
    have hs_mem : sNode ∈ p.support := by
      by_contra hns
      have hall : ∀ z ∈ (p.map (Embedding.induce _).toHom).support, z ∈ ((X \ S : Finset V) : Set V) := by
        intro z hz
        simp only [Walk.support_map, List.mem_map] at hz
        obtain ⟨⟨z', hz'⟩, hmem, rfl⟩ := hz
        have hz'' := Finset.mem_sdiff.mp hz'
        refine Finset.mem_sdiff.mpr ⟨hz''.1, fun hzS => ?_⟩
        by_cases hzs : z' = s
        · subst hzs; exact hns hmem
        · exact hz''.2 (Finset.mem_erase.mpr ⟨hzs, hzS⟩)
      exact hsep ⟨(p.map (Embedding.induce _).toHom).induce _ hall⟩
    have hp_path : p.IsPath := w.bypass_isPath
    constructor
    · let p1 := p.takeUntil sNode hs_mem
      have hp1_path : p1.IsPath := hp_path.takeUntil hs_mem
      have has : a ≠ s := fun h => haS (h ▸ hs)
      have hne_s : sNode ≠ ⟨a, Finset.mem_sdiff.mpr ⟨haX, fun h => haS (Finset.mem_of_mem_erase h)⟩⟩ :=
        fun h => has (congrArg Subtype.val h).symm
      obtain ⟨u, hsu, rest, hr⟩ := walk_cases_ne p1.reverse hne_s
      have hrest_no_s : sNode ∉ rest.support := by
        have hnd := (hp1_path.reverse).support_nodup
        rw [hr, Walk.support_cons] at hnd
        exact (List.nodup_cons.mp hnd).1
      have huS : u.1 ∈ X \ S := by
        have hu' := Finset.mem_sdiff.mp u.2
        refine Finset.mem_sdiff.mpr ⟨hu'.1, fun huinS => ?_⟩
        have hus : u.1 ≠ s := fun h => hrest_no_s (by
          have : u = sNode := Subtype.ext h
          rw [← this]; exact Walk.start_mem_support rest)
        exact hu'.2 (Finset.mem_erase.mpr ⟨hus, huinS⟩)
      have hall : ∀ z ∈ (rest.map (Embedding.induce _).toHom).support,
          z ∈ ((X \ S : Finset V) : Set V) := by
        intro z hz
        simp only [Walk.support_map, List.mem_map] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        have hz1 := Finset.mem_sdiff.mp z'.2
        refine Finset.mem_sdiff.mpr ⟨hz1.1, fun hzS => ?_⟩
        have hzs : z'.1 ≠ s := fun h => hrest_no_s (by
          have : z' = sNode := Subtype.ext h; exact this ▸ hz')
        exact hz1.2 (Finset.mem_erase.mpr ⟨hzs, hzS⟩)
      have hreach : H.Reachable aH ⟨u.1, huS⟩ :=
        ⟨((rest.map (Embedding.induce _).toHom).induce _ hall).reverse⟩
      exact ⟨u.1, Finset.mem_filter.mpr ⟨huS, ⟨huS, hreach⟩⟩, hsu⟩
    · let p2 := p.dropUntil sNode hs_mem
      have hp2_path : p2.IsPath := hp_path.dropUntil hs_mem
      have hbs : b ≠ s := fun h => hbS (h ▸ hs)
      have hne_s : sNode ≠ ⟨b, Finset.mem_sdiff.mpr ⟨hbX, fun h => hbS (Finset.mem_of_mem_erase h)⟩⟩ :=
        fun h => hbs (congrArg Subtype.val h).symm
      obtain ⟨v, hsv, rest, hr⟩ := walk_cases_ne p2 hne_s
      have hrest_no_s : sNode ∉ rest.support := by
        have hnd := hp2_path.support_nodup
        rw [hr, Walk.support_cons] at hnd
        exact (List.nodup_cons.mp hnd).1
      have hvS : v.1 ∈ X \ S := by
        have hv' := Finset.mem_sdiff.mp v.2
        refine Finset.mem_sdiff.mpr ⟨hv'.1, fun hvinS => ?_⟩
        have hvs : v.1 ≠ s := fun h => hrest_no_s (by
          have : v = sNode := Subtype.ext h
          rw [← this]; exact Walk.start_mem_support rest)
        exact hv'.2 (Finset.mem_erase.mpr ⟨hvs, hvinS⟩)
      have hall : ∀ z ∈ (rest.map (Embedding.induce _).toHom).support,
          z ∈ ((X \ S : Finset V) : Set V) := by
        intro z hz
        simp only [Walk.support_map, List.mem_map] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        have hz1 := Finset.mem_sdiff.mp z'.2
        refine Finset.mem_sdiff.mpr ⟨hz1.1, fun hzS => ?_⟩
        have hzs : z'.1 ≠ s := fun h => hrest_no_s (by
          have : z' = sNode := Subtype.ext h; exact this ▸ hz')
        exact hz1.2 (Finset.mem_erase.mpr ⟨hzs, hzS⟩)
      have hreach : H.Reachable bH ⟨v.1, hvS⟩ :=
        ⟨((rest.map (Embedding.induce _).toHom).induce _ hall).reverse⟩
      exact ⟨v.1, Finset.mem_filter.mpr ⟨hvS, ⟨hvS, hreach⟩⟩, hsv⟩
  have hex_walk : ∀ (C : Finset V), (C ⊆ X \ S) →
      (∀ u ∈ C, ∀ v ∈ C, ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ C) →
      ∀ x y, (∃ u ∈ C, G.Adj x u) → (∃ v ∈ C, G.Adj y v) →
      ∃ l, IsInteriorWalk G C x y l := by
    intro C _ hCconn x y ⟨u, huC, hxu⟩ ⟨v, hvC, hyv⟩
    obtain ⟨p, hpC⟩ := hCconn u huC v hvC
    let l := x :: (p.support ++ [y])
    refine ⟨l, ?_, by simp [l], ?_, ?_, ?_⟩
    · have : 1 ≤ p.support.length := by simp [Walk.length_support]
      simp only [l, List.length_cons, List.length_append]; omega
    · simp only [l]
      rw [List.getLast?_cons]
      simp
    · intro i hi
      have hps : p.support.length = p.length + 1 := Walk.length_support p
      have hl_len : l.length = p.support.length + 2 := by
        simp [l, List.length_cons, List.length_append]
      by_cases hi0 : i = 0
      · subst hi0
        have hhead : p.support[0]'(by omega) = u := walk_support_getElem_zero p (by omega)
        simpa [l, List.getElem_append_left (by omega : 0 < p.support.length), hhead] using hxu
      · by_cases hil : i + 1 = l.length - 1
        · have hidx : i - 1 = p.support.length - 1 := by omega
          have hlast : p.support[p.support.length - 1]'(by omega) = v := by
            have := Walk.getLast_support p
            rwa [List.getLast_eq_getElem] at this
          have h1 : l[i]'(by omega) = v := by
            cases i with
            | zero => omega
            | succ k =>
              dsimp only [l]
              rw [List.getElem_cons_succ, List.getElem_append_left (by omega : k < p.support.length)]
              simp [show k = p.support.length - 1 by omega]
          have h2 : l[i + 1]'hi = y := by
            dsimp only [l]
            rw [List.getElem_cons_succ, List.getElem_append_right (by omega : p.support.length ≤ i)]
            simp
          rw [h1, h2]
          exact hyv.symm
        · have h1 : l[i]'(by omega) = p.support[i - 1]'(by omega) := by
            dsimp only [l]
            cases i with
            | zero => omega
            | succ k =>
              simp [List.getElem_append_left (by omega : k < p.support.length)]
          have h2 : l[i + 1]'hi = p.support[i]'(by omega) := by
            dsimp only [l]
            simp [List.getElem_append_left (by omega : i < p.support.length)]
          rw [h1, h2]
          have hrel := p.isChain_adj_support
          rw [List.isChain_iff_getElem] at hrel
          have := hrel (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
    · intro i hi hi0 hi1
      have hl_len : l.length = p.support.length + 2 := by
        simp [l, List.length_cons, List.length_append]
      cases i with
      | zero => omega
      | succ k =>
        dsimp only [l]
        simp only [List.getElem_cons_succ,
          List.getElem_append_left (by omega : k < p.support.length)]
        exact hpC _ (List.getElem_mem _)
  have hCa_conn : ∀ u ∈ Ca, ∀ v ∈ Ca, ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ Ca := by
    intro u hu v hv
    obtain ⟨huS, _, hru⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, _, hrv⟩ := Finset.mem_filter.mp hv
    obtain ⟨p⟩ := hru.symm.trans hrv
    refine ⟨p.map (Embedding.induce ((X \ S : Finset V) : Set V)).toHom, fun z hz => ?_⟩
    have hz' : z ∈ (Walk.map (Embedding.induce ((X \ S : Finset V) : Set V)).toHom p).support := hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨z', hz', rfl⟩ := hz'
    refine Finset.mem_filter.mpr ⟨z'.2, z'.2, ?_⟩
    exact hru.trans ⟨p.takeUntil z' hz'⟩
  have hCb_conn : ∀ u ∈ Cb, ∀ v ∈ Cb, ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ Cb := by
    intro u hu v hv
    obtain ⟨huS, _, hru⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, _, hrv⟩ := Finset.mem_filter.mp hv
    obtain ⟨p⟩ := hru.symm.trans hrv
    refine ⟨p.map (Embedding.induce ((X \ S : Finset V) : Set V)).toHom, fun z hz => ?_⟩
    have hz' : z ∈ (Walk.map (Embedding.induce ((X \ S : Finset V) : Set V)).toHom p).support := hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨z', hz', rfl⟩ := hz'
    refine Finset.mem_filter.mpr ⟨z'.2, z'.2, ?_⟩
    exact hru.trans ⟨p.takeUntil z' hz'⟩
  -- Now prove `G.IsClique (S : Set V)` by contradiction!
  intro x hx y hy hxy_ne
  by_contra hxy_nadj
  have hxCa : x ∉ Ca := fun h => (Finset.mem_sdiff.mp (hCa_sub h)).2 hx
  have hyCa : y ∉ Ca := fun h => (Finset.mem_sdiff.mp (hCa_sub h)).2 hy
  have hxCb : x ∉ Cb := fun h => (Finset.mem_sdiff.mp (hCb_sub h)).2 hx
  have hyCb : y ∉ Cb := fun h => (Finset.mem_sdiff.mp (hCb_sub h)).2 hy
  have hexA : ∃ n, ∃ l, IsInteriorWalk G Ca x y l ∧ l.length = n := by
    obtain ⟨l, hl⟩ := hex_walk Ca hCa_sub hCa_conn x y (hnbr x hx).1 (hnbr y hy).1
    exact ⟨l.length, l, hl, rfl⟩
  have hexB : ∃ n, ∃ l, IsInteriorWalk G Cb y x l ∧ l.length = n := by
    obtain ⟨l, hl⟩ := hex_walk Cb hCb_sub hCb_conn y x (hnbr y hy).2 (hnbr x hx).2
    exact ⟨l.length, l, hl, rfl⟩
  obtain ⟨lA, hlA, hlenA⟩ := Nat.find_spec hexA
  obtain ⟨lB, hlB, hlenB⟩ := Nat.find_spec hexB
  have hminA : ∀ l', IsInteriorWalk G Ca x y l' → lA.length ≤ l'.length := by
    intro l' hl'; rw [hlenA]; exact Nat.find_min' hexA ⟨l', hl', rfl⟩
  have hminB : ∀ l', IsInteriorWalk G Cb y x l' → lB.length ≤ l'.length := by
    intro l' hl'; rw [hlenB]; exact Nat.find_min' hexB ⟨l', hl', rfl⟩
  obtain ⟨hndA, hncA⟩ := min_interiorWalk_chordless G Ca hxy_ne hxy_nadj hxCa hyCa hlA hminA
  obtain ⟨hndB, hncB⟩ := min_interiorWalk_chordless G Cb hxy_ne.symm (fun h => hxy_nadj h.symm)
    hyCb hxCb hlB hminB
  -- Concatenate `lA.dropLast ++ lB.dropLast` to form an induced cycle of length `k ≥ 4`!
  let aLen := lA.length - 1
  let bLen := lB.length - 1
  let k := aLen + bLen
  have ha2 : 2 ≤ aLen := by have := hlA.1; omega
  have hb2 : 2 ≤ bLen := by have := hlB.1; omega
  have hk4 : 4 ≤ k := by omega
  have hlA0 : lA[0]'(by omega) = x := by
    have := hlA.2.1; cases lA with | nil => simp at this | cons h t => simpa using this
  have hlAlast : lA[aLen]'(by omega) = y := by
    have := hlA.2.2.1; rw [List.getLast?_eq_getElem?] at this
    simpa [aLen, List.getElem?_eq_getElem (by omega : lA.length - 1 < lA.length)] using this
  have hlB0 : lB[0]'(by omega) = y := by
    have := hlB.2.1; cases lB with | nil => simp at this | cons h t => simpa using this
  have hlBlast : lB[bLen]'(by omega) = x := by
    have := hlB.2.2.1; rw [List.getLast?_eq_getElem?] at this
    simpa [bLen, List.getElem?_eq_getElem (by omega : lB.length - 1 < lB.length)] using this
  let f : Fin k → V := fun i =>
    if hi : i.val < aLen then lA[i.val]'(by omega) else lB[i.val - aLen]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_cases hi : i.val < aLen <;> by_cases hj : j.val < aLen
    · simp only [f, hi, hj, dite_true] at hij
      have h := List.nodup_iff_injective_getElem.mp hndA (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
      exact Fin.mk.inj h
    · exfalso
      simp only [f, hi, hj, dite_true, dite_false] at hij
      by_cases hi0 : i.val = 0
      · have h1 : lA[i.val]'(by omega) = x := by simp [hi0, hlA0]
        by_cases hja : j.val = aLen
        · have h2 : lB[j.val - aLen]'(by omega) = y := by simp [hja, hlB0]
          exact hxy_ne (h1.symm.trans (hij.trans h2))
        · have hjC := hlB.2.2.2.2 (j.val - aLen) (by omega) (by omega) (by omega)
          exact hxCb ((h1.symm.trans hij) ▸ hjC)
      · have hiC := hlA.2.2.2.2 i.val (by omega) (by omega) (by omega)
        by_cases hja : j.val = aLen
        · have h2 : lB[j.val - aLen]'(by omega) = y := by simp [hja, hlB0]
          exact hyCa ((hij.trans h2) ▸ hiC)
        · have hjC := hlB.2.2.2.2 (j.val - aLen) (by omega) (by omega) (by omega)
          exact Finset.disjoint_left.mp hdisj_ab hiC (hij ▸ hjC)
    · exfalso
      simp only [f, hi, hj, dite_true, dite_false] at hij
      by_cases hj0 : j.val = 0
      · have h2 : lA[j.val]'(by omega) = x := by simp [hj0, hlA0]
        by_cases hia : i.val = aLen
        · have h1 : lB[i.val - aLen]'(by omega) = y := by simp [hia, hlB0]
          exact hxy_ne (h2.symm.trans (hij.symm.trans h1))
        · have hiC := hlB.2.2.2.2 (i.val - aLen) (by omega) (by omega) (by omega)
          exact hxCb ((h2.symm.trans hij.symm) ▸ hiC)
      · have hjC := hlA.2.2.2.2 j.val (by omega) (by omega) (by omega)
        by_cases hia : i.val = aLen
        · have h1 : lB[i.val - aLen]'(by omega) = y := by simp [hia, hlB0]
          exact hyCa ((hij.symm.trans h1) ▸ hjC)
        · have hiC := hlB.2.2.2.2 (i.val - aLen) (by omega) (by omega) (by omega)
          exact Finset.disjoint_left.mp hdisj_ab hjC (hij.symm ▸ hiC)
    · simp only [f, hi, hj, dite_false] at hij
      have h := List.nodup_iff_injective_getElem.mp hndB
        (a₁ := ⟨i.val - aLen, by omega⟩) (a₂ := ⟨j.val - aLen, by omega⟩) hij
      have hval : i.val - aLen = j.val - aLen := Fin.mk.inj h
      omega
  have hf_adj : ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (cycleGraph k).Adj i j := by
    intro i j
    rw [cycleGraph_adj_iff_nat hk4]
    constructor
    · intro hadj
      wlog hle : i.val ≤ j.val generalizing i j
      · rcases this j i hadj.symm (by omega) with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      have hlt : i.val < j.val := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact absurd (Fin.ext heq ▸ hadj) (G.loopless.irrefl _)
        · exact hlt
      by_cases hi : i.val < aLen <;> by_cases hj : j.val < aLen
      · simp only [f, hi, hj, dite_true] at hadj
        by_cases h1 : i.val + 1 = j.val
        · exact Or.inl h1
        · exact absurd hadj (hncA i.val j.val (by omega) (by omega) (by omega))
      · simp only [f, hi, hj, dite_true, dite_false] at hadj
        by_cases hi0 : i.val = 0
        · by_cases hjb : j.val + 1 = k
          · exact Or.inr (Or.inr (Or.inl ⟨hi0, hjb⟩))
          · have h1 : lA[i.val]'(by omega) = lB[bLen]'(by omega) := by simp [hi0, hlA0, hlBlast]
            rw [h1] at hadj
            exact absurd hadj.symm (hncB (j.val - aLen) bLen (by omega) (by omega) (by omega))
        · by_cases hja : j.val = aLen
          · by_cases h1 : i.val + 1 = j.val
            · exact Or.inl h1
            · have h2 : lB[j.val - aLen]'(by omega) = lA[aLen]'(by omega) := by simp [hja, hlB0, hlAlast]
              rw [h2] at hadj
              exact absurd hadj (hncA i.val aLen (by omega) (by omega) (by omega))
          · have hiC := hlA.2.2.2.2 i.val (by omega) (by omega) (by omega)
            have hjC := hlB.2.2.2.2 (j.val - aLen) (by omega) (by omega) (by omega)
            exact absurd hadj (hno_ab _ hiC _ hjC)
      · omega
      · simp only [f, hi, hj, dite_false] at hadj
        by_cases h1 : i.val + 1 = j.val
        · exact Or.inl h1
        · exact absurd hadj (hncB (i.val - aLen) (j.val - aLen) (by omega) (by omega) (by omega))
    · have hstep : ∀ (a b : Fin k), (a.val + 1 = b.val ∨ (b.val = 0 ∧ a.val + 1 = k)) →
          G.Adj (f a) (f b) := by
        intro a b hab
        rcases hab with h | ⟨hb0, hak⟩
        · by_cases ha : a.val < aLen
          · by_cases hb : b.val < aLen
            · simp only [f, ha, hb, dite_true]
              simpa [h] using hlA.2.2.2.1 a.val (by omega)
            · have hb_eq : b.val = aLen := by omega
              have h2 : f b = lA[a.val + 1]'(by omega) := by
                have : a.val + 1 = aLen := by omega
                simp [f, hb_eq, hlB0, this, hlAlast]
              simp only [f, ha, dite_true, h2]
              exact hlA.2.2.2.1 a.val (by omega)
          · have hb : ¬ (b.val < aLen) := by omega
            simp only [f, ha, hb, dite_false]
            have hidx : b.val - aLen = (a.val - aLen) + 1 := by omega
            simpa [hidx] using hlB.2.2.2.1 (a.val - aLen) (by omega)
        · have ha : ¬ (a.val < aLen) := by omega
          have hb : b.val < aLen := by omega
          have h2 : f b = lB[(a.val - aLen) + 1]'(by omega) := by
            simp only [f, hb, dite_true]
            have hidx : (a.val - aLen) + 1 = bLen := by omega
            simp [hb0, hlA0, hidx, hlBlast]
          simp only [f, ha, dite_false, h2]
          exact hlB.2.2.2.1 (a.val - aLen) (by omega)
      rintro (h | h | ⟨hi0, hjk⟩ | ⟨hj0, hik⟩)
      · exact hstep i j (Or.inl h)
      · exact (hstep j i (Or.inl h)).symm
      · exact (hstep j i (Or.inr ⟨hi0, hjk⟩)).symm
      · exact hstep i j (Or.inr ⟨hj0, hik⟩)
  exact hG k hk4 ⟨⟨⟨f, hf_inj⟩, fun {i j} => hf_adj i j⟩⟩

/-! ### Part 4: Two non-adjacent simplicial vertices & Clique-Tree Existence -/

omit [Fintype V] in
/-- Every finite connected non-complete induced subgraph `G[X]` of a chordal graph `G` has two
non-adjacent simplicial vertices. -/
lemma exists_two_nonadj_simplicial (G : SimpleGraph V) (hG : G.IsChordal) :
    ∀ n : ℕ, ∀ X : Finset V, X.card ≤ n →
      SetConnected G X →
      (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ G.Adj a b) →
      ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicialIn G X u ∧ IsSimplicialIn G X v := by
  intro n
  induction n with
  | zero =>
    intro X hcard _ ⟨a, ha, _⟩
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  | succ n ih =>
    intro X hcard hconn ⟨a, haX, b, hbX, hab_ne, hab_nadj⟩
    let Seps : Finset (Finset V) := X.powerset.filter fun S =>
      a ∉ S ∧ b ∉ S ∧
      ∃ (ha : a ∈ X \ S) (hb : b ∈ X \ S),
        ¬ (G.induce ((X \ S : Finset V) : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩
    have hSeps_ne : Seps.Nonempty := by
      -- `S = (X.erase a).erase b` separates `a` and `b` since `¬ G.Adj a b`!
      let S0 := (X.erase a).erase b
      refine ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩⟩
      · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      · simp [S0, hab_ne]
      · simp [S0]
      · have ha0 : a ∈ X \ S0 := Finset.mem_sdiff.mpr ⟨haX, by simp [S0, hab_ne]⟩
        have hb0 : b ∈ X \ S0 := Finset.mem_sdiff.mpr ⟨hbX, by simp [S0]⟩
        refine ⟨ha0, hb0, fun ⟨w⟩ => ?_⟩
        obtain ⟨v, hav, _, _⟩ := walk_cases_ne w (fun h => hab_ne (congrArg Subtype.val h))
        have hv := Finset.mem_sdiff.mp v.2
        have hvab : v.1 = a ∨ v.1 = b := by
          by_contra h
          push Not at h
          exact hv.2 (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hv.1⟩⟩)
        have hav' : G.Adj a v.1 := hav
        rcases hvab with hva | hvb
        · rw [hva] at hav'; exact G.loopless.irrefl a hav'
        · rw [hvb] at hav'; exact hab_nadj hav'
    obtain ⟨S, hS_mem, hS_min⟩ := Seps.exists_min_image Finset.card hSeps_ne
    obtain ⟨hSX_p, haS, hbS, ha_sd, hb_sd, hsep⟩ := Finset.mem_filter.mp hS_mem
    have hSX : S ⊆ X := Finset.mem_powerset.mp hSX_p
    have hS_er_min : ∀ s ∈ S, (G.induce ((X \ S.erase s : Finset V) : Set V)).Reachable
        ⟨a, Finset.mem_sdiff.mpr ⟨haX, fun h => haS (Finset.mem_of_mem_erase h)⟩⟩
        ⟨b, Finset.mem_sdiff.mpr ⟨hbX, fun h => hbS (Finset.mem_of_mem_erase h)⟩⟩ := by
      intro s hs
      by_contra hnr
      have hmem : S.erase s ∈ Seps := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hSX),
          fun h => haS (Finset.mem_of_mem_erase h), fun h => hbS (Finset.mem_of_mem_erase h),
          _, _, hnr⟩
      have hle := hS_min (S.erase s) hmem
      have hlt := Finset.card_erase_lt_of_mem hs
      omega
    have hS_clique : G.IsClique (S : Set V) :=
      minimal_separator_isClique G hG haX hbX hSX haS hbS hsep hS_er_min
    -- Components `Ca`, `Cb` of `a` and `b` in `G[X \ S]`
    let H := G.induce ((X \ S : Finset V) : Set V)
    let Ca : Finset V := (X \ S).filter fun v => ∃ hv : v ∈ X \ S, H.Reachable ⟨a, ha_sd⟩ ⟨v, hv⟩
    let Cb : Finset V := (X \ S).filter fun v => ∃ hv : v ∈ X \ S, H.Reachable ⟨b, hb_sd⟩ ⟨v, hv⟩
    have haCa : a ∈ Ca := Finset.mem_filter.mpr ⟨ha_sd, ha_sd, Reachable.refl _⟩
    have hbCb : b ∈ Cb := Finset.mem_filter.mpr ⟨hb_sd, hb_sd, Reachable.refl _⟩
    have hCa_sub : Ca ⊆ X \ S := Finset.filter_subset _ _
    have hCb_sub : Cb ⊆ X \ S := Finset.filter_subset _ _
    have hno_ab : ∀ u ∈ Ca, ∀ v ∈ Cb, ¬ G.Adj u v := by
      intro u hu v hv huv
      obtain ⟨huS, _, hru⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, _, hrv⟩ := Finset.mem_filter.mp hv
      exact hsep (hru.trans ((Adj.reachable (show H.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv)).trans hrv.symm))
    have hdisj_ab : Disjoint Ca Cb := by
      rw [Finset.disjoint_left]
      intro v hva hvb
      obtain ⟨_, _, hru⟩ := Finset.mem_filter.mp hva
      obtain ⟨_, _, hrv⟩ := Finset.mem_filter.mp hvb
      exact hsep (hru.trans hrv.symm)
    -- Helper: given component `C` (`Ca` or `Cb`) and its vertex `c0` (`a` or `b`) and excluded `d0` (`b` or `a`),
    -- extract a simplicial vertex `u ∈ C` of `G[X]`!
    have hextract : ∀ (C : Finset V) (c0 d0 : V) (hc0 : c0 ∈ C) (hd0X : d0 ∈ X) (hd0S : d0 ∉ S)
        (hd0C : d0 ∉ C)
        (hC_sub : C ⊆ X \ S)
        (hC_closed : ∀ u ∈ C, ∀ w ∈ X \ S, G.Adj u w → w ∈ C)
        (hC_conn : SetConnected G C)
        (hS_adj_C : ∀ s ∈ S, ∃ w ∈ C, G.Adj s w),
        ∃ u ∈ C, IsSimplicialIn G X u := by
      intro C c0 d0 hc0 hd0X hd0S hd0C hC_sub hC_closed hC_conn hS_adj_C
      let Y := C ∪ S
      have hYX : Y ⊆ X := Finset.union_subset (hC_sub.trans Finset.sdiff_subset) hSX
      have hd0Y : d0 ∉ Y := by
        simp only [Y, Finset.mem_union, not_or]; exact ⟨hd0C, hd0S⟩
      have hY_card : Y.card ≤ n := by
        have hlt : Y.card < X.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hYX, fun heq => hd0Y (heq ▸ hd0X)⟩)
        omega
      have hY_conn : SetConnected G Y := by
        have : Nonempty (Y : Set V) := ⟨⟨c0, Finset.mem_union_left _ hc0⟩⟩
        refine ⟨fun u v => ?_⟩
        -- Every vertex of `Y` reaches `c0` inside `G[Y]`
        have hreach_c0 : ∀ z : (Y : Set V), (G.induce (Y : Set V)).Reachable z
            ⟨c0, Finset.mem_union_left _ hc0⟩ := by
          intro ⟨z, hz⟩
          rcases Finset.mem_union.mp hz with hzC | hzS
          · obtain ⟨p⟩ := hC_conn ⟨z, hzC⟩ ⟨c0, hc0⟩
            have hall : ∀ x ∈ (p.map (Embedding.induce _).toHom).support, x ∈ (Y : Set V) := by
              intro x hx; simp only [Walk.support_map, List.mem_map] at hx
              obtain ⟨x', _, rfl⟩ := hx; exact Finset.mem_union_left _ x'.2
            exact ⟨(p.map (Embedding.induce _).toHom).induce _ hall⟩
          · obtain ⟨w, hwC, hzw⟩ := hS_adj_C z hzS
            obtain ⟨p⟩ := hC_conn ⟨w, hwC⟩ ⟨c0, hc0⟩
            have hall : ∀ x ∈ (p.map (Embedding.induce _).toHom).support, x ∈ (Y : Set V) := by
              intro x hx; simp only [Walk.support_map, List.mem_map] at hx
              obtain ⟨x', _, rfl⟩ := hx; exact Finset.mem_union_left _ x'.2
            exact (Adj.reachable (show (G.induce (Y : Set V)).Adj ⟨z, hz⟩
              ⟨w, Finset.mem_union_left _ hwC⟩ from hzw)).trans
              ⟨(p.map (Embedding.induce _).toHom).induce _ hall⟩
        exact (hreach_c0 u).trans (hreach_c0 v).symm
      -- Any `u ∈ C` that is simplicial in `Y` is simplicial in `X` (all its `X`-neighbors lie in `Y`!)
      have hlift : ∀ u ∈ C, IsSimplicialIn G Y u → IsSimplicialIn G X u := by
        intro u huC hsim w1 hw1 w2 hw2 hne
        simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
        have hw1Y : w1 ∈ Y := by
          by_cases h1 : w1 ∈ S
          · exact Finset.mem_union_right _ h1
          · exact Finset.mem_union_left _ (hC_closed u huC w1 (Finset.mem_sdiff.mpr ⟨hw1.1, h1⟩) hw1.2)
        have hw2Y : w2 ∈ Y := by
          by_cases h2 : w2 ∈ S
          · exact Finset.mem_union_right _ h2
          · exact Finset.mem_union_left _ (hC_closed u huC w2 (Finset.mem_sdiff.mpr ⟨hw2.1, h2⟩) hw2.2)
        exact hsim (Finset.mem_filter.mpr ⟨hw1Y, hw1.2⟩) (Finset.mem_filter.mpr ⟨hw2Y, hw2.2⟩) hne
      by_cases hcomp : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ ¬ G.Adj x y
      · obtain ⟨u1, hu1, u2, hu2, hne, hnadj, hsim1, hsim2⟩ := ih Y hY_card hY_conn hcomp
        by_cases h1 : u1 ∈ C
        · exact ⟨u1, h1, hlift u1 h1 hsim1⟩
        · have hu1S : u1 ∈ S := (Finset.mem_union.mp hu1).resolve_left h1
          have h2 : u2 ∈ C := by
            by_contra h2C
            have hu2S : u2 ∈ S := (Finset.mem_union.mp hu2).resolve_left h2C
            exact hnadj (hS_clique hu1S hu2S hne)
          exact ⟨u2, h2, hlift u2 h2 hsim2⟩
      · push Not at hcomp
        refine ⟨c0, hc0, hlift c0 hc0 ?_⟩
        intro w1 hw1 w2 hw2 hne
        simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
        exact hcomp w1 hw1.1 w2 hw2.1 hne
    have hS_nbr : ∀ s ∈ S, (∃ u ∈ Ca, G.Adj s u) ∧ (∃ v ∈ Cb, G.Adj s v) := by
      intro s hs
      obtain ⟨w⟩ := hS_er_min s hs
      let p := w.bypass
      have hp_path : p.IsPath := w.bypass_isPath
      let sNode : ((X \ S.erase s : Finset V) : Set V) :=
        ⟨s, Finset.mem_sdiff.mpr ⟨hSX hs, Finset.notMem_erase s S⟩⟩
      have hs_mem : sNode ∈ p.support := by
        by_contra hns
        have hall : ∀ z ∈ (p.map (Embedding.induce _).toHom).support,
            z ∈ ((X \ S : Finset V) : Set V) := by
          intro z hz; simp only [Walk.support_map, List.mem_map] at hz
          obtain ⟨z', hmem, rfl⟩ := hz
          have hz' := Finset.mem_sdiff.mp z'.2
          refine Finset.mem_sdiff.mpr ⟨hz'.1, fun hzS => ?_⟩
          have hzs : z'.1 ≠ s := fun h => hns (by have : z' = sNode := Subtype.ext h; exact this ▸ hmem)
          exact hz'.2 (Finset.mem_erase.mpr ⟨hzs, hzS⟩)
        exact hsep ⟨(p.map (Embedding.induce _).toHom).induce _ hall⟩
      constructor
      · obtain ⟨u, hsu, rest, hr⟩ := walk_cases_ne (p.takeUntil sNode hs_mem).reverse
          (fun h => haS ((show s = a from congrArg Subtype.val h) ▸ hs))
        have hns : sNode ∉ rest.support := by
          have hnd := ((hp_path.takeUntil hs_mem).reverse).support_nodup
          rw [hr, Walk.support_cons] at hnd; exact (List.nodup_cons.mp hnd).1
        have huS : u.1 ∈ X \ S := by
          have hu' := Finset.mem_sdiff.mp u.2
          refine Finset.mem_sdiff.mpr ⟨hu'.1, fun h => hu'.2 (Finset.mem_erase.mpr
            ⟨fun heq => hns (by have : u = sNode := Subtype.ext heq; exact this ▸ Walk.start_mem_support _), h⟩)⟩
        have hall : ∀ z ∈ (rest.map (Embedding.induce _).toHom).support,
            z ∈ ((X \ S : Finset V) : Set V) := by
          intro z hz; simp only [Walk.support_map, List.mem_map] at hz
          obtain ⟨z', hmem, rfl⟩ := hz
          have hz' := Finset.mem_sdiff.mp z'.2
          refine Finset.mem_sdiff.mpr ⟨hz'.1, fun h => hz'.2 (Finset.mem_erase.mpr
            ⟨fun heq => hns (by have : z' = sNode := Subtype.ext heq; exact this ▸ hmem), h⟩)⟩
        exact ⟨u.1, Finset.mem_filter.mpr ⟨huS, huS,
          ⟨((rest.map (Embedding.induce _).toHom).induce _ hall).reverse⟩⟩, hsu⟩
      · obtain ⟨v, hsv, rest, hr⟩ := walk_cases_ne (p.dropUntil sNode hs_mem)
          (fun h => hbS ((show s = b from congrArg Subtype.val h) ▸ hs))
        have hns : sNode ∉ rest.support := by
          have hnd := (hp_path.dropUntil hs_mem).support_nodup
          rw [hr, Walk.support_cons] at hnd; exact (List.nodup_cons.mp hnd).1
        have hvS : v.1 ∈ X \ S := by
          have hv' := Finset.mem_sdiff.mp v.2
          refine Finset.mem_sdiff.mpr ⟨hv'.1, fun h => hv'.2 (Finset.mem_erase.mpr
            ⟨fun heq => hns (by have : v = sNode := Subtype.ext heq; exact this ▸ Walk.start_mem_support _), h⟩)⟩
        have hall : ∀ z ∈ (rest.map (Embedding.induce _).toHom).support,
            z ∈ ((X \ S : Finset V) : Set V) := by
          intro z hz; simp only [Walk.support_map, List.mem_map] at hz
          obtain ⟨z', hmem, rfl⟩ := hz
          have hz' := Finset.mem_sdiff.mp z'.2
          refine Finset.mem_sdiff.mpr ⟨hz'.1, fun h => hz'.2 (Finset.mem_erase.mpr
            ⟨fun heq => hns (by have : z' = sNode := Subtype.ext heq; exact this ▸ hmem), h⟩)⟩
        exact ⟨v.1, Finset.mem_filter.mpr ⟨hvS, hvS,
          ⟨((rest.map (Embedding.induce _).toHom).induce _ hall).reverse⟩⟩, hsv⟩
    have hCa_conn : SetConnected G Ca := by
      have : Nonempty (Ca : Set V) := ⟨⟨a, haCa⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨_, _, hru⟩ := Finset.mem_filter.mp u.2
      obtain ⟨_, _, hrv⟩ := Finset.mem_filter.mp v.2
      obtain ⟨p⟩ := hru.symm.trans hrv
      have hall : ∀ z ∈ (p.map (Embedding.induce _).toHom).support, z ∈ (Ca : Set V) := by
        intro z hz; simp only [Walk.support_map, List.mem_map] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        exact Finset.mem_filter.mpr ⟨z'.2, z'.2, hru.trans ⟨p.takeUntil z' hz'⟩⟩
      exact ⟨(p.map (Embedding.induce _).toHom).induce _ hall⟩
    have hCb_conn : SetConnected G Cb := by
      have : Nonempty (Cb : Set V) := ⟨⟨b, hbCb⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨_, _, hru⟩ := Finset.mem_filter.mp u.2
      obtain ⟨_, _, hrv⟩ := Finset.mem_filter.mp v.2
      obtain ⟨p⟩ := hru.symm.trans hrv
      have hall : ∀ z ∈ (p.map (Embedding.induce _).toHom).support, z ∈ (Cb : Set V) := by
        intro z hz; simp only [Walk.support_map, List.mem_map] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        exact Finset.mem_filter.mpr ⟨z'.2, z'.2, hru.trans ⟨p.takeUntil z' hz'⟩⟩
      exact ⟨(p.map (Embedding.induce _).toHom).induce _ hall⟩
    have hb_not_Ca : b ∉ Ca := fun h => Finset.disjoint_left.mp hdisj_ab h hbCb
    have ha_not_Cb : a ∉ Cb := fun h => Finset.disjoint_left.mp hdisj_ab haCa h
    obtain ⟨u, huCa, hsimU⟩ := hextract Ca a b haCa hbX hbS hb_not_Ca hCa_sub
      (fun x hx w hw hxw => by
        obtain ⟨_, _, hrx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hw, hw, hrx.trans (Adj.reachable hxw)⟩)
      hCa_conn (fun s hs => (hS_nbr s hs).1)
    obtain ⟨v, hvCb, hsimV⟩ := hextract Cb b a hbCb haX haS ha_not_Cb hCb_sub
      (fun x hx w hw hxw => by
        obtain ⟨_, _, hrx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hw, hw, hrx.trans (Adj.reachable hxw)⟩)
      hCb_conn (fun s hs => (hS_nbr s hs).2)
    have huX : u ∈ X := Finset.sdiff_subset (hCa_sub huCa)
    have hvX : v ∈ X := Finset.sdiff_subset (hCb_sub hvCb)
    have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_ab huCa (h ▸ hvCb)
    exact ⟨u, huX, v, hvX, huv_ne, hno_ab u huCa v hvCb, hsimU, hsimV⟩

/-- A clique tree of `G[X]` with pairwise incomparable clique bags and running intersection. -/
structure CliqueTree (G : SimpleGraph V) (X : Finset V) where
  n : ℕ
  hn : 0 < n
  T : SimpleGraph (Fin n)
  isTree : T.IsTree
  bag : Fin n → Finset V
  bag_sub : ∀ i, bag i ⊆ X
  bag_clique : ∀ i, G.IsClique (bag i : Set V)
  bag_incomp : ∀ i j, i ≠ j → ¬ bag i ⊆ bag j
  cover_vert : ∀ v ∈ X, ∃ i, v ∈ bag i
  cover_edge : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  rip : ∀ v, TreeConn isTree (Finset.univ.filter fun i => v ∈ bag i)

/-- Adding a new leaf `Fin.last n` adjacent to `i₀.castSucc` to a tree on `Fin n` yields a tree
on `Fin (n + 1)`. -/
def addLeafGraph {n : ℕ} (T : SimpleGraph (Fin n)) (i₀ : Fin n) : SimpleGraph (Fin (n + 1)) where
  Adj a b :=
    (∃ (a' b' : Fin n), a = a'.castSucc ∧ b = b'.castSucc ∧ T.Adj a' b') ∨
    (a = i₀.castSucc ∧ b = Fin.last n) ∨
    (a = Fin.last n ∧ b = i₀.castSucc)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨a', b', rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨b', a', rfl, rfl, h.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨a', b', ha, hb, h⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have : a' = b' := Fin.castSucc_injective _ (ha.symm.trans hb)
      exact T.loopless.irrefl _ (this ▸ h)
    · exact Fin.castSucc_ne_last i₀ (ha.symm.trans hb)
    · exact Fin.castSucc_ne_last i₀ (hb.symm.trans ha)⟩

def addLeafHom {n : ℕ} (T : SimpleGraph (Fin n)) (i₀ : Fin n) : T →g addLeafGraph T i₀ :=
  ⟨Fin.castSucc, fun h => Or.inl ⟨_, _, rfl, rfl, h⟩⟩

lemma addLeafGraph_isTree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (i₀ : Fin n) :
    (addLeafGraph T i₀).IsTree := by
  have hconn : (addLeafGraph T i₀).Connected := by
    have : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ x : Fin (n + 1), (addLeafGraph T i₀).Reachable x i₀.castSucc := by
      intro x
      refine Fin.lastCases ?_ (fun x' => ?_) x
      · exact Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · obtain ⟨p⟩ := hT.1 x' i₀
        exact ⟨p.map (addLeafHom T i₀)⟩
    exact (hto a).trans (hto b).symm
  have hacyc : (addLeafGraph T i₀).IsAcyclic := by
    intro v c hc
    have hno_last : Fin.last n ∉ c.support := by
      intro hmem
      let c' := c.rotate (Fin.last n) hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      cases hcr : c' with
      | nil => exact hc'.ne_nil hcr
      | @cons _ u _ hlu rest =>
        have hu : u = i₀.castSucc := by
          rcases hlu with ⟨a', b', ha, _, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩
          · exact absurd ha.symm (Fin.castSucc_ne_last _)
          · exact absurd ha.symm (Fin.castSucc_ne_last _)
          · exact hb
        subst hu
        obtain ⟨w, hlw, _, hrr⟩ := walk_cases_ne rest.reverse (Fin.castSucc_ne_last i₀).symm
        have hw : w = i₀.castSucc := by
          rcases hlw with ⟨a', b', ha, _, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩
          · exact absurd ha.symm (Fin.castSucc_ne_last _)
          · exact absurd ha.symm (Fin.castSucc_ne_last _)
          · exact hb
        subst hw
        have hed : c'.edges.Nodup := hc'.edges_nodup
        rw [hcr, Walk.edges_cons] at hed
        have hmem_e : s(Fin.last n, i₀.castSucc) ∈ rest.edges := by
          have : s(Fin.last n, i₀.castSucc) ∈ rest.reverse.edges := by
            rw [hrr, Walk.edges_cons]; exact List.mem_cons_self
          rwa [Walk.edges_reverse, List.mem_reverse] at this
        exact (List.nodup_cons.mp hed).1 hmem_e
    have hcast_back : ∀ {x y : Fin (n + 1)} (p : (addLeafGraph T i₀).Walk x y),
        Fin.last n ∉ p.support → ∀ (a b : Fin n) (hx : x = (addLeafHom T i₀) a) (hy : y = (addLeafHom T i₀) b),
        ∃ q : T.Walk a b, q.map (addLeafHom T i₀) = hx ▸ hy ▸ p := by
      intro x y p
      induction p with
      | nil =>
        intro _ a b ha hb
        have hab : a = b := Fin.castSucc_injective _ (ha.symm.trans hb)
        subst hab; subst ha
        exact ⟨Walk.nil, rfl⟩
      | @cons u w z huw rest ih =>
        intro hnl a b ha hb
        subst ha
        have hw_ne : w ≠ Fin.last n := fun h => hnl (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support _))
        obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.mpr hw_ne
        have huw' : T.Adj a w' := by
          rcases huw with ⟨a', b', ha', hb', h⟩ | ⟨_, hb'⟩ | ⟨ha', _⟩
          · rw [Fin.castSucc_injective _ ha', Fin.castSucc_injective _ hb']; exact h
          · exact absurd hb' (Fin.castSucc_ne_last _)
          · exact absurd ha' (Fin.castSucc_ne_last _)
        obtain ⟨q, hq⟩ := ih (fun h => hnl (List.mem_cons_of_mem _ h)) w' b rfl hb
        subst hb
        change q.map (addLeafHom T i₀) = rest at hq
        exact ⟨Walk.cons huw' q, by simp only [Walk.map_cons, hq]; rfl⟩
    have hv_ne : v ≠ Fin.last n := fun h => hno_last (h ▸ Walk.start_mem_support _)
    obtain ⟨v', rfl⟩ := Fin.exists_castSucc_eq.mpr hv_ne
    obtain ⟨q, hq⟩ := hcast_back c hno_last v' v' rfl rfl
    change q.map (addLeafHom T i₀) = c at hq
    have hqc : q.IsCycle := by
      rw [← hq] at hc
      exact hc.of_map
    exact hT.isAcyclic q hqc
  exact ⟨hconn, hacyc⟩

omit [Fintype V] in
/-- Every nonempty finite connected induced subgraph `G[X]` of a chordal graph `G` admits a
clique tree. -/
lemma exists_cliqueTree_aux (G : SimpleGraph V) (hG : G.IsChordal) :
    ∀ m : ℕ, ∀ X : Finset V, X.card ≤ m → X.Nonempty → SetConnected G X →
      Nonempty (CliqueTree G X) := by
  intro m
  induction m with
  | zero =>
    intro X hcard hX _
    have := Finset.card_pos.mpr hX
    omega
  | succ m ih =>
    intro X hcard hX hconn
    by_cases hcomp : ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ G.Adj a b
    · -- Non-complete: pick a simplicial vertex `v ∈ X`!
      obtain ⟨v, hvX, _, _, _, _, hsim, _⟩ :=
        exists_two_nonadj_simplicial G hG (m + 1) X hcard hconn hcomp
      let X' := X.erase v
      have hX'_card : X'.card ≤ m := by
        have : X'.card < X.card := Finset.card_erase_lt_of_mem hvX
        omega
      have hX'_ne : X'.Nonempty := by
        obtain ⟨a, ha, b, hb, hab, _⟩ := hcomp
        by_cases hav : a = v
        · exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hab (hav.trans h.symm), hb⟩⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩⟩
      -- Deleting a simplicial vertex preserves connectedness!
      have hX'_conn : SetConnected G X' := by
        have : Nonempty (X' : Set V) := hX'_ne.to_subtype
        refine ⟨fun a b => ?_⟩
        obtain ⟨p⟩ := hconn.preconnected ⟨a.1, Finset.mem_of_mem_erase a.2⟩ ⟨b.1, Finset.mem_of_mem_erase b.2⟩
        let w := p.bypass
        have hw_path : w.IsPath := p.bypass_isPath
        let vNode : (X : Set V) := ⟨v, hvX⟩
        by_cases hv_mem : vNode ∈ w.support
        · let w1 := w.takeUntil vNode hv_mem
          let w2 := w.dropUntil vNode hv_mem
          have hw1_path : w1.IsPath := hw_path.takeUntil hv_mem
          have hw2_path : w2.IsPath := hw_path.dropUntil hv_mem
          have ha_ne_v : a.1 ≠ v := (Finset.mem_erase.mp a.2).1
          have hb_ne_v : b.1 ≠ v := (Finset.mem_erase.mp b.2).1
          obtain ⟨u, hvu, r1, hr1⟩ := walk_cases_ne w1.reverse
            (fun h => ha_ne_v (congrArg Subtype.val h).symm)
          obtain ⟨z, hvz, r2, hr2⟩ := walk_cases_ne w2
            (fun h => hb_ne_v (congrArg Subtype.val h).symm)
          have hr1_no : vNode ∉ r1.support := by
            have hnd := hw1_path.reverse.support_nodup
            rw [hr1, Walk.support_cons] at hnd; exact (List.nodup_cons.mp hnd).1
          have hr2_no : vNode ∉ r2.support := by
            have hnd := hw2_path.support_nodup
            rw [hr2, Walk.support_cons] at hnd; exact (List.nodup_cons.mp hnd).1
          have huz_ne : u.1 ≠ z.1 := by
            intro heq
            have hu_eq : u = z := Subtype.ext heq
            have hnd := hw_path.support_nodup
            rw [← Walk.take_spec w hv_mem, Walk.support_append, List.nodup_append] at hnd
            have hu1 : u ∈ w1.support := by
              have : u ∈ w1.reverse.support := by rw [hr1]; simp
              rwa [Walk.support_reverse, List.mem_reverse] at this
            have hu2 : u ∈ w2.support.tail := by
              rw [hu_eq, hr2, Walk.support_cons, List.tail_cons]
              exact Walk.start_mem_support _
            exact hnd.2.2 u hu1 u hu2 rfl
          have huz : G.Adj u.1 z.1 :=
            hsim (Finset.mem_filter.mpr ⟨u.2, hvu⟩) (Finset.mem_filter.mpr ⟨z.2, hvz⟩) huz_ne
          have hall1 : ∀ x ∈ (r1.map (Embedding.induce _).toHom).support, x ∈ (X' : Set V) := by
            intro x hx; simp only [Walk.support_map, List.mem_map] at hx
            obtain ⟨x', hx', rfl⟩ := hx
            exact Finset.mem_erase.mpr ⟨fun h => hr1_no (by have : x' = vNode := Subtype.ext h; exact this ▸ hx'), x'.2⟩
          have hall2 : ∀ x ∈ (r2.map (Embedding.induce _).toHom).support, x ∈ (X' : Set V) := by
            intro x hx; simp only [Walk.support_map, List.mem_map] at hx
            obtain ⟨x', hx', rfl⟩ := hx
            exact Finset.mem_erase.mpr ⟨fun h => hr2_no (by have : x' = vNode := Subtype.ext h; exact this ▸ hx'), x'.2⟩
          have huX' : u.1 ∈ X' := Finset.mem_erase.mpr
            ⟨fun h => hr1_no (by have : u = vNode := Subtype.ext h; exact this ▸ Walk.start_mem_support _), u.2⟩
          have hzX' : z.1 ∈ X' := Finset.mem_erase.mpr
            ⟨fun h => hr2_no (by have : z = vNode := Subtype.ext h; exact this ▸ Walk.start_mem_support _), z.2⟩
          exact ⟨(((r1.map (Embedding.induce _).toHom).induce _ hall1).reverse).append
            (Walk.cons (show (G.induce (X' : Set V)).Adj ⟨u.1, huX'⟩ ⟨z.1, hzX'⟩ from huz)
              ((r2.map (Embedding.induce _).toHom).induce _ hall2))⟩
        · have hall : ∀ x ∈ (w.map (Embedding.induce _).toHom).support, x ∈ (X' : Set V) := by
            intro x hx; simp only [Walk.support_map, List.mem_map] at hx
            obtain ⟨x', hx', rfl⟩ := hx
            exact Finset.mem_erase.mpr ⟨fun h => hv_mem (by have : x' = vNode := Subtype.ext h; exact this ▸ hx'), x'.2⟩
          exact ⟨(w.map (Embedding.induce _).toHom).induce _ hall⟩
      -- Apply induction hypothesis to `X'` to get a clique tree `CT` of `G[X']`
      obtain ⟨CT⟩ := ih X' hX'_card hX'_ne hX'_conn
      -- `Nv = X.filter (G.Adj v)` is a nonempty clique in `X'`
      let Nv := X.filter (G.Adj v)
      have hNv_sub : Nv ⊆ X' := fun u hu => by
        obtain ⟨huX, huv⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_erase.mpr ⟨huv.ne.symm, huX⟩
      have hNv_ne : Nv.Nonempty := by
        obtain ⟨u, huX'⟩ := hX'_ne
        obtain ⟨p⟩ := hconn.preconnected ⟨v, hvX⟩ ⟨u, Finset.mem_of_mem_erase huX'⟩
        obtain ⟨w, hvw, _, _⟩ := walk_cases_ne p (fun h => (Finset.mem_erase.mp huX').1 (congrArg Subtype.val h).symm)
        exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hvw⟩⟩
      -- By Helly on `CT.T`, there exists a bag `i₀` containing all of `Nv`!
      have : Nonempty (Fin CT.n) := ⟨⟨0, CT.hn⟩⟩
      have hpair : ∀ u ∈ Nv, ∀ w ∈ Nv,
          ((Finset.univ.filter fun i => u ∈ CT.bag i) ∩
           (Finset.univ.filter fun i => w ∈ CT.bag i)).Nonempty := by
        intro u hu w hw
        by_cases huw : u = w
        · subst huw
          obtain ⟨i, hi⟩ := CT.cover_vert u (hNv_sub hu)
          exact ⟨i, by simp [hi]⟩
        · obtain ⟨i, hiu, hiw⟩ := CT.cover_edge u (hNv_sub hu) w (hNv_sub hw) (hsim hu hw huw)
          exact ⟨i, by simp [hiu, hiw]⟩
      obtain ⟨i₀, hi₀⟩ := helly_treeConn CT.isTree Nv hNv_ne
        (fun u => Finset.univ.filter fun i => u ∈ CT.bag i)
        (fun u hu => by
          obtain ⟨i, hi⟩ := CT.cover_vert u (hNv_sub hu)
          exact ⟨i, by simp [hi]⟩)
        (fun u _ => CT.rip u)
        hpair
      have hNv_bag : Nv ⊆ CT.bag i₀ := fun u hu => by
        have := hi₀ u hu; simpa using this
      have hv_notin_bag : ∀ i, v ∉ CT.bag i := fun i h =>
        (Finset.mem_erase.mp (CT.bag_sub i h)).1 rfl
      by_cases heq : Nv = CT.bag i₀
      · -- Case A: replace `CT.bag i₀` by `insert v (CT.bag i₀)` on the SAME tree!
        refine ⟨⟨CT.n, CT.hn, CT.T, CT.isTree,
          fun i => if i = i₀ then insert v (CT.bag i) else CT.bag i,
          ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro i
          by_cases hi : i = i₀
          · subst hi; simp only [ite_true]
            exact Finset.insert_subset hvX ((CT.bag_sub i).trans (Finset.erase_subset _ _))
          · simp only [hi, ite_false]
            exact (CT.bag_sub i).trans (Finset.erase_subset _ _)
        · intro i
          by_cases hi : i = i₀
          · subst hi; simp only [ite_true]
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact absurd rfl hab
            · exact (Finset.mem_filter.mp (heq.symm ▸ hb)).2
            · exact (Finset.mem_filter.mp (heq.symm ▸ ha)).2.symm
            · exact CT.bag_clique i ha hb hab
          · simp only [hi, ite_false]; exact CT.bag_clique i
        · intro i j hij hsub
          by_cases hi : i = i₀
          · subst hi; simp only [ite_true, hij.symm, ite_false] at hsub
            exact hv_notin_bag j (hsub (Finset.mem_insert_self v _))
          · by_cases hj : j = i₀
            · subst hj; simp only [hi, ite_true, ite_false] at hsub
              have hsub' : CT.bag i ⊆ CT.bag j := fun u hu =>
                (Finset.mem_insert.mp (hsub hu)).resolve_left (fun h => hv_notin_bag i (h ▸ hu))
              exact CT.bag_incomp i j hij hsub'
            · simp only [hi, hj, ite_false] at hsub
              exact CT.bag_incomp i j hij hsub
        · intro u huX
          by_cases huv : u = v
          · subst huv; exact ⟨i₀, by simp⟩
          · obtain ⟨i, hi⟩ := CT.cover_vert u (Finset.mem_erase.mpr ⟨huv, huX⟩)
            refine ⟨i, ?_⟩
            by_cases h : i = i₀
            · subst h; simp [hi]
            · simp [h, hi]
        · intro u huX w hwX huw
          by_cases huv : u = v
          · subst huv
            have hwN : w ∈ Nv := Finset.mem_filter.mpr ⟨hwX, huw⟩
            exact ⟨i₀, by simp, by simp [← heq, hwN]⟩
          · by_cases hwv : w = v
            · subst hwv
              have huN : u ∈ Nv := Finset.mem_filter.mpr ⟨huX, huw.symm⟩
              exact ⟨i₀, by simp [← heq, huN], by simp⟩
            · obtain ⟨i, hiu, hiw⟩ := CT.cover_edge u (Finset.mem_erase.mpr ⟨huv, huX⟩)
                w (Finset.mem_erase.mpr ⟨hwv, hwX⟩) huw
              refine ⟨i, ?_, ?_⟩
              · by_cases h : i = i₀
                · subst h; simp [hiu]
                · simp [h, hiu]
              · by_cases h : i = i₀
                · subst h; simp [hiw]
                · simp [h, hiw]
        · intro u
          by_cases huv : u = v
          · rw [huv]
            have : (Finset.univ.filter fun i => v ∈ if i = i₀ then insert v (CT.bag i) else CT.bag i) = {i₀} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              by_cases h : i = i₀ <;> simp [h, hv_notin_bag i]
            rw [this]; exact treeConn_singleton CT.isTree i₀
          · have : (Finset.univ.filter fun i => u ∈ if i = i₀ then insert v (CT.bag i) else CT.bag i) =
                (Finset.univ.filter fun i => u ∈ CT.bag i) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h : i = i₀ <;> simp [h, huv]
            rw [this]; exact CT.rip u
      · -- Case B: attach new leaf `Fin.last CT.n` with bag `insert v Nv` adjacent to `i₀.castSucc`!
        have hT' : (addLeafGraph CT.T i₀).IsTree := addLeafGraph_isTree CT.isTree i₀
        let bag' : Fin (CT.n + 1) → Finset V :=
          Fin.lastCases (insert v Nv) CT.bag
        have hpath_cast : ∀ a b : Fin CT.n,
            (treePath hT' a.castSucc b.castSucc).support =
              (treePath CT.isTree a b).support.map Fin.castSucc := by
          intro a b
          have heq := treePath_eq_of_isPath hT'
            ((treePath_isPath CT.isTree a b).map (f := addLeafHom CT.T i₀) (Fin.castSucc_injective CT.n))
          have hsup := congrArg Walk.support heq.symm
          rw [Walk.support_map] at hsup
          exact hsup
        refine ⟨⟨CT.n + 1, Nat.succ_pos _, addLeafGraph CT.T i₀, hT', bag', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [bag', Fin.lastCases_last]
            exact Finset.insert_subset hvX (hNv_sub.trans (Finset.erase_subset _ _))
          · simp only [bag', Fin.lastCases_castSucc]
            exact (CT.bag_sub i').trans (Finset.erase_subset _ _)
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [bag', Fin.lastCases_last]
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact absurd rfl hab
            · exact (Finset.mem_filter.mp hb).2
            · exact (Finset.mem_filter.mp ha).2.symm
            · exact hsim ha hb hab
          · simp only [bag', Fin.lastCases_castSucc]; exact CT.bag_clique i'
        · intro i j hij hsub
          refine Fin.lastCases (motive := fun i => i ≠ j → ¬ bag' i ⊆ bag' j) ?_ (fun i' => ?_) i hij hsub
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro h; exact absurd rfl h
            · intro _ hsub'
              simp only [bag', Fin.lastCases_last, Fin.lastCases_castSucc] at hsub'
              exact hv_notin_bag j' (hsub' (Finset.mem_insert_self v _))
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro _ hsub'
              simp only [bag', Fin.lastCases_last, Fin.lastCases_castSucc] at hsub'
              have hsubN : CT.bag i' ⊆ Nv := fun u hu =>
                (Finset.mem_insert.mp (hsub' hu)).resolve_left (fun h => hv_notin_bag i' (h ▸ hu))
              by_cases hi' : i' = i₀
              · subst hi'; exact heq (Finset.Subset.antisymm hNv_bag hsubN)
              · exact CT.bag_incomp i' i₀ hi' (hsubN.trans hNv_bag)
            · intro hij' hsub'
              simp only [bag', Fin.lastCases_castSucc] at hsub'
              exact CT.bag_incomp i' j' (fun h => hij' (congrArg Fin.castSucc h)) hsub'
        · intro u huX
          by_cases huv : u = v
          · subst huv; exact ⟨Fin.last CT.n, by simp [bag']⟩
          · obtain ⟨i, hi⟩ := CT.cover_vert u (Finset.mem_erase.mpr ⟨huv, huX⟩)
            exact ⟨i.castSucc, by simp [bag', hi]⟩
        · intro u huX w hwX huw
          by_cases huv : u = v
          · subst huv
            exact ⟨Fin.last CT.n, by simp [bag'], by simp [bag', Nv, hwX, huw]⟩
          · by_cases hwv : w = v
            · subst hwv
              exact ⟨Fin.last CT.n, by simp [bag', Nv, huX, huw.symm], by simp [bag']⟩
            · obtain ⟨i, hiu, hiw⟩ := CT.cover_edge u (Finset.mem_erase.mpr ⟨huv, huX⟩)
                w (Finset.mem_erase.mpr ⟨hwv, hwX⟩) huw
              exact ⟨i.castSucc, by simp [bag', hiu], by simp [bag', hiw]⟩
        · intro u
          by_cases huv : u = v
          · rw [huv]
            have hset : (Finset.univ.filter fun i => v ∈ bag' i) = {Fin.last CT.n} := by
              ext i; refine Fin.lastCases ?_ (fun i' => ?_) i
              · simp [bag']
              · simp [bag', hv_notin_bag i', Fin.castSucc_ne_last]
            rw [hset]; exact treeConn_singleton hT' _
          · -- The old subtree `{i'.castSucc | u ∈ CT.bag i'}` is convex in `T'`
            let Uold : Finset (Fin (CT.n + 1)) :=
              (Finset.univ.filter fun i' : Fin CT.n => u ∈ CT.bag i').map ⟨Fin.castSucc, Fin.castSucc_injective _⟩
            have hUold_conn : TreeConn hT' Uold := by
              intro a ha b hb w hw
              simp only [Uold, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk] at ha hb ⊢
              obtain ⟨a', ha', rfl⟩ := ha
              obtain ⟨b', hb', rfl⟩ := hb
              rw [onPath, hpath_cast, List.mem_map] at hw
              obtain ⟨w', hw', rfl⟩ := hw
              refine ⟨w', ?_, rfl⟩
              exact (Finset.mem_filter.mp (CT.rip u a' (by simp [ha']) b' (by simp [hb']) w' hw')).2
            by_cases huN : u ∈ Nv
            · have hset : (Finset.univ.filter fun i => u ∈ bag' i) = insert (Fin.last CT.n) Uold := by
                ext i; refine Fin.lastCases ?_ (fun i' => ?_) i
                · simp [bag', huN]
                · simp [bag', Uold, Fin.castSucc_ne_last]
              rw [hset]
              have hi0_mem : i₀.castSucc ∈ Uold := by
                simp only [Uold, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.Embedding.coeFn_mk]
                exact ⟨i₀, hNv_bag huN, rfl⟩
              exact treeConn_insert_adj hT' hUold_conn hi0_mem
                (show (addLeafGraph CT.T i₀).Adj i₀.castSucc (Fin.last CT.n) from Or.inr (Or.inl ⟨rfl, rfl⟩))
            · have hset : (Finset.univ.filter fun i => u ∈ bag' i) = Uold := by
                ext i; refine Fin.lastCases ?_ (fun i' => ?_) i
                · simp [bag', huv, huN, Uold, Fin.castSucc_ne_last]
                · simp [bag', Uold]
              rw [hset]; exact hUold_conn
    · -- Complete graph `G[X]`: single-bag clique tree!
      push Not at hcomp
      have hTree1 : (⊥ : SimpleGraph (Fin 1)).IsTree := by
        refine ⟨⟨fun a b => ?_⟩, fun v c hc => ?_⟩
        · rw [Subsingleton.elim a b]
        · cases c with
          | nil => exact hc.ne_nil rfl
          | cons h _ => exact h
      refine ⟨⟨1, Nat.one_pos, ⊥, hTree1, fun _ => X,
        fun _ => Finset.Subset.refl _,
        fun _ a ha b hb hab => hcomp a ha b hb hab,
        fun i j hij => absurd (Subsingleton.elim i j) hij,
        fun _ _ => ⟨0, by assumption⟩,
        fun _ hu _ hv _ => ⟨0, hu, hv⟩,
        fun v a ha b hb w hw => ?_⟩⟩
      rw [Subsingleton.elim w a]; exact ha

/-- Every nonempty finite connected chordal graph admits a clique tree. -/
theorem exists_cliqueTree (G : SimpleGraph V) (hG : G.IsChordal)
    (hconn : G.Connected) (hne : Nonempty V) :
    Nonempty (CliqueTree G Finset.univ) := by
  have hXne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hSconn : SetConnected G Finset.univ := by
    have : Nonempty ((Finset.univ : Finset V) : Set V) := hXne.to_subtype
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hconn a.1 b.1
    exact ⟨p.induce _ (fun _ _ => Finset.mem_univ _)⟩
  exact exists_cliqueTree_aux G hG (Fintype.card V) Finset.univ le_rfl hXne hSconn

end Chordal

end PresencisProofs.Arxiv260305100
