module

public import Mathlib

@[expose] public section

namespace SimpleGraph

/-- Cardinal-valued chromatic number of a simple graph. -/
noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

namespace SimpleGraph

open scoped Cardinal

private theorem chromaticCardinal_le_of_colorable {V : Type} (G : SimpleGraph V) {n : ℕ}
    (h : G.Colorable n) : G.chromaticCardinal ≤ n := by
  obtain ⟨c⟩ := h
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨Fin n, by simp, ⟨c⟩⟩

private theorem colorable_of_chromaticCardinal_lt {V : Type} (G : SimpleGraph V) {n : ℕ}
    (h : G.chromaticCardinal < (n + 1 : ℕ)) : G.Colorable n := by
  have hne : {κ : Cardinal | ∃ (C : Type) (_ : #C = κ), Nonempty (G.Coloring C)}.Nonempty :=
    ⟨#V, V, rfl, ⟨Coloring.mk id fun h => G.ne_of_adj h⟩⟩
  obtain ⟨α, hα, ⟨c⟩⟩ := csInf_mem hne
  have hlt : #α < (n + 1 : ℕ) := by
    rw [hα]
    exact h
  rw [Nat.cast_succ, ← Cardinal.succ_natCast, Order.lt_succ_iff] at hlt
  have : #α ≤ #(Fin n) := by simpa using hlt
  obtain ⟨e⟩ := this
  exact ⟨(Embedding.completeGraph e).toHom.comp c⟩

private theorem chromaticCardinal_eq_natCast {V : Type} (G : SimpleGraph V) (n : ℕ)
    (h₁ : G.Colorable (n + 1)) (h₂ : ¬ G.Colorable n) :
    G.chromaticCardinal = (n + 1 : ℕ) :=
  le_antisymm (chromaticCardinal_le_of_colorable G h₁)
    (not_lt.1 fun h => h₂ (colorable_of_chromaticCardinal_lt G h))

end SimpleGraph

/-!
# A counterexample to the large-girth variant of Erdős 62

Use ordered pairs of distinct labels, with adjacency given by consecutive arcs,
and require different tags from a set of size aleph one. Repeated colours on
each tag fibre would give an injection of the label set into the continuum.

Construct four finite independent parts with an edge between any two sufficiently
large subsets of distinct parts. Add only distant pairs and cap the degrees.
Counting the remaining empty rectangles gives a geometric decrease. A finite
thinning argument shows that these graphs cannot even map into the arc graph.

The source attributes the prediction to Erdős [Er87]. This argument concerns
only the finite, large-girth variant in FormalConjectures.ErdosProblems.«62».
-/

open Cardinal SimpleGraph Finset
open scoped Classical

namespace Erdos62LargeGirthProof

noncomputable section

/-! ## An uncountably chromatic graph with a prescribed upper bound -/

abbrev Label := Set (Set ℕ)
abbrev Tag := (ℵ_ 1 : Cardinal.{0}).out
abbrev Arc := {z : Label × Label // z.1 ≠ z.2}

def host : SimpleGraph (Arc × Tag) where
  Adj u v := u.2 ≠ v.2 ∧ (u.1.val.2 = v.1.val.1 ∨ v.1.val.2 = u.1.val.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun e => .inr e) (fun e => .inl e)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma host_no_nat (c : host.Coloring ℕ) : False := by
  have repeatColor (e : Arc) : ∃ i j : Tag, i ≠ j ∧ c (e, i) = c (e, j) := by
    by_contra h
    have hi : Function.Injective (fun i : Tag => c (e, i)) := by
      intro i j he
      exact by_contra fun hn => h ⟨i, j, hn, he⟩
    have hle : #Tag ≤ #ℕ := ⟨⟨fun i => c (e, i), hi⟩⟩
    rw [show #Tag = ℵ_ 1 from mk_out _, show #ℕ = ℵ₀ by simp] at hle
    exact aleph0_lt_aleph_one.not_ge hle
  let F : Label → Set ℕ := fun x =>
    {n | ∃ (e : Arc) (i : Tag), e.val.1 = x ∧ c (e, i) = n}
  have hi : Function.Injective F := by
    intro x y he
    by_contra hxy
    let e : Arc := ⟨(x, y), hxy⟩
    obtain ⟨i, j, hij, hc⟩ := repeatColor e
    have hm : c (e, i) ∈ F x := ⟨e, i, rfl, rfl⟩
    rw [he] at hm
    obtain ⟨d, k, hd, hk⟩ := hm
    by_cases h : i = k
    · exact c.valid (show host.Adj (e, j) (d, k) from
        ⟨(fun hj => hij (h.trans hj.symm)), Or.inl hd.symm⟩) (hc.symm.trans hk.symm)
    · exact c.valid (show host.Adj (e, i) (d, k) from
        ⟨h, Or.inl hd.symm⟩) hk.symm
  let S : Set (Set ℕ) := {x | ∃ a, F a = x ∧ x ∉ a}
  have hn : F S ∉ S := by
    rintro ⟨a, ha, h⟩
    exact h (by rw [hi ha]; exact ⟨a, ha, h⟩)
  exact hn ⟨S, rfl, hn⟩

lemma host_chromatic : host.chromaticCardinal = ℵ_ 1 := by
  have c : host.Coloring Tag := Coloring.mk Prod.snd fun h => h.1
  refine le_antisymm ?_ (not_lt.mp ?_)
  · apply csInf_le (OrderBot.bddBelow _)
    exact ⟨Tag, mk_out _, ⟨c⟩⟩
  intro h
  have hs : {κ : Cardinal | ∃ (C : Type) (_ : #C = κ), Nonempty (host.Coloring C)}.Nonempty :=
    ⟨#Tag, Tag, rfl, ⟨c⟩⟩
  obtain ⟨C, he, ⟨d⟩⟩ := csInf_mem hs
  have hl : #C < ℵ_ 1 := by rw [he]; exact h
  have hl' : #C ≤ #ℕ := by rw [show #ℕ = ℵ₀ by simp]; exact lt_aleph_one_iff.mp hl
  obtain ⟨f⟩ := hl'
  exact host_no_nat (Coloring.mk (fun u => f (d u)) fun h => f.injective.ne (d.valid h))

/-! ## Thinning finite rectangles -/

variable {V X : Type}

lemma split_eq (s t : Finset V) (f k : V → X) {b : ℕ}
    (hb : 0 < b) (hs : 4 * b ≤ s.card) (ht : 4 * b ≤ t.card) :
    ∃ u ⊆ s, ∃ v ⊆ t, b ≤ u.card ∧ b ≤ v.card ∧
      ∀ x ∈ u, ∀ y ∈ v, ∀ x' ∈ u, ∀ y' ∈ v, f x = k y → f x' = k y' := by
  let part (A : Finset X) := s.filter fun x => f x ∈ A
  have hex : ∃ n, ∃ A : Finset X, A.card = n ∧ b ≤ (part A).card := by
    have h : part (s.image f) = s :=
      Finset.Subset.antisymm (filter_subset _ _) fun x hx =>
        mem_filter.mpr ⟨hx, mem_image_of_mem f hx⟩
    exact ⟨_, s.image f, rfl, by rw [h]; omega⟩
  obtain ⟨A, hA, ha⟩ := Nat.find_spec hex
  have hmin (B : Finset X) (hB : B.card < A.card) : (part B).card < b := by
    exact lt_of_not_ge fun h => Nat.find_min hex (hB.trans_eq hA) ⟨B, rfl, h⟩
  by_cases hlarge : 2 * b < (part A).card
  · obtain ⟨x, hx⟩ := card_pos.mp (hb.trans_le ha)
    let a := f x
    have haA : a ∈ A := (mem_filter.mp hx).2
    have hsmall := hmin (A.erase a) (by
      rw [card_erase_of_mem haA]
      have hpos : 0 < A.card := card_pos.mpr ⟨a, haA⟩
      omega)
    let u := s.filter fun z => f z = a
    have hsub : part A ⊆ u ∪ part (A.erase a) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      by_cases e : f z = a
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1, mem_erase.mpr ⟨e, h2⟩⟩)
    have hu : b ≤ u.card := by
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hcount := card_filter_add_card_filter_not (s := t) (fun y => k y = a)
    by_cases h : b ≤ (t.filter fun y => k y = a).card
    · refine ⟨u, filter_subset _ _, t.filter (fun y => k y = a), filter_subset _ _, hu, h, ?_⟩
      intro _ _ _ _ z hz w hw _
      exact ((mem_filter.mp hz).2 : f z = a).trans (mem_filter.mp hw).2.symm
    · refine ⟨u, filter_subset _ _, t.filter (fun y => ¬ k y = a), filter_subset _ _,
        hu, by omega, ?_⟩
      intro z hz w hw _ _ _ _ e
      exact False.elim ((mem_filter.mp hw).2 (e.symm.trans (mem_filter.mp hz).2))
  · have hcount := card_filter_add_card_filter_not (s := t) (fun y => k y ∈ A)
    have hs' := card_filter_add_card_filter_not (s := s) (fun x => f x ∈ A)
    by_cases h : b ≤ (t.filter fun y => k y ∈ A).card
    · refine ⟨s.filter (fun x => f x ∉ A), filter_subset _ _,
        t.filter (fun y => k y ∈ A), filter_subset _ _,
        by unfold part at hlarge; omega, h, ?_⟩
      intro z hz w hw _ _ _ _ e
      exact False.elim ((mem_filter.mp hz).2 (e.symm ▸ (mem_filter.mp hw).2))
    · refine ⟨part A, filter_subset _ _, t.filter (fun y => k y ∉ A), filter_subset _ _,
        ha, by omega, ?_⟩
      intro z hz w hw _ _ _ _ e
      exact False.elim ((mem_filter.mp hw).2 (e ▸ (mem_filter.mp hz).2))

abbrev I := Fin 4

def uniformOn (f k : V → X) (S : I → Finset V) (i j : I) : Prop :=
  ∀ x ∈ S i, ∀ y ∈ S j, ∀ x' ∈ S i, ∀ y' ∈ S j, f x = k y → f x' = k y'

lemma thin (f k : V → X) (A : Finset (I × I)) (S : I → Finset V)
    {b : ℕ} (hb : 0 < b) (hs : ∀ i, 4 ^ A.card * b ≤ (S i).card) :
    ∃ T : I → Finset V, (∀ i, T i ⊆ S i) ∧ (∀ i, b ≤ (T i).card) ∧
      ∀ e ∈ A, e.1 ≠ e.2 → uniformOn f k T e.1 e.2 := by
  induction A using Finset.induction_on generalizing S b with
  | empty => exact ⟨S, fun _ => Subset.rfl, by simpa using hs, by simp⟩
  | @insert e A he ih =>
    have hs' (i) : 4 ^ A.card * (4 * b) ≤ (S i).card := by
      simpa [card_insert_of_notMem he, pow_succ, mul_assoc] using hs i
    obtain ⟨U, hu, hc, hreg⟩ := ih (S := S) (b := 4*b) (by omega) hs'
    have step : ∃ T : I → Finset V, (∀ i, T i ⊆ U i) ∧ (∀ i, b ≤ (T i).card) ∧
        (e.1 ≠ e.2 → uniformOn f k T e.1 e.2) := by
      by_cases hn : e.1 = e.2
      · exact ⟨U, fun _ => Subset.rfl, fun i => by have := hc i; omega,
          fun h => (h hn).elim⟩
      obtain ⟨u, h1, v, h2, h3, h4, h5⟩ := split_eq (U e.1) (U e.2) f k hb (hc _) (hc _)
      let T (i : I) := if i = e.1 then u else if i = e.2 then v else U i
      refine ⟨T, ?_, ?_, fun _ => ?_⟩
      · intro i
        by_cases a : i = e.1
        · simpa [T, a] using h1
        by_cases c : i = e.2
        · simpa [T, a, c, Ne.symm hn] using h2
        simp [T, a, c]
      · intro i
        have := hc i
        unfold T
        split_ifs <;> omega
      · simpa [uniformOn, T, Ne.symm hn] using h5
    obtain ⟨T, hsub, ht, hnew⟩ := step
    refine ⟨T, fun i => (hsub i).trans (hu i), ht, ?_⟩
    intro p hp hn
    rcases mem_insert.mp hp with rfl | h
    · exact hnew hn
    intro x hx y hy z hz w hw
    exact hreg p h hn x (hsub _ hx) y (hsub _ hy) z (hsub _ hz) w (hsub _ hw)


lemma no_four (a d : I → X) (hn : ∀ i, a i ≠ d i)
    (he : ∀ i j, i ≠ j → d i = a j ∨ d j = a i) : False := by
  have h1 := he 0 1 (by decide)
  have h2 := he 0 2 (by decide)
  have h3 := he 0 3 (by decide)
  have h12 := he 1 2 (by decide)
  have h13 := he 1 3 (by decide)
  have h23 := he 2 3 (by decide)
  have n1 := hn 1
  have n2 := hn 2
  have n3 := hn 3
  clear he hn
  grind

def Full (G : SimpleGraph V) (p : V → I) (b : ℕ) : Prop :=
  ∀ s t : Finset V, b ≤ s.card → b ≤ t.card →
    (∀ x ∈ s, ∀ y ∈ t, p x ≠ p y) → ∃ x ∈ s, ∃ y ∈ t, G.Adj x y

lemma no_arcs {G : SimpleGraph V} {p : V → I} {b : ℕ}
    (hb : 0 < b) (hf : Full G p b)
    (S : I → Finset V) (hs : ∀ i, 4 ^ 16 * b ≤ (S i).card)
    (hp : ∀ i, ∀ x ∈ S i, p x = i)
    (a d : V → X) (hn : ∀ v, a v ≠ d v)
    (he : ∀ u v, G.Adj u v → d u = a v ∨ d v = a u) : False := by
  obtain ⟨T, hsub, ht, hr⟩ := thin d a univ S hb (by simpa [I] using hs)
  have hne (i : I) : ∃ x, x ∈ T i := card_pos.mp (hb.trans_le (ht i))
  choose z hz using hne
  apply no_four (fun i => a (z i)) (fun i => d (z i)) (fun i => hn _)
  intro i j hij
  obtain ⟨u, hu, v, hv, h⟩ := hf _ _ (ht i) (ht j) (by
    intro u hu v hv
    rwa [hp i u (hsub _ hu), hp j v (hsub _ hv)])
  rcases he u v h with e | e
  · exact Or.inl (hr (i,j) (mem_univ _) hij u hu v hv _ (hz i) _ (hz j) e)
  · exact Or.inr (hr (j,i) (mem_univ _) hij.symm v hv u hu _ (hz j) _ (hz i) e)

/-! ## A safe edge insertion -/

variable [Fintype V]

def nearSet (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)

@[simp] lemma in_near {G : SimpleGraph V} {x y : V} :
    y ∈ nearSet G x ↔ G.Adj x y := by simp [nearSet]

def reach (G : SimpleGraph V) : ℕ → V → Finset V
  | 0, x => {x}
  | n + 1, x => (insert x (nearSet G x)).biUnion (reach G n)

lemma reach_bound (G : SimpleGraph V) {D : ℕ} (hd : ∀ u, (nearSet G u).card ≤ D)
    (n : ℕ) (x : V) : (reach G n x).card ≤ (D+1)^n := by
  induction n generalizing x with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _y ∈ insert x (nearSet G x), (D+1)^n := sum_le_sum fun y _ => ih y
      _ = (insert x (nearSet G x)).card * (D+1)^n := by simp
      _ ≤ (D+1)^(n+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ (hd x)))

lemma self_reach (G : SimpleGraph V) (n : ℕ) (x : V) : x ∈ reach G n x := by
  induction n with
  | zero => simp [reach]
  | succ n ih => rw [reach]; exact mem_biUnion.mpr ⟨x, mem_insert_self _ _, ih⟩

lemma walk_reach {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (n : ℕ) (h : p.length ≤ n) : v ∈ reach G n u := by
  induction p generalizing n with
  | nil => exact self_reach _ _ _
  | @cons a b c hab q ih =>
    rw [Walk.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [reach]
      exact mem_biUnion.mpr ⟨b, mem_insert_of_mem (in_near.mpr hab), ih n (by omega)⟩

def Clean (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.edges.Nodup → 0 < p.length → g ≤ p.length

def link (G : SimpleGraph V) (x y : V) (h : x ≠ y) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  symm := ⟨by
    intro u v e
    rcases e with e | ⟨e,f⟩ | ⟨e,f⟩
    exacts [.inl e.symm, .inr (.inr ⟨f,e⟩), .inr (.inl ⟨f,e⟩)]⟩
  loopless := ⟨by
    intro u e
    rcases e with e | ⟨e,f⟩ | ⟨e,f⟩
    exacts [e.ne rfl, h (e.symm.trans f), h (f.symm.trans e)]⟩

variable {G : SimpleGraph V} {x y : V}

lemma old_walk (h : x ≠ y) {u v : V} (p : (link G x y h).Walk u v)
    (hn : s(x,y) ∉ p.edges) : ∃ q : G.Walk u v, q.edges = p.edges ∧ q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons a b c e p ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hn
    obtain ⟨q, he, hl⟩ := ih hn.2
    have e' : G.Adj a b := by
      rcases e with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · exact (hn.1 rfl).elim
      · exact (hn.1 (Sym2.eq_iff.mpr (.inr ⟨rfl, rfl⟩))).elim
    exact ⟨q.cons e', by rw [Walk.edges_cons, Walk.edges_cons, he],
      by rw [Walk.length_cons, Walk.length_cons, hl]⟩

lemma split_walk (h : x ≠ y) {u v : V} (p : (link G x y h).Walk u v)
    (hd : p.edges.Nodup) (hm : s(x,y) ∈ p.edges) :
    ∃ a b : V, s(x,y) = s(a,b) ∧ ∃ (q : G.Walk u a) (r : G.Walk b v),
      q.length + r.length < p.length := by
  induction p with
  | nil => simp at hm
  | @cons a b c e p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hd
    rw [Walk.edges_cons, List.mem_cons] at hm
    rw [Walk.length_cons]
    rcases hm with he | he
    · obtain ⟨r, _, hl⟩ := old_walk h p (by rw [he]; exact hd.1)
      exact ⟨a, b, he, .nil, r, by simp [hl]⟩
    · have e' : G.Adj a b := by
        rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact e
        · exact (hd.1 he).elim
        · exact (hd.1 (by rw [Sym2.eq_swap]; exact he)).elim
      obtain ⟨a', b', heq, q, r, hl⟩ := ih hd.2 he
      exact ⟨a', b', heq, q.cons e', r, by rw [Walk.length_cons]; omega⟩

lemma clean_link {g : ℕ} (hc : Clean G g) (h : x ≠ y) (hf : y ∉ reach G g x) :
    Clean (link G x y h) g := by
  intro u p hd hp
  by_cases hm : s(x,y) ∈ p.edges
  · obtain ⟨a,b,he,q,r,hl⟩ := split_walk h p hd hm
    by_contra! hshort
    have hs : (r.append q).length ≤ g := by rw [Walk.length_append]; omega
    apply hf
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact walk_reach (r.append q).reverse g (by rw [Walk.length_reverse]; exact hs)
    · exact walk_reach (r.append q) g hs
  · obtain ⟨q, he, hl⟩ := old_walk h p hm
    rw [← hl] at hp ⊢
    exact hc u q (he.symm ▸ hd) hp


/-! ## Counting legal choices and the rectangles they meet -/

def charge (G : SimpleGraph V) : ℕ := ∑ x, (nearSet G x).card

lemma cost_link (h : x ≠ y) (G : SimpleGraph V) (v : V) :
    (nearSet (link G x y h) v).card ≤
      (nearSet G v).card + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  let N := nearSet (link G x y h) v
  by_cases hx : v = x
  · have hy : v ≠ y := fun e => h (hx.symm.trans e)
    have hi : N ⊆ insert y (nearSet G v) := by
      intro u hu
      rcases in_near.mp hu with e | ⟨_,rfl⟩ | ⟨e,_⟩
      · exact mem_insert_of_mem (in_near.mpr e)
      · exact mem_insert_self _ _
      · exact (hy e).elim
    rw [if_pos hx, if_neg hy, add_zero]
    exact (card_le_card hi).trans (card_insert_le _ _)
  · rw [if_neg hx, add_zero]
    by_cases hy : v = y
    · have hi : N ⊆ insert x (nearSet G v) := by
        intro u hu
        rcases in_near.mp hu with e | ⟨e,_⟩ | ⟨_,rfl⟩
        · exact mem_insert_of_mem (in_near.mpr e)
        · exact (hx e).elim
        · exact mem_insert_self _ _
      rw [if_pos hy]
      exact (card_le_card hi).trans (card_insert_le _ _)
    · rw [if_neg hy, add_zero]
      apply card_le_card
      intro u hu
      rcases in_near.mp hu with e | ⟨e,_⟩ | ⟨e,_⟩
      exacts [in_near.mpr e, (hx e).elim, (hy e).elim]

lemma charge_link (h : x ≠ y) (G : SimpleGraph V) :
    charge (link G x y h) ≤ charge G + 2 := by
  unfold charge
  refine (Finset.sum_le_sum (s := univ) (fun v _ => cost_link h G v)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [add_assoc]

def light (G : SimpleGraph V) (D : ℕ) (s : Finset V) : Finset V :=
  s.filter fun x => (nearSet G x).card < D

lemma many_light {D m : ℕ} (hd : 0 < D) (hc : charge G ≤ m * D)
    {s : Finset V} (hs : 4*m ≤ s.card) : 3*m ≤ (light G D s).card := by
  let H := s.filter fun x => ¬ (nearSet G x).card < D
  have h : H.card * D ≤ m * D := calc
    _ = ∑ _x ∈ H, D := by simp
    _ ≤ ∑ x ∈ H, (nearSet G x).card := sum_le_sum fun x hx =>
      le_of_not_gt (mem_filter.mp hx).2
    _ ≤ charge G := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := hc
  have hh : H.card ≤ m := Nat.le_of_mul_le_mul_right h hd
  have he : (light G D s).card + H.card = s.card :=
    card_filter_add_card_filter_not (s := s) _
  omega

abbrev Box (V : Type) := Finset V × Finset V

def Hole (p : V → I) (m : ℕ) (G : SimpleGraph V) (r : Box V) : Prop :=
  4*m ≤ r.1.card ∧ 4*m ≤ r.2.card ∧
  (∀ u ∈ r.1, ∀ v ∈ r.2, p u ≠ p v) ∧
  (∀ u ∈ r.1, ∀ v ∈ r.2, ¬ G.Adj u v)

def holes (p : V → I) (m : ℕ) (G : SimpleGraph V) : Finset (Box V) :=
  univ.filter (Hole p m G)

def Legal (p : V → I) (D g : ℕ) (G : SimpleGraph V) (u v : V) : Prop :=
  p u ≠ p v ∧ (nearSet G u).card < D ∧ (nearSet G v).card < D ∧ v ∉ reach G g u

def score (p : V → I) (D g : ℕ) (G : SimpleGraph V) (u v : V) (r : Box V) : ℕ :=
  if Legal p D g G u v ∧ u ∈ r.1 ∧ v ∈ r.2 then 1 else 0

lemma supply {D g m : ℕ} {p : V → I} {r : Box V} (hr : Hole p m G r)
    (hd : 0 < D) (hh : (D+1)^g ≤ m)
    (hdeg : ∀ x, (nearSet G x).card ≤ D) (hc : charge G ≤ m*D) :
    m*m ≤ ∑ u, ∑ v, score p D g G u v r := by
  let A := light G D r.1
  let B := light G D r.2
  have ha : 3*m ≤ A.card := many_light hd hc hr.1
  have hb : 3*m ≤ B.card := many_light hd hc hr.2.1
  calc
    _ ≤ A.card * m := Nat.mul_le_mul_right m (by omega)
    _ = ∑ _u ∈ A, m := by simp
    _ ≤ ∑ u ∈ A, ∑ v, score p D g G u v r := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
      let C := B \ reach G g u
      have hsize : m ≤ C.card := by
        have h₁ := (reach_bound G hdeg g u).trans hh
        have h₂ : (B ∩ reach G g u).card ≤ (reach G g u).card :=
          card_le_card inter_subset_right
        have h₃ : C.card + (B ∩ reach G g u).card = B.card :=
          card_sdiff_add_card_inter _ _
        omega
      calc
        _ ≤ C.card := hsize
        _ = ∑ _v ∈ C, (1 : ℕ) := by simp
        _ ≤ ∑ v ∈ C, score p D g G u v r := by
          apply Finset.sum_le_sum
          intro v hv
          obtain ⟨hv0,hfar⟩ := mem_sdiff.mp hv
          obtain ⟨hv1,hv2⟩ := mem_filter.mp hv0
          have hl : Legal p D g G u v := ⟨hr.2.2.1 u hu1 v hv1, hu2, hv2, hfar⟩
          simp [score, hl, hu1, hv1]
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma average_pair [Nonempty V] (R : Finset (Box V)) (w : V → V → Box V → ℕ)
    {K m : ℕ} (hm : 0 < m) (hN : Fintype.card V * Fintype.card V = K * (m*m))
    (h : ∀ r ∈ R, m*m ≤ ∑ u, ∑ v, w u v r) :
    ∃ u v, R.card ≤ K * ∑ r ∈ R, w u v r := by
  let f (z : V × V) := ∑ r ∈ R, w z.1 z.2 r
  obtain ⟨⟨x,y⟩, -, hmax⟩ := exists_max_image univ f univ_nonempty
  refine ⟨x, y, Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hm hm)⟩
  calc
    R.card * (m*m) = ∑ _r ∈ R, m*m := by simp
    _ ≤ ∑ r ∈ R, ∑ u, ∑ v, w u v r := sum_le_sum h
    _ = ∑ u, ∑ v, ∑ r ∈ R, w u v r := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _u : V, ∑ _v : V, f (x,y) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => hmax (u,v) (mem_univ _)
    _ = (Fintype.card V * Fintype.card V) * f (x,y) := by simp [mul_assoc]
    _ = _ := by rw [hN]; change K * (m*m) * f (x,y) = K * f (x,y) * (m*m); ac_rfl

lemma fewer {p : V → I} {m D g K : ℕ} (h : x ≠ y)
    (hscore : (holes p m G).card ≤ K * ∑ r ∈ holes p m G, score p D g G x y r) :
    (K+1) * (holes p m (link G x y h)).card ≤ K * (holes p m G).card := by
  let R := holes p m G
  let R' := holes p m (link G x y h)
  let P (r : Box V) := Legal p D g G x y ∧ x ∈ r.1 ∧ y ∈ r.2
  have hsub : R' ⊆ R.filter (fun r => ¬ P r) := by
    intro r hr
    obtain ⟨ha,hb,he,hn⟩ := (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha, hb, he,
      fun u hu v hv e => hn u hu v hv (.inl e)⟩, ?_⟩
    rintro ⟨-,hx,hy⟩
    exact hn x hx y hy (.inr (.inl ⟨rfl,rfl⟩))
  have he : (∑ r ∈ R, score p D g G x y r) = (R.filter P).card := by
    unfold score
    change (∑ r ∈ R, if P r then 1 else 0) = _
    rw [← sum_filter]
    simp
  change R.card ≤ K * ∑ r ∈ R, score p D g G x y r at hscore
  rw [he] at hscore
  have hsum := card_filter_add_card_filter_not (s := R) P
  have h' := card_le_card hsub
  have hle : R'.card + (R.filter P).card ≤ R.card := by omega
  have hh := Nat.mul_le_mul_left K hle
  rw [Nat.mul_add] at hh
  change (K+1) * R'.card ≤ K * R.card
  rw [Nat.add_mul, one_mul]
  omega


/-! ## Greedy construction -/

def Good (p : V → I) (D g : ℕ) (G : SimpleGraph V) : Prop :=
  Clean G g ∧ (∀ v, (nearSet G v).card ≤ D) ∧ (∀ u v, G.Adj u v → p u ≠ p v)

lemma grow [Nonempty V] {D g m K : ℕ} {p : V → I}
    (hm : 0 < m) (hd : 0 < D) (hh : (D+1)^g ≤ m)
    (hN : Fintype.card V * Fintype.card V = K * (m*m))
    (hg : Good p D g G) (hc : charge G ≤ m * D) :
    ∃ H, Good p D g H ∧ charge H ≤ charge G + 2 ∧
      (K+1) * (holes p m H).card ≤ K * (holes p m G).card := by
  by_cases hzero : (holes p m G).card = 0
  · exact ⟨G, hg, by omega, by simp [hzero]⟩
  obtain ⟨u, v, hw⟩ := average_pair (holes p m G) (score p D g G) hm hN
    (fun _ hr => supply (mem_filter.mp hr).2 hd hh hg.2.1 hc)
  have hl : Legal p D g G u v := by
    by_contra h
    have hz : (∑ r ∈ holes p m G, score p D g G u v r) = 0 := by simp [score, h]
    rw [hz, mul_zero] at hw
    omega
  have h : u ≠ v := fun e => hl.1 (congrArg p e)
  refine ⟨link G u v h, ⟨clean_link hg.1 h hl.2.2.2, ?_, ?_⟩, charge_link h G,
    fewer h hw⟩
  · intro z
    refine (cost_link h G z).trans ?_
    by_cases e : z = u
    · subst z
      rw [if_pos rfl, if_neg h]
      have := hl.2.1
      omega
    rw [if_neg e]
    by_cases f : z = v
    · subst z
      rw [if_pos rfl]
      have := hl.2.2.1
      omega
    rw [if_neg f, add_zero, add_zero]
    exact hg.2.1 z
  · intro a b e
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [hg.2.2 _ _ e, hl.1, hl.1.symm]

lemma stages [Nonempty V] (p : V → I) {D g m K : ℕ}
    (hm : 0 < m) (hd : 0 < D) (hh : (D+1)^g ≤ m)
    (hN : Fintype.card V * Fintype.card V = K * (m*m))
    (t : ℕ) (ht : 2*t ≤ m*D) :
    ∃ G, Good p D g G ∧ charge G ≤ 2*t ∧
      (K+1)^t * (holes p m G).card ≤ K^t * 2^(2*Fintype.card V) := by
  induction t with
  | zero =>
    refine ⟨⊥, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v w _ hw
      cases w with
      | nil => simp at hw
      | cons e _ => exact False.elim e
    · simp [nearSet]
    · simp
    · simp [charge, nearSet]
    · have h0 := card_le_univ (holes p m (⊥ : SimpleGraph V))
      simpa [Box, Fintype.card_finset, two_mul, pow_add] using h0
  | succ t ih =>
    obtain ⟨G,hg,hc,hb⟩ := ih (by omega)
    obtain ⟨H,hH,hhc,hstep⟩ := grow hm hd hh hN hg (by omega)
    refine ⟨H,hH,by omega,?_⟩
    calc
      _ = (K+1)^t * ((K+1) * (holes p m H).card) := by rw [pow_succ, mul_assoc]
      _ ≤ (K+1)^t * (K * (holes p m G).card) := Nat.mul_le_mul_left _ hstep
      _ = K * ((K+1)^t * (holes p m G).card) := by ac_rfl
      _ ≤ K * (K^t * 2^(2*Fintype.card V)) := Nat.mul_le_mul_left _ hb
      _ = _ := by rw [pow_succ' K, mul_assoc]

lemma doubling {K : ℕ} (hk : 0 < K) : 2 * K^K ≤ (K+1)^K := by
  have aux (i : ℕ) : (K+i) * K^i ≤ K * (K+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = ((K+i+1) * K) * K^i := by rw [pow_succ]; ring
        _ ≤ ((K+i) * (K+1)) * K^i := Nat.mul_le_mul_right _ (by nlinarith)
        _ = ((K+i) * K^i) * (K+1) := by ac_rfl
        _ ≤ K * (K+1)^i * (K+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ, mul_assoc]
  refine Nat.le_of_mul_le_mul_right ?_ hk
  calc
    _ = (K+K) * K^K := by ring
    _ ≤ K * (K+1)^K := aux K
    _ = _ := mul_comm _ _

lemma exhausted {K H n : ℕ} (hk : 0 < K)
    (h : (K+1)^(K*(n+1)) * H ≤ K^(K*(n+1)) * 2^n) : H = 0 := by
  by_contra hn
  have hl : K^(K*(n+1)) * 2^n < (K+1)^(K*(n+1)) := calc
    _ < K^(K*(n+1)) * 2^(n+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))
        (by positivity)
    _ = (2 * K^K)^(n+1) := by rw [mul_pow, ← pow_mul, mul_comm]
    _ ≤ _ := by rw [pow_mul (K+1)]; exact Nat.pow_le_pow_left (doubling hk) _
  exact hl.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans h)

lemma construct [Nonempty V] (p : V → I) {L m g : ℕ}
    (hL : 0 < L) (hN : Fintype.card V = L*m)
    (hm : (2*(L*L)*(2*L+1)+1)^g ≤ m) :
    ∃ G, Clean G g ∧ (∀ u v, G.Adj u v → p u ≠ p v) ∧ Full G p (4*m) := by
  let K := L*L
  let D := 2*K*(2*L+1)
  have hk : 0 < K := Nat.mul_pos hL hL
  have hd : 0 < D := by unfold D; positivity
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hsize : Fintype.card V * Fintype.card V = K * (m*m) := by
    rw [hN]; unfold K; ac_rfl
  have ht : 2*(K*(2*Fintype.card V+1)) ≤ m*D := by
    rw [hN]
    calc
      _ ≤ 2*(K*(2*(L*m)+m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold D; ring
  obtain ⟨G, hg, -, h⟩ := stages p hm' hd (show (D+1)^g ≤ m from hm) hsize _ ht
  have he : holes p m G = ∅ := card_eq_zero.mp (exhausted hk h)
  refine ⟨G, hg.1, hg.2.2, ?_⟩
  intro s t hs ht' hp
  by_contra hno
  have hmem : (s,t) ∈ holes p m G :=
    mem_filter.mpr ⟨mem_univ _, hs, ht', hp, fun u hu v hv e => hno ⟨u,hu,v,hv,e⟩⟩
  rw [he] at hmem
  simp at hmem


/-! ## The girth convention requires a genuine cycle -/

lemma forest_leaf (hg : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ u ∈ S, ∀ v ∈ S, G.Adj x u → G.Adj x v → u = v := by
  let P (n : ℕ) := ∃ a b : V, ∃ q : G.Walk a b,
    q.IsPath ∧ q.length = n ∧ ∀ x ∈ q.support, x ∈ S
  let A := (range (Fintype.card V)).filter P
  have memA {a b : V} {q : G.Walk a b} (hp : q.IsPath)
      (h : ∀ x ∈ q.support, x ∈ S) : q.length ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr hp.length_lt, a, b, q, hp, rfl, h⟩
  obtain ⟨z, hz⟩ := hs
  have hA : A.Nonempty := ⟨_, memA (q := (.nil : G.Walk z z)) Walk.IsPath.nil
    (by simpa using hz)⟩
  obtain ⟨n, hn, hmax⟩ := exists_max_image A id hA
  obtain ⟨a,b,q,hp,hl,hsub⟩ := (mem_filter.mp hn).2
  have step (u : V) (hu : u ∈ S) (e : G.Adj a u) : s(a,u) ∈ q.edges := by
    have hmem : u ∈ q.support := by
      by_contra h
      have hpath : (q.cons e.symm).IsPath := by
        rw [Walk.cons_isPath_iff]
        exact ⟨hp,h⟩
      have hnew : ∀ x ∈ (q.cons e.symm).support, x ∈ S := by
        intro x hx
        change x ∈ u :: q.support at hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | h'
        exacts [hu, hsub _ h']
      have hle : (q.cons e.symm).length ≤ n := hmax _ (memA hpath hnew)
      rw [Walk.length_cons] at hle
      omega
    by_contra h
    have hn' : s(u,a) ∉ (q.takeUntil u hmem).edges := by
      rw [Sym2.eq_swap]
      exact fun h' => h (q.edges_takeUntil_subset_edges hmem h')
    exact hg _ ((Walk.cons_isCycle_iff _ e.symm).2 ⟨hp.takeUntil hmem, hn'⟩)
  have start {u v : V} (w : G.Walk u v) : u ∈ w.support := by
    cases w <;> simp
  refine ⟨a, hsub _ (start q), ?_⟩
  intro u hu v hv eu ev
  have h1 := step u hu eu
  have h2 := step v hv ev
  clear step hmax hn
  cases q with
  | nil => simp at h1
  | @cons _ c _ e r =>
    rw [Walk.cons_isPath_iff] at hp
    have onlyFirst (w : V) (h : s(a,w) ∈ (r.cons e).edges) : w = c := by
      rw [Walk.edges_cons, List.mem_cons] at h
      rcases h with he | he
      · rcases Sym2.eq_iff.mp he with h | h
        · exact h.2
        · exact (e.ne h.1).elim
      · exact (hp.2 (r.fst_mem_support_of_mem_edges he)).elim
    exact (onlyFirst u h1).trans (onlyFirst v h2).symm

lemma forest_color (hg : G.IsAcyclic) : G.Colorable 3 := by
  have aux (n : ℕ) (S : Finset V) (hs : S.card = n) :
      ∃ c : V → Fin 3, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    induction n generalizing S with
    | zero =>
      rw [card_eq_zero.mp hs]
      exact ⟨fun _ => 0, by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,hleaf⟩ := forest_leaf hg S (card_pos.mp (by omega))
      obtain ⟨c,hc⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx, hs]; omega)
      have hav : ∃ i : Fin 3, ∀ y ∈ S, G.Adj x y → i ≠ c y := by
        by_cases hex : ∃ y ∈ S, G.Adj x y
        · obtain ⟨z,hz,he⟩ := hex
          obtain ⟨i, hi⟩ := exists_ne (c z)
          exact ⟨i, fun y hy h => by rw [hleaf y hy z hz h he]; exact hi⟩
        · exact ⟨0, fun y hy h => (hex ⟨y,hy,h⟩).elim⟩
      obtain ⟨i,hi⟩ := hav
      refine ⟨fun v => if v = x then i else c v, ?_⟩
      intro u hu v hv e
      by_cases h : u = x
      · subst u
        simpa [e.ne.symm] using hi v hv e
      by_cases h' : v = x
      · subst v
        simpa [h] using (hi u hu e.symm).symm
      simpa [h,h'] using hc u (mem_erase.mpr ⟨h,hu⟩) v (mem_erase.mpr ⟨h',hv⟩) e
  obtain ⟨c,hc⟩ := aux _ univ rfl
  exact ⟨Coloring.mk c fun {u v} e => hc u (mem_univ _) v (mem_univ _) e⟩

lemma clean_girth {g : ℕ} (hc : Clean G g) (hn : ¬ G.Colorable 3) : g ≤ G.girth := by
  obtain ⟨x,q,hq,h⟩ := G.exists_girth_eq_length.mpr (fun ha => hn (forest_color ha))
  rw [h]
  have hd := hq.isTrail
  rw [Walk.isTrail_def] at hd
  exact hc x q hd (by have := hq.three_le_length; omega)

/-! ## Assemble the counterexample -/

lemma obstruction (g : ℕ) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      H.chromaticCardinal = 4 ∧ g ≤ H.girth ∧ ¬ H ⊑ host := by
  let L : ℕ := 4 * (4^16 * 4)
  let m : ℕ := (2*(L*L)*(2*L+1)+1)^g
  have hm : 0 < m := by unfold m; positivity
  let n := 4^16 * (4*m)
  have hn : 0 < n := by unfold n; positivity
  let W := I × Fin n
  letI : Nonempty W := ⟨(0, ⟨0, hn⟩)⟩
  let p : W → I := Prod.fst
  have hN : Fintype.card W = L * m := by
    change Fintype.card (Fin 4 × Fin n) = L * m
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    unfold n L
    ac_rfl
  obtain ⟨H,hg,hp,hf⟩ := construct p (g := g) (by unfold L; positivity : 0 < L) hN
    (le_refl m)
  let S (i : I) : Finset W := univ.image (fun j : Fin n => (i,j))
  have hs (i : I) : 4^16 * (4*m) ≤ (S i).card := by
    unfold S
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ,
      Fintype.card_fin] <;> exact le_rfl
  have hpart (i : I) (x : W) (hx : x ∈ S i) : p x = i := by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    rfl
  have hno := no_arcs (X := Fin 3) (by omega : 0 < 4*m) hf S hs hpart
  have h3 : ¬ H.Colorable 3 := by
    rintro ⟨c⟩
    have hn' : ∀ a : Fin 3, a ≠ a + 1 := by decide
    have he : ∀ a b : Fin 3, a ≠ b → a + 1 = b ∨ b + 1 = a := by decide
    exact hno c (fun x => c x + 1) (fun _ => hn' _) fun _ _ h => he _ _ (c.valid h)
  have h4 : H.Colorable 4 := ⟨Coloring.mk p fun e => hp _ _ e⟩
  refine ⟨W, inferInstance, H, ?_, clean_girth hg h3, ?_⟩
  · rw [chromaticCardinal_eq_natCast H 3 h4 h3]
    norm_num
  · rintro ⟨f⟩
    exact no_arcs (by omega : 0 < 4*m) hf S hs hpart
      (fun x => (f x).1.val.1) (fun x => (f x).1.val.2) (fun x => (f x).1.property)
      (fun _ _ e => (f.toHom.map_rel e).2)

end

theorem not_large_girth :
    ¬ (∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
        ∃ g : ℕ, ∀ (W : Type) [Finite W] (H : SimpleGraph W),
          H.chromaticCardinal = 4 → g ≤ H.girth → H ⊑ G) := by
  intro h
  obtain ⟨g,hg⟩ := h _ host host_chromatic
  obtain ⟨W, inst, H, h4, hlen, hno⟩ := obstruction g
  exact hno (@hg W inst H h4 hlen)

end Erdos62LargeGirthProof

namespace Erdos62

open Cardinal SimpleGraph in
theorem erdos_62.variants.large_girth_false :
    ¬ (∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
        ∃ g : ℕ, ∀ (W : Type) [Finite W] (H : SimpleGraph W),
          H.chromaticCardinal = 4 → g ≤ H.girth → H ⊑ G) :=
  Erdos62LargeGirthProof.not_large_girth

end Erdos62
