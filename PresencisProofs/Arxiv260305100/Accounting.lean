module

public import PresencisProofs.Arxiv260305100.CliqueTree

@[expose] public section

/-!
# Isolation Lemma, Cut-Slack Accounting, Disjoint Leaf Separators, and Simultaneous Restoration

Implements Sections 2, 3, and 4 of the proof of `no_minimally_tough_chordal_above_one`:
- Lemma 1: Edge-deletion isolation inside a simplicial neighborhood (`(N[x] ∪ N[y]) \ {x, y} ⊆ S`).
- Section 3: Clique-tree cut-slack `qDir` and `Delta`, Lemma 2 (`0 ≤ Delta U`), Eq. (3)
  (`qDir p q + qDir q p ≤ |A|`), and Lemma 3 (Monotonicity of `Delta`).
- Section 4: Leaf separators `B_L`, `|B_L| ≥ 2t`, Eq. (5)–(6) (`Delta (U_L x y) < t + 1`),
  Lemma 4 (distinct leaf separators are pairwise disjoint, and `3 ≤ CT.n`),
  and Lemma 5 (Simultaneous Restoration: `|Z| ≤ Delta (U_L x y) < t + 1`).
-/

namespace PresencisProofs.Arxiv260305100

open SimpleGraph Mathoverflow210811
open scoped Classical

variable {V : Type*} [Fintype V]

/-! ### Section 2: The Isolation Lemma -/

/-- **Lemma 1 (Isolation Lemma).** Let `v` be simplicial in `G`, let `x, y ∈ N(v)` be distinct,
and suppose `S : Finset V` witnesses that `G - xy` is not `t`-tough (`1 < c((G-xy)-S)` and
`|S| < t * c((G-xy)-S)`). Then every neighbor of `x` or `y` other than `x, y` lies in `S`. -/
lemma isolation_lemma {G : SimpleGraph V} {t : ℝ} (hT : IsTough G t)
    {v x y : V} (hsim : IsSimplicialIn G Finset.univ v)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy_ne : x ≠ y)
    {S : Finset V}
    (hc_gt : 1 < numComponents (G.deleteEdges {s(x, y)}) (S : Set V))
    (hS_lt : (S.card : ℝ) < t * (numComponents (G.deleteEdges {s(x, y)}) (S : Set V) : ℝ)) :
    x ∉ S ∧ y ∉ S ∧
    (∀ w, G.Adj x w → w ≠ y → w ∈ S) ∧
    (∀ w, G.Adj y w → w ≠ x → w ∈ S) := by
  let H := G.deleteEdges {s(x, y)}
  have hxy : G.Adj x y := hsim (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩) hxy_ne
  -- Helper: if `x ∈ S ∨ y ∈ S`, then `H.induce Sᶜ = G.induce Sᶜ`, contradicting `hT`!
  have hnot_in : ∀ {a b : V}, (a = x ∧ b = y ∨ a = y ∧ b = x) → a ∉ S := by
    intro a b hab haS
    have heq : H.induce (S : Set V)ᶜ = G.induce (S : Set V)ᶜ := by
      ext ⟨u, hu⟩ ⟨w, hw⟩
      simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      intro _ he
      have hau : a = u ∨ a = w := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := (Sym2.eq_iff.mp he)
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · have := (Sym2.eq_iff.mp he)
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
      rcases hau with rfl | rfl
      · exact hu haS
      · exact hw haS
    have hnum : numComponents H (S : Set V) = numComponents G (S : Set V) := by
      unfold numComponents; rw [heq]
    have hge := hT (S : Set V) (hnum ▸ hc_gt)
    rw [Set.ncard_coe_finset] at hge
    linarith [hnum ▸ hS_lt]
  have hxS : x ∉ S := hnot_in (Or.inl ⟨rfl, rfl⟩)
  have hyS : y ∉ S := hnot_in (Or.inr ⟨rfl, rfl⟩)
  -- `x` and `y` cannot be reachable in `H.induce Sᶜ` (else `c(G - S) = c(H - S)`)
  have hnot_reach : ¬ (H.induce (S : Set V)ᶜ).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ := by
    intro hreach
    -- Then the canonical map `(H.induce Sᶜ).ConnectedComponent → (G.induce Sᶜ).ConnectedComponent` is a bijection!
    let φ : (H.induce (S : Set V)ᶜ).ConnectedComponent → (G.induce (S : Set V)ᶜ).ConnectedComponent :=
      compLift
        (fun u => (G.induce (S : Set V)ᶜ).connectedComponentMk u)
        (fun _ _ huw => ConnectedComponent.sound (Adj.reachable huw.1))
    have hbij : Function.Bijective φ := by
      constructor
      · intro c1 c2 hfeq
        induction c1 using ConnectedComponent.ind with | _ u =>
        induction c2 using ConnectedComponent.ind with | _ w =>
        have hgr := ConnectedComponent.exact hfeq
        obtain ⟨p⟩ := hgr
        clear hfeq
        -- Replace any step using `s(x, y)` with `hreach` (or `hreach.symm`)!
        have hhr : (H.induce (S : Set V)ᶜ).Reachable u w := by
          induction p with
          | nil => exact Reachable.refl _
          | @cons a b c hab rest ih =>
            refine Reachable.trans ?_ ih
            by_cases he : s(a.1, b.1) = s(x, y)
            · rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · have ha' : a = ⟨x, hxS⟩ := Subtype.ext ha
                have hb' : b = ⟨y, hyS⟩ := Subtype.ext hb
                rw [ha', hb']; exact hreach
              · have ha' : a = ⟨y, hyS⟩ := Subtype.ext ha
                have hb' : b = ⟨x, hxS⟩ := Subtype.ext hb
                rw [ha', hb']; exact hreach.symm
            · exact Adj.reachable (by
                simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
                exact ⟨hab, he⟩)
        exact ConnectedComponent.sound hhr
      · intro c
        induction c using ConnectedComponent.ind with | _ u =>
        exact ⟨(H.induce (S : Set V)ᶜ).connectedComponentMk u, rfl⟩
    have hnum : numComponents H (S : Set V) = numComponents G (S : Set V) :=
      Nat.card_congr (Equiv.ofBijective φ hbij)
    have hge := hT (S : Set V) (hnum ▸ hc_gt)
    rw [Set.ncard_coe_finset] at hge
    linarith [hnum ▸ hS_lt]
  -- Every common neighbor of `x` and `y` belongs to `S`
  have hcommon : ∀ w, G.Adj x w → G.Adj y w → w ∈ S := by
    intro w hxw hyw
    by_contra hwS
    have h1 : (H.induce (S : Set V)ᶜ).Adj ⟨x, hxS⟩ ⟨w, hwS⟩ := by
      simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hxw, fun he => ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨_, hwy⟩ | ⟨hxy', _⟩
      · exact G.loopless.irrefl y (hwy ▸ hyw)
      · exact hxy_ne hxy'
    have h2 : (H.induce (S : Set V)ᶜ).Adj ⟨w, hwS⟩ ⟨y, hyS⟩ := by
      simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hyw.symm, fun he => ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨hwx, _⟩ | ⟨_, hxy'⟩
      · exact G.loopless.irrefl x (hwx ▸ hxw)
      · exact hxy_ne hxy'.symm
    exact hnot_reach ((Adj.reachable h1).trans (Adj.reachable h2))
  have hvS : v ∈ S := hcommon v hvx.symm hvy.symm
  -- One-sided isolation helper (applied to `(x, y)` and `(y, x)`)
  have hiso : ∀ {a b : V}, (a = x ∧ b = y ∨ a = y ∧ b = x) →
      ∀ (haS : a ∉ S) (hbS : b ∉ S), G.Adj v a → G.Adj v b → a ≠ b →
      ¬ (H.induce (S : Set V)ᶜ).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ →
      ∀ w, G.Adj a w → w ≠ b → w ∈ S := by
    intro a b hab haS hbS hva hvb hab_ne hnr w haw hwb
    by_contra hwS
    have hwa_ne : w ≠ a := haw.ne.symm
    let S' : Finset V := insert a (S.erase v)
    have hcard' : S'.card = S.card := by
      rw [Finset.card_insert_of_notMem (fun h => haS (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hvS]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
      omega
    have hS'_compl : ∀ u, u ∉ S → u ≠ a → u ∉ S' := by
      intro u huS hua huS'
      rcases Finset.mem_insert.mp huS' with rfl | h
      · exact hua rfl
      · exact huS (Finset.mem_of_mem_erase h)
    -- Every neighbor of `v` in `(S' : Set V)ᶜ` MUST equal `b`!
    have hv_only_b : ∀ u, u ∉ S' → G.Adj v u → u = b := by
      intro u huS' hvu
      by_contra hub
      have hua : u ≠ a := fun h => huS' (h ▸ Finset.mem_insert_self a _)
      have huv : u ≠ v := hvu.ne.symm
      have hau : G.Adj a u := hsim (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩) hua.symm
      have hbu : G.Adj b u := hsim (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩) (Ne.symm hub)
      have huS : u ∈ S := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcommon u hau hbu
        · exact hcommon u hbu hau
      exact huS' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, huS⟩))
    -- Key bypass: any walk in `G.induce S'ᶜ` between two vertices in `Sᶜ \ {a}` yields reachability in `H.induce Sᶜ`!
    have hwalk_to_H : ∀ {u1 u2 : ((S' : Set V)ᶜ : Set V)} (p : (G.induce (S' : Set V)ᶜ).Walk u1 u2),
        ∀ (hu1 : u1.1 ∉ S) (hu2 : u2.1 ∉ S),
        (H.induce (S : Set V)ᶜ).Reachable ⟨u1.1, hu1⟩ ⟨u2.1, hu2⟩ := by
      intro u1 u2 p hu1 hu2
      -- Induct on `p.length` using a strong induction on walk length so we can skip `b - v - b`!
      suffices hgen : ∀ n : ℕ, ∀ {z1 z2 : ((S' : Set V)ᶜ : Set V)} (q : (G.induce (S' : Set V)ᶜ).Walk z1 z2),
          q.length ≤ n → ∀ (hz1 : z1.1 ∉ S) (hz2 : z2.1 ∉ S),
          (H.induce (S : Set V)ᶜ).Reachable ⟨z1.1, hz1⟩ ⟨z2.1, hz2⟩ from
        hgen p.length p le_rfl hu1 hu2
      intro n
      induction n with
      | zero =>
        intro z1 z2 q hlen hz1 hz2
        cases q with
        | nil => exact Reachable.refl _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro z1 z2 q hlen hz1 hz2
        cases q with
        | nil => exact Reachable.refl _
        | @cons _ m _ hzm rest =>
          have hz1_ne_a : z1.1 ≠ a := fun h => z1.2 (h ▸ Finset.mem_insert_self a _)
          by_cases hmS : m.1 ∈ S
          · -- Since `m ∉ S' = insert a (S.erase v)` and `m ∈ S`, we MUST have `m = v`!
            have hmv : m.1 = v := by
              by_contra hne
              exact m.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hmS⟩))
            -- Since `G.Adj z1 m` and `m = v`, `z1 = b`!
            have hz1b : z1.1 = b := hv_only_b z1.1 z1.2 (hmv ▸ hzm.symm)
            -- Look at the next step of `rest` (cannot be `nil` since `z2 ∉ S` while `m = v ∈ S`)
            cases rest with
            | nil => exact absurd hmS hz2
            | @cons _ m2 _ hmm2 rest2 =>
              have hm2b : m2.1 = b := hv_only_b m2.1 m2.2 (hmv ▸ hmm2)
              have hm2S : m2.1 ∉ S := hm2b ▸ hbS
              have hstep : (H.induce (S : Set V)ᶜ).Reachable ⟨z1.1, hz1⟩ ⟨m2.1, hm2S⟩ := by
                have : (⟨z1.1, hz1⟩ : ((S : Set V)ᶜ : Set V)) = ⟨m2.1, hm2S⟩ := Subtype.ext (hz1b.trans hm2b.symm)
                rw [this]
              exact hstep.trans (ih rest2 (by simp at hlen; omega) hm2S hz2)
          · -- `m ∉ S`, and neither `z1` nor `m` equals `a`, so edge `z1 - m` is NOT `s(x, y)`!
            have hm_ne_a : m.1 ≠ a := fun h => m.2 (h ▸ Finset.mem_insert_self a _)
            have hne_xy : s(z1.1, m.1) ≠ s(x, y) := by
              intro he
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hz1_ne_a h1
                · exact hm_ne_a h2
              · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hm_ne_a h2
                · exact hz1_ne_a h1
            have hadjH : (H.induce (S : Set V)ᶜ).Adj ⟨z1.1, hz1⟩ ⟨m.1, hmS⟩ := by
              simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨hzm, hne_xy⟩
            exact (Adj.reachable hadjH).trans
              (ih rest (by simp at hlen; omega) hmS hz2)
    -- Construct an injection `(H.induce Sᶜ).ConnectedComponent → (G.induce S'ᶜ).ConnectedComponent`!
    let ca : (H.induce (S : Set V)ᶜ).ConnectedComponent :=
      (H.induce (S : Set V)ᶜ).connectedComponentMk ⟨a, haS⟩
    have hw_not_S' : w ∉ S' := hS'_compl w hwS hwa_ne
    have hcomp_rep : ∀ c : (H.induce (S : Set V)ᶜ).ConnectedComponent,
        ∃ u : V, ∃ huS : u ∉ S, u ≠ a ∧ (H.induce (S : Set V)ᶜ).connectedComponentMk ⟨u, huS⟩ = c := by
      intro c
      by_cases hca : c = ca
      · subst hca
        refine ⟨w, hwS, hwa_ne, ConnectedComponent.sound ?_⟩
        have hne_xy : s(w, a) ≠ s(x, y) := by
          intro he
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hwa_ne h1
            · exact hwb h1
          · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hwb h1
            · exact hwa_ne h1
        exact Adj.reachable (by
          simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨haw.symm, hne_xy⟩)
      · induction c using ConnectedComponent.ind with | _ u =>
        refine ⟨u.1, u.2, fun hua => hca (by
          have : u = ⟨a, haS⟩ := Subtype.ext hua; rw [this]), rfl⟩
    choose rep hrep_nS hrep_nea hrep_eq using hcomp_rep
    let ψ : (H.induce (S : Set V)ᶜ).ConnectedComponent → (G.induce (S' : Set V)ᶜ).ConnectedComponent :=
      fun c => (G.induce (S' : Set V)ᶜ).connectedComponentMk
        ⟨rep c, hS'_compl (rep c) (hrep_nS c) (hrep_nea c)⟩
    have hψ_inj : Function.Injective ψ := by
      intro c1 c2 hfeq
      obtain ⟨p⟩ := ConnectedComponent.exact hfeq
      have hhr := hwalk_to_H p (hrep_nS c1) (hrep_nS c2)
      rw [← hrep_eq c1, ← hrep_eq c2]
      exact ConnectedComponent.sound hhr
    have hcle : numComponents H (S : Set V) ≤ numComponents G (S' : Set V) :=
      Nat.card_le_card_of_injective ψ hψ_inj
    have hgt' : 1 < numComponents G (S' : Set V) := lt_of_lt_of_le hc_gt hcle
    have hT' := hT (S' : Set V) hgt'
    rw [Set.ncard_coe_finset, hcard'] at hT'
    have hcleR : (numComponents H (S : Set V) : ℝ) ≤ (numComponents G (S' : Set V) : ℝ) := by
      exact_mod_cast hcle
    have ht_nonneg : 0 ≤ t := by
      by_contra hlt; push Not at hlt
      have : t * (numComponents H (S : Set V) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)
      have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
    nlinarith
  refine ⟨hxS, hyS,
    hiso (Or.inl ⟨rfl, rfl⟩) hxS hyS hvx hvy hxy_ne hnot_reach,
    hiso (Or.inr ⟨rfl, rfl⟩) hyS hxS hvy hvx hxy_ne.symm (fun h => hnot_reach h.symm)⟩

/-! ### Section 3: Clique-Tree Cut-Slack Accounting -/

section Accounting

variable {G : SimpleGraph V} (CT : CliqueTree G Finset.univ)

/-- Union of all bags in a collection `U` of clique-tree nodes. -/
noncomputable def bagUnion (U : Finset (Fin CT.n)) : Finset V :=
  U.biUnion CT.bag

/-- Occurrence subtree `T_v` of a vertex `v : V` in the clique tree. -/
noncomputable def occSubtree (v : V) : Finset (Fin CT.n) :=
  Finset.univ.filter fun i => v ∈ CT.bag i

/-- Adhesion `A_{p, q} = bag p ∩ bag q` of an adjacent pair of bags. -/
noncomputable def adhesion (p q : Fin CT.n) : Finset V :=
  CT.bag p ∩ CT.bag q

/-- Exclusive vertices `X_{p, q} = V(side p q) \ (bag p ∩ bag q)` in direction `(p, q)`. -/
noncomputable def dirVerts (p q : Fin CT.n) : Finset V :=
  bagUnion CT (side CT.isTree p q) \ adhesion CT p q

lemma occSubtree_nonempty (v : V) : (occSubtree CT v).Nonempty := by
  obtain ⟨i, hi⟩ := CT.cover_vert v (Finset.mem_univ v)
  exact ⟨i, by simp [occSubtree, hi]⟩

lemma occSubtree_treeConn (v : V) : TreeConn CT.isTree (occSubtree CT v) := CT.rip v

lemma bagUnion_occSubtree_iff (x w : V) :
    w ∈ bagUnion CT (occSubtree CT x) ↔ w = x ∨ G.Adj x w := by
  simp only [bagUnion, occSubtree, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hx, hw⟩
    by_cases h : w = x
    · exact Or.inl h
    · exact Or.inr (CT.bag_clique i hx hw (Ne.symm h))
  · rintro (h | hadj)
    · subst w
      obtain ⟨i, hi⟩ := CT.cover_vert x (Finset.mem_univ x)
      exact ⟨i, hi, hi⟩
    · exact CT.cover_edge x (Finset.mem_univ x) w (Finset.mem_univ w) hadj

lemma dirVerts_nonempty {p q : Fin CT.n} (hadj : CT.T.Adj p q) :
    (dirVerts CT p q).Nonempty := by
  have hns : ¬ CT.bag q ⊆ CT.bag p := CT.bag_incomp q p hadj.ne.symm
  rw [Finset.not_subset] at hns
  obtain ⟨v, hvq, hvp⟩ := hns
  refine ⟨v, Finset.mem_sdiff.mpr ⟨?_, fun h => hvp (Finset.mem_inter.mp h).1⟩⟩
  exact Finset.mem_biUnion.mpr ⟨q, right_mem_side CT.isTree hadj, hvq⟩

/-- Running intersection: `v ∈ dirVerts CT p q` iff `occSubtree CT v ⊆ side CT.isTree p q`. -/
lemma mem_dirVerts_iff_occSubtree_subset {p q : Fin CT.n} (hadj : CT.T.Adj p q) (v : V) :
    v ∈ dirVerts CT p q ↔ occSubtree CT v ⊆ side CT.isTree p q := by
  constructor
  · intro hv i hi
    simp only [occSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hv_u, hv_na⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨j, hj_side, hvj⟩ := Finset.mem_biUnion.mp hv_u
    by_contra hi_ns
    have hi_opp : i ∈ side CT.isTree q p :=
      not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hadj i).not.mp hi_ns)
    obtain ⟨hp_on, hq_on⟩ := onPath_of_opposite_sides CT.isTree hadj hj_side hi_opp
    have hvp : v ∈ CT.bag p := by
      have := CT.rip v j (by simp [hvj]) i (by simp [hi]) p hp_on
      simpa using this
    have hvq : v ∈ CT.bag q := by
      have := CT.rip v j (by simp [hvj]) i (by simp [hi]) q hq_on
      simpa using this
    exact hv_na (Finset.mem_inter.mpr ⟨hvp, hvq⟩)
  · intro hsub
    obtain ⟨j, hj⟩ := occSubtree_nonempty CT v
    have hj_side : j ∈ side CT.isTree p q := hsub hj
    have hvj : v ∈ CT.bag j := (Finset.mem_filter.mp hj).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj_side, hvj⟩, fun ha => ?_⟩
    have hvp : v ∈ CT.bag p := (Finset.mem_inter.mp ha).1
    have hp_side : p ∈ side CT.isTree p q := hsub (by simp [occSubtree, hvp])
    exact left_not_mem_side CT.isTree p q hp_side

/-- For an edge `p - q`, `V \ (bag p ∩ bag q) = dirVerts p q ⊔ dirVerts q p` with no cross edges. -/
lemma dirVerts_disjoint_symm {p q : Fin CT.n} (hadj : CT.T.Adj p q) :
    Disjoint (dirVerts CT p q) (dirVerts CT q p) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  obtain ⟨i, hi⟩ := occSubtree_nonempty CT v
  exact Finset.disjoint_left.mp (side_disjoint_symm CT.isTree hadj)
    ((mem_dirVerts_iff_occSubtree_subset CT hadj v).mp h1 hi)
    ((mem_dirVerts_iff_occSubtree_subset CT hadj.symm v).mp h2 hi)

lemma dirVerts_union_symm {p q : Fin CT.n} (hadj : CT.T.Adj p q) :
    dirVerts CT p q ∪ dirVerts CT q p = Finset.univ \ adhesion CT p q := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · exact (Finset.mem_sdiff.mp h).2
    · have := (Finset.mem_sdiff.mp h).2
      simpa [adhesion, Finset.inter_comm] using this
  · intro hna
    obtain ⟨i, hi⟩ := occSubtree_nonempty CT v
    by_cases h1 : i ∈ side CT.isTree p q
    · left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, h1, (Finset.mem_filter.mp hi).2⟩, hna⟩
    · right
      have h2 : i ∈ side CT.isTree q p := not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree hadj i).not.mp h1)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, h2, (Finset.mem_filter.mp hi).2⟩, ?_⟩
      simpa [adhesion, Finset.inter_comm] using hna

lemma no_edge_dirVerts_symm {p q : Fin CT.n} (hadj : CT.T.Adj p q)
    {u w : V} (hu : u ∈ dirVerts CT p q) (hw : w ∈ dirVerts CT q p) : ¬ G.Adj u w := by
  intro huw
  obtain ⟨i, hiu, hiw⟩ := CT.cover_edge u (Finset.mem_univ _) w (Finset.mem_univ _) huw
  have hiu' : i ∈ occSubtree CT u := by simp [occSubtree, hiu]
  have hiw' : i ∈ occSubtree CT w := by simp [occSubtree, hiw]
  exact Finset.disjoint_left.mp (side_disjoint_symm CT.isTree hadj)
    ((mem_dirVerts_iff_occSubtree_subset CT hadj u).mp hu hiu')
    ((mem_dirVerts_iff_occSubtree_subset CT hadj.symm w).mp hw hiw')

/-- Partition of `V \ bagUnion CT U` into the `dirVerts CT e.1 e.2` over `e ∈ boundaryEdges CT.T U`. -/
lemma bagUnion_compl_partition {U : Finset (Fin CT.n)} (hU : U.Nonempty)
    (hconv : TreeConn CT.isTree U) :
    Finset.univ \ bagUnion CT U =
      (boundaryEdges CT.T U).biUnion (fun e => dirVerts CT e.1 e.2) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := occSubtree_nonempty CT v
    have hiU : i ∉ U := fun h => hv (Finset.mem_biUnion.mpr ⟨i, h, (Finset.mem_filter.mp hi).2⟩)
    obtain ⟨e, ⟨he, his⟩, _⟩ := existsUnique_boundary_of_not_mem CT.isTree hU hconv hiU
    refine ⟨e, he, ?_⟩
    rw [mem_boundaryEdges_iff] at he
    rw [mem_dirVerts_iff_occSubtree_subset CT he.2.2]
    intro j hj
    by_contra hj_ns
    have hj_opp : j ∈ side CT.isTree e.2 e.1 :=
      not_not.mp ((mem_side_iff_not_mem_side_symm CT.isTree he.2.2 j).not.mp hj_ns)
    obtain ⟨he1_on, _⟩ := onPath_of_opposite_sides CT.isTree he.2.2 his hj_opp
    have hve1 : v ∈ CT.bag e.1 := by
      have := CT.rip v i hi j hj e.1 he1_on
      simpa using this
    exact hv (Finset.mem_biUnion.mpr ⟨e.1, he.1, hve1⟩)
  · rintro ⟨e, he, hve⟩
    rw [mem_boundaryEdges_iff] at he
    have hsub := (mem_dirVerts_iff_occSubtree_subset CT he.2.2 v).mp hve
    intro hvU
    obtain ⟨i, hiU, hvi⟩ := Finset.mem_biUnion.mp hvU
    have hi_side : i ∈ side CT.isTree e.1 e.2 := hsub (by simp [occSubtree, hvi])
    have := side_subset_compl_of_boundary CT.isTree hconv (mem_boundaryEdges_iff.mpr he) hi_side
    exact (Finset.mem_sdiff.mp this).2 hiU

lemma dirVerts_subset_compl_bagUnion {U : Finset (Fin CT.n)}
    (hconv : TreeConn CT.isTree U) {e : Fin CT.n × Fin CT.n} (he : e ∈ boundaryEdges CT.T U) :
    dirVerts CT e.1 e.2 ⊆ Finset.univ \ bagUnion CT U := by
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvU => ?_⟩
  obtain ⟨i, hiU, hvi⟩ := Finset.mem_biUnion.mp hvU
  have he' := mem_boundaryEdges_iff.mp he
  have hi_occ : i ∈ occSubtree CT v := by simp [occSubtree, hvi]
  have hi_side := (mem_dirVerts_iff_occSubtree_subset CT he'.2.2 v).mp hv hi_occ
  exact (Finset.mem_sdiff.mp (side_subset_compl_of_boundary CT.isTree hconv he hi_side)).2 hiU

lemma boundary_dirVerts_pairwiseDisjoint {U : Finset (Fin CT.n)} (hU : U.Nonempty)
    (hconv : TreeConn CT.isTree U) :
    (boundaryEdges CT.T U : Set (Fin CT.n × Fin CT.n)).PairwiseDisjoint
      (fun e => dirVerts CT e.1 e.2) := by
  intro e1 he1 e2 he2 hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨i, hi⟩ := occSubtree_nonempty CT v
  have hi1 := (mem_dirVerts_iff_occSubtree_subset CT (mem_boundaryEdges_iff.mp he1).2.2 v).mp hv1 hi
  have hi2 := (mem_dirVerts_iff_occSubtree_subset CT (mem_boundaryEdges_iff.mp he2).2.2 v).mp hv2 hi
  exact Finset.disjoint_left.mp
    (boundary_sides_pairwiseDisjoint CT.isTree hU hconv he1 he2 hne) hi1 hi2

lemma no_edge_between_boundary_dirVerts {U : Finset (Fin CT.n)} (hU : U.Nonempty)
    (hconv : TreeConn CT.isTree U) {e1 e2 : Fin CT.n × Fin CT.n}
    (he1 : e1 ∈ boundaryEdges CT.T U) (he2 : e2 ∈ boundaryEdges CT.T U) (hne : e1 ≠ e2)
    {u w : V} (hu : u ∈ dirVerts CT e1.1 e1.2) (hw : w ∈ dirVerts CT e2.1 e2.2) :
    ¬ G.Adj u w := by
  intro huw
  obtain ⟨i, hiu, hiw⟩ := CT.cover_edge u (Finset.mem_univ _) w (Finset.mem_univ _) huw
  have hiu' : i ∈ occSubtree CT u := by simp [occSubtree, hiu]
  have hiw' : i ∈ occSubtree CT w := by simp [occSubtree, hiw]
  have hi1 := (mem_dirVerts_iff_occSubtree_subset CT (mem_boundaryEdges_iff.mp he1).2.2 u).mp hu hiu'
  have hi2 := (mem_dirVerts_iff_occSubtree_subset CT (mem_boundaryEdges_iff.mp he2).2.2 w).mp hw hiw'
  exact Finset.disjoint_left.mp
    (boundary_sides_pairwiseDisjoint CT.isTree hU hconv he1 he2 hne) hi1 hi2

/-- Direction potential `q_J = max_{D ⊆ X_J} (t * c(G[X_J] - D) - |D|)`. -/
noncomputable def qDir (t : ℝ) (p q : Fin CT.n) : ℝ :=
  (dirVerts CT p q).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
    (fun D => t * (compCount G (dirVerts CT p q \ D) : ℝ) - (D.card : ℝ))

lemma le_qDir (t : ℝ) (p q : Fin CT.n) {D : Finset V} (hD : D ⊆ dirVerts CT p q) :
    t * (compCount G (dirVerts CT p q \ D) : ℝ) - (D.card : ℝ) ≤ qDir CT t p q :=
  Finset.le_sup' (fun D => t * (compCount G (dirVerts CT p q \ D) : ℝ) - (D.card : ℝ))
    (Finset.mem_powerset.mpr hD)

lemma exists_opt_qDir (t : ℝ) (p q : Fin CT.n) :
    ∃ D ⊆ dirVerts CT p q,
      t * (compCount G (dirVerts CT p q \ D) : ℝ) - (D.card : ℝ) = qDir CT t p q := by
  obtain ⟨D, hD_mem, hD_max⟩ :=
    (dirVerts CT p q).powerset.exists_max_image
      (fun D => t * (compCount G (dirVerts CT p q \ D) : ℝ) - (D.card : ℝ))
      ⟨∅, Finset.empty_mem_powerset _⟩
  refine ⟨D, Finset.mem_powerset.mp hD_mem, le_antisymm (le_qDir CT t p q (Finset.mem_powerset.mp hD_mem)) ?_⟩
  exact Finset.sup'_le _ _ (fun D' hD' => hD_max D' hD')

lemma le_qDir_of_adj {t : ℝ} (ht : 0 < t) {p q : Fin CT.n} (hadj : CT.T.Adj p q) :
    t ≤ qDir CT t p q := by
  have h0 := le_qDir CT t p q (Finset.empty_subset _)
  simp only [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at h0
  have hc : (1 : ℝ) ≤ (compCount G (dirVerts CT p q) : ℝ) := by
    exact_mod_cast compCount_pos_of_nonempty G (dirVerts_nonempty CT hadj)
  nlinarith

lemma opt_compCount_pos {t : ℝ} (ht : 0 < t) {p q : Fin CT.n} (hadj : CT.T.Adj p q)
    {D : Finset V} (_hD : D ⊆ dirVerts CT p q)
    (hopt : t * (compCount G (dirVerts CT p q \ D) : ℝ) - (D.card : ℝ) = qDir CT t p q) :
    1 ≤ compCount G (dirVerts CT p q \ D) := by
  by_contra h0
  push Not at h0
  have hc0 : compCount G (dirVerts CT p q \ D) = 0 := by omega
  have hge := le_qDir_of_adj CT ht hadj
  rw [← hopt, hc0, Nat.cast_zero, mul_zero, zero_sub] at hge
  have : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  linarith

/-- Cut slack `Δ(U) = |V(U)| - ∑_{e ∈ ∂U} q_{e}`. -/
noncomputable def Delta (t : ℝ) (U : Finset (Fin CT.n)) : ℝ :=
  ((bagUnion CT U).card : ℝ) - ∑ e ∈ boundaryEdges CT.T U, qDir CT t e.1 e.2

/-- **Lemma 2 (Nonnegative cut slack).** If `U` is nonempty and tree-convex with at least two
boundary directions, then `0 ≤ Δ(U)`. -/
lemma delta_nonneg {t : ℝ} (ht : 0 < t) (hT : IsTough G t)
    {U : Finset (Fin CT.n)} (hU : U.Nonempty) (hconv : TreeConn CT.isTree U)
    (hdeg : 2 ≤ (boundaryEdges CT.T U).card) :
    0 ≤ Delta CT t U := by
  have hex : ∀ e ∈ boundaryEdges CT.T U, ∃ D ⊆ dirVerts CT e.1 e.2,
      t * (compCount G (dirVerts CT e.1 e.2 \ D) : ℝ) - (D.card : ℝ) = qDir CT t e.1 e.2 :=
    fun e _ => exists_opt_qDir CT t e.1 e.2
  choose Dopt hDsub hDopt using hex
  let D : (Fin CT.n × Fin CT.n) → Finset V := fun e => if he : e ∈ boundaryEdges CT.T U then Dopt e he else ∅
  let S : Finset V := bagUnion CT U ∪ (boundaryEdges CT.T U).biUnion D
  have hdisj_parts : (boundaryEdges CT.T U : Set (Fin CT.n × Fin CT.n)).PairwiseDisjoint D := by
    intro e1 he1 e2 he2 hne
    have he1' : e1 ∈ boundaryEdges CT.T U := he1
    have he2' : e2 ∈ boundaryEdges CT.T U := he2
    have h1 : D e1 ⊆ dirVerts CT e1.1 e1.2 := by simp only [D, he1', dite_true]; exact hDsub e1 he1'
    have h2 : D e2 ⊆ dirVerts CT e2.1 e2.2 := by simp only [D, he2', dite_true]; exact hDsub e2 he2'
    exact (boundary_dirVerts_pairwiseDisjoint CT hU hconv he1 he2 hne).mono h1 h2
  have hdisj_US : Disjoint (bagUnion CT U) ((boundaryEdges CT.T U).biUnion D) := by
    rw [Finset.disjoint_biUnion_right]
    intro e he
    have hsub : D e ⊆ dirVerts CT e.1 e.2 := by simp only [D, he, dite_true]; exact hDsub e he
    exact (Finset.disjoint_sdiff).mono_right (hsub.trans (dirVerts_subset_compl_bagUnion CT hconv he))
  have hS_card : S.card = (bagUnion CT U).card + ∑ e ∈ boundaryEdges CT.T U, (D e).card := by
    rw [Finset.card_union_of_disjoint hdisj_US, Finset.card_biUnion (fun e1 he1 e2 he2 hne => hdisj_parts he1 he2 hne)]
  have hcompl_S : Finset.univ \ S =
      (boundaryEdges CT.T U).biUnion (fun e => dirVerts CT e.1 e.2 \ D e) := by
    rw [show Finset.univ \ S = (Finset.univ \ bagUnion CT U) \ (boundaryEdges CT.T U).biUnion D by
      ext v; simp [S, not_or]]
    rw [bagUnion_compl_partition CT hU hconv]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨e, he, hve⟩, hnotD⟩
      exact ⟨e, he, hve, fun h => hnotD ⟨e, he, h⟩⟩
    · rintro ⟨e, he, hve1, hve2⟩
      refine ⟨⟨e, he, hve1⟩, ?_⟩
      rintro ⟨e', he', hvD'⟩
      by_cases hee : e = e'
      · subst hee; exact hve2 hvD'
      · have hsub' : D e' ⊆ dirVerts CT e'.1 e'.2 := by simp only [D, he', dite_true]; exact hDsub e' he'
        exact Finset.disjoint_left.mp (boundary_dirVerts_pairwiseDisjoint CT hU hconv he he' hee)
          hve1 (hsub' hvD')
  have hcomp_S : numComponents G (S : Set V) =
      ∑ e ∈ boundaryEdges CT.T U, compCount G (dirVerts CT e.1 e.2 \ D e) := by
    rw [numComponents_eq_compCount_sdiff, hcompl_S]
    refine compCount_biUnion_of_no_edges G _ _ ?_ ?_
    · intro e1 he1 e2 he2 hne
      exact (boundary_dirVerts_pairwiseDisjoint CT hU hconv he1 he2 hne).mono
        Finset.sdiff_subset Finset.sdiff_subset
    · intro e1 he1 e2 he2 hne u hu w hw
      exact no_edge_between_boundary_dirVerts CT hU hconv he1 he2 hne
        (Finset.sdiff_subset hu) (Finset.sdiff_subset hw)
  have hc_ge2 : 1 < numComponents G (S : Set V) := by
    rw [hcomp_S]
    have hge1 : ∀ e ∈ boundaryEdges CT.T U, 1 ≤ compCount G (dirVerts CT e.1 e.2 \ D e) := by
      intro e he
      have h1 := opt_compCount_pos CT ht (mem_boundaryEdges_iff.mp he).2.2 (hDsub e he) (hDopt e he)
      simpa [D, he] using h1
    have hsum := Finset.sum_le_sum hge1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    omega
  have hT_S := hT (S : Set V) hc_ge2
  rw [Set.ncard_coe_finset, hS_card, hcomp_S] at hT_S
  push_cast at hT_S
  rw [Finset.mul_sum] at hT_S
  have hq_sum : ∑ e ∈ boundaryEdges CT.T U, qDir CT t e.1 e.2 =
      ∑ e ∈ boundaryEdges CT.T U, (t * (compCount G (dirVerts CT e.1 e.2 \ D e) : ℝ) - ((D e).card : ℝ)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    simpa [D, he] using (hDopt e he).symm
  rw [Delta, hq_sum, Finset.sum_sub_distrib]
  linarith

/-- **Equation (3):** `qDir p q + qDir q p ≤ |adhesion p q|` for every tree edge `p - q`. -/
lemma adhesion_ge_sum_qDir {t : ℝ} (ht : 0 < t) (hT : IsTough G t)
    {p q : Fin CT.n} (hadj : CT.T.Adj p q) :
    qDir CT t p q + qDir CT t q p ≤ ((adhesion CT p q).card : ℝ) := by
  obtain ⟨D1, hD1sub, hD1opt⟩ := exists_opt_qDir CT t p q
  obtain ⟨D2, hD2sub, hD2opt⟩ := exists_opt_qDir CT t q p
  let S : Finset V := adhesion CT p q ∪ D1 ∪ D2
  have hdisj12 : Disjoint D1 D2 := (dirVerts_disjoint_symm CT hadj).mono hD1sub hD2sub
  have hdisjA1 : Disjoint (adhesion CT p q) D1 :=
    Finset.disjoint_left.mpr fun v hvA hv1 => (Finset.mem_sdiff.mp (hD1sub hv1)).2 hvA
  have hdisjA2 : Disjoint (adhesion CT p q) D2 :=
    Finset.disjoint_left.mpr fun v hvA hv2 =>
      (Finset.mem_sdiff.mp (hD2sub hv2)).2 (by simpa [adhesion, Finset.inter_comm] using hvA)
  have hS_card : S.card = (adhesion CT p q).card + D1.card + D2.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjA2, hdisj12⟩),
      Finset.card_union_of_disjoint hdisjA1]
  have hcompl : Finset.univ \ S = (dirVerts CT p q \ D1) ∪ (dirVerts CT q p \ D2) := by
    have hpart := dirVerts_union_symm CT hadj
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, S, not_or]
    constructor
    · rintro ⟨⟨hvA, hv1⟩, hv2⟩
      have hmem : v ∈ Finset.univ \ adhesion CT p q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
      rw [← hpart, Finset.mem_union] at hmem
      rcases hmem with h | h
      · exact Or.inl ⟨h, hv1⟩
      · exact Or.inr ⟨h, hv2⟩
    · rintro (⟨h1, hn1⟩ | ⟨h2, hn2⟩)
      · exact ⟨⟨(Finset.mem_sdiff.mp h1).2, hn1⟩,
          fun h => Finset.disjoint_left.mp (dirVerts_disjoint_symm CT hadj) h1 (hD2sub h)⟩
      · refine ⟨⟨?_, fun h => Finset.disjoint_left.mp (dirVerts_disjoint_symm CT hadj) (hD1sub h) h2⟩, hn2⟩
        have := (Finset.mem_sdiff.mp h2).2
        simpa [adhesion, Finset.inter_comm] using this
  have hcomp : numComponents G (S : Set V) =
      compCount G (dirVerts CT p q \ D1) + compCount G (dirVerts CT q p \ D2) := by
    rw [numComponents_eq_compCount_sdiff, hcompl]
    exact compCount_union_of_no_edges G
      ((dirVerts_disjoint_symm CT hadj).mono Finset.sdiff_subset Finset.sdiff_subset)
      (fun u hu w hw => no_edge_dirVerts_symm CT hadj (Finset.sdiff_subset hu) (Finset.sdiff_subset hw))
  have hc1 := opt_compCount_pos CT ht hadj hD1sub hD1opt
  have hc2 := opt_compCount_pos CT ht hadj.symm hD2sub hD2opt
  have hc_gt : 1 < numComponents G (S : Set V) := by rw [hcomp]; omega
  have hT_S := hT (S : Set V) hc_gt
  rw [Set.ncard_coe_finset, hS_card, hcomp] at hT_S
  push_cast at hT_S
  rw [← hD1opt, ← hD2opt]
  linarith

/-- Adding one adjacent bag `q` (`p ∈ U, q ∉ U, T.Adj p q`) introduces `bag q \ adhesion p q`,
and `Δ(insert q U) - Δ(U) = |bag q \ adhesion p q| + qDir p q - ∑_{r ≠ p, q ~ r} qDir q r ≥ 0`. -/
lemma delta_insert_adj_sub (t : ℝ) {U : Finset (Fin CT.n)} (hU : U.Nonempty)
    (hconv : TreeConn CT.isTree U) {p q : Fin CT.n} (hp : p ∈ U) (hq : q ∉ U) (hpq : CT.T.Adj p q) :
    Delta CT t (insert q U) - Delta CT t U =
      ((CT.bag q \ adhesion CT p q).card : ℝ) + qDir CT t p q -
        ∑ r ∈ Finset.univ.filter (fun r => CT.T.Adj q r ∧ r ≠ p), qDir CT t q r := by
  have hbag : bagUnion CT (insert q U) = bagUnion CT U ∪ (CT.bag q \ adhesion CT p q) := by
    ext v
    simp only [bagUnion, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, rfl | hiU, hvi⟩
      · by_cases hvU : v ∈ bagUnion CT U
        · exact Or.inl (Finset.mem_biUnion.mp hvU)
        · refine Or.inr ⟨hvi, fun ha => hvU (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_inter.mp ha).1⟩)⟩
      · exact Or.inl ⟨i, hiU, hvi⟩
    · rintro (⟨i, hiU, hvi⟩ | ⟨hvq, _⟩)
      · exact ⟨i, Or.inr hiU, hvi⟩
      · exact ⟨q, Or.inl rfl, hvq⟩
  have hdisj_bag : Disjoint (bagUnion CT U) (CT.bag q \ adhesion CT p q) := by
    rw [Finset.disjoint_left]
    intro v hvU hvq
    obtain ⟨i, hiU, hvi⟩ := Finset.mem_biUnion.mp hvU
    obtain ⟨hvq', hna⟩ := Finset.mem_sdiff.mp hvq
    have hi_opp : i ∈ side CT.isTree q p := by
      rw [mem_side_iff_not_mem_side_symm CT.isTree hpq.symm]
      intro hi'
      exact hq (hconv p hp i hiU q ((mem_side_iff_onPath CT.isTree hpq i).mp hi'))
    obtain ⟨hp_on, _⟩ := onPath_of_opposite_sides CT.isTree hpq (right_mem_side CT.isTree hpq) hi_opp
    have hvp : v ∈ CT.bag p := by
      have := CT.rip v q (by simp [hvq']) i (by simp [hvi]) p hp_on
      simpa using this
    exact hna (Finset.mem_inter.mpr ⟨hvp, hvq'⟩)
  have hcard_bag : (bagUnion CT (insert q U)).card =
      (bagUnion CT U).card + (CT.bag q \ adhesion CT p q).card := by
    rw [hbag, Finset.card_union_of_disjoint hdisj_bag]
  have hbd := boundaryEdges_insert_adj CT.isTree hU hconv hp hq hpq
  have hpq_mem : (p, q) ∈ boundaryEdges CT.T U := mem_boundaryEdges_iff.mpr ⟨hp, hq, hpq⟩
  have hdisj_bd : Disjoint ((boundaryEdges CT.T U).erase (p, q))
      ((Finset.univ.filter fun r => CT.T.Adj q r ∧ r ≠ p).image fun r => (q, r)) := by
    rw [Finset.disjoint_right]
    rintro ⟨a, b⟩ hab hmem
    obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hab
    cases heq
    exact hq (mem_boundaryEdges_iff.mp (Finset.mem_of_mem_erase hmem)).1
  have hsum_bd : ∑ e ∈ boundaryEdges CT.T (insert q U), qDir CT t e.1 e.2 =
      (∑ e ∈ boundaryEdges CT.T U, qDir CT t e.1 e.2) - qDir CT t p q +
        ∑ r ∈ Finset.univ.filter (fun r => CT.T.Adj q r ∧ r ≠ p), qDir CT t q r := by
    rw [hbd, Finset.sum_union hdisj_bd, Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
    have her := Finset.add_sum_erase (boundaryEdges CT.T U) (fun e => qDir CT t e.1 e.2) hpq_mem
    linarith
  rw [Delta, Delta, hcard_bag, hsum_bd]
  push_cast
  linarith

/-- One-step inequality: `qDir p q ≥ ∑_{r ≠ p, q ~ r} qDir q r - |bag q \ adhesion p q|`. -/
lemma qDir_ge_sum_children (t : ℝ) {p q : Fin CT.n} (hadj : CT.T.Adj p q) :
    (∑ r ∈ Finset.univ.filter (fun r => CT.T.Adj q r ∧ r ≠ p), qDir CT t q r) -
      ((CT.bag q \ adhesion CT p q).card : ℝ) ≤ qDir CT t p q := by
  let R := Finset.univ.filter fun r => CT.T.Adj q r ∧ r ≠ p
  have hex : ∀ r ∈ R, ∃ D ⊆ dirVerts CT q r,
      t * (compCount G (dirVerts CT q r \ D) : ℝ) - (D.card : ℝ) = qDir CT t q r :=
    fun r _ => exists_opt_qDir CT t q r
  choose Dopt hDsub hDopt using hex
  let D : Fin CT.n → Finset V := fun r => if hr : r ∈ R then Dopt r hr else ∅
  -- Partition `dirVerts CT p q = (CT.bag q \ adhesion CT p q) ⊔ ⨆_{r ∈ R} dirVerts CT q r`!
  -- Using `U = side q p` (so `p ∈ U, q ∉ U, bagUnion U` etc., or directly via `U = {p}` -> `insert q {p}`):
  -- Even cleaner: for any `r ∈ R`, `side q r ⊆ side p q` and `q ∉ side q r`!
  have hside_sub : ∀ r ∈ R, side CT.isTree q r ⊆ side CT.isTree p q := by
    intro r hr k hk
    obtain ⟨hqr, hrp⟩ := (Finset.mem_filter.mp hr).2
    rw [mem_side_iff]
    intro hkp
    have hp_side : p ∈ side CT.isTree r q := by
      rw [mem_side_iff]
      intro hr_on
      rw [onPath, treePath_adj CT.isTree hadj.symm] at hr_on
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hr_on
      rcases hr_on with rfl | rfl
      · exact hqr.ne rfl
      · exact hrp rfl
    have hq_on := (onPath_of_opposite_sides CT.isTree hqr hk hp_side).1
    have hl1 := treePath_length_eq_add CT.isTree hkp
    have hl2 := treePath_length_eq_add CT.isTree ((onPath_symm CT.isTree).mp hq_on)
    rw [treePath_adj CT.isTree hadj.symm, Walk.length_cons, Walk.length_nil] at hl1
    rw [treePath_adj CT.isTree hadj, Walk.length_cons, Walk.length_nil] at hl2
    omega
  have hdir_sub : ∀ r ∈ R, dirVerts CT q r ⊆ dirVerts CT p q := by
    intro r hr v hv
    obtain ⟨hqr, _⟩ := (Finset.mem_filter.mp hr).2
    rw [mem_dirVerts_iff_occSubtree_subset CT hadj]
    exact ((mem_dirVerts_iff_occSubtree_subset CT hqr v).mp hv).trans (hside_sub r hr)
  -- Distinct `r1 ≠ r2 ∈ R` have disjoint `side q r1` and `side q r2` (boundary edges of `{q}`!)
  have hR_bd : ∀ r ∈ R, (q, r) ∈ boundaryEdges CT.T {q} := fun r hr => by
    obtain ⟨hqr, _⟩ := (Finset.mem_filter.mp hr).2
    exact mem_boundaryEdges_iff.mpr ⟨Finset.mem_singleton_self q, Finset.notMem_singleton.mpr hqr.ne.symm, hqr⟩
  have hdir_disj : (R : Set (Fin CT.n)).PairwiseDisjoint (fun r => dirVerts CT q r) := by
    intro r1 hr1 r2 hr2 hne
    have hbd := boundary_dirVerts_pairwiseDisjoint CT (Finset.singleton_nonempty q)
      (treeConn_singleton CT.isTree q) (hR_bd r1 hr1) (hR_bd r2 hr2) (fun h => hne (Prod.mk.inj h).2)
    exact hbd
  have hno_edge : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 →
      ∀ u ∈ dirVerts CT q r1, ∀ w ∈ dirVerts CT q r2, ¬ G.Adj u w := by
    intro r1 hr1 r2 hr2 hne u hu w hw
    exact no_edge_between_boundary_dirVerts CT (Finset.singleton_nonempty q)
      (treeConn_singleton CT.isTree q) (hR_bd r1 hr1) (hR_bd r2 hr2)
      (fun h => hne (Prod.mk.inj h).2) hu hw
  have hdisj_top : Disjoint (CT.bag q \ adhesion CT p q) (R.biUnion fun r => dirVerts CT q r) := by
    rw [Finset.disjoint_biUnion_right]
    intro r hr
    rw [Finset.disjoint_left]
    intro v hvq hvr
    have hqr := (Finset.mem_filter.mp hr).2.1
    have hq_side : q ∈ side CT.isTree q r :=
      (mem_dirVerts_iff_occSubtree_subset CT hqr v).mp hvr (by simp [occSubtree, (Finset.mem_sdiff.mp hvq).1])
    exact left_not_mem_side CT.isTree q r hq_side
  have hpart : dirVerts CT p q = (CT.bag q \ adhesion CT p q) ∪ R.biUnion (fun r => dirVerts CT q r) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hv
      by_cases hvq : v ∈ CT.bag q
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvq, (Finset.mem_sdiff.mp hv).2⟩)
      · right
        have hnotU : v ∉ bagUnion CT {q} := by simp [bagUnion, hvq]
        have hmem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnotU⟩
        rw [bagUnion_compl_partition CT (Finset.singleton_nonempty q) (treeConn_singleton CT.isTree q),
          Finset.mem_biUnion] at hmem
        obtain ⟨⟨a, r⟩, har, hvr⟩ := hmem
        rw [mem_boundaryEdges_iff, Finset.mem_singleton] at har
        obtain ⟨rfl, hrq, hqr⟩ := har
        have hrp : r ≠ p := by
          intro hrp; subst hrp
          exact Finset.disjoint_left.mp (dirVerts_disjoint_symm CT hadj) hv hvr
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr, hrp⟩, hvr⟩
    · rintro (hvq | ⟨r, hr, hvr⟩)
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨q, right_mem_side CT.isTree hadj, (Finset.mem_sdiff.mp hvq).1⟩,
           (Finset.mem_sdiff.mp hvq).2⟩
      · exact hdir_sub r hr hvr
  -- Take `Dtot = (CT.bag q \ adhesion CT p q) ∪ R.biUnion D ⊆ dirVerts CT p q`!
  let Dtot := (CT.bag q \ adhesion CT p q) ∪ R.biUnion D
  have hDtot_sub : Dtot ⊆ dirVerts CT p q := by
    rw [hpart]
    refine Finset.union_subset_union_right ?_
    refine Finset.biUnion_subset.mpr fun r hr => ?_
    exact (show D r ⊆ dirVerts CT q r by simp [D, hr, hDsub r hr]).trans (Finset.subset_biUnion_of_mem _ hr)
  have hDtot_card : Dtot.card = (CT.bag q \ adhesion CT p q).card + ∑ r ∈ R, (D r).card := by
    have h1 : Disjoint (CT.bag q \ adhesion CT p q) (R.biUnion D) :=
      hdisj_top.mono_right (Finset.biUnion_subset.mpr fun r hr =>
        (show D r ⊆ dirVerts CT q r by simp [D, hr, hDsub r hr]).trans (Finset.subset_biUnion_of_mem _ hr))
    rw [Finset.card_union_of_disjoint h1, Finset.card_biUnion]
    intro r1 hr1 r2 hr2 hne
    have hr1' : r1 ∈ R := hr1
    have hr2' : r2 ∈ R := hr2
    exact (hdir_disj hr1 hr2 hne).mono
      (by simp only [D, hr1', dite_true]; exact hDsub r1 hr1')
      (by simp only [D, hr2', dite_true]; exact hDsub r2 hr2')
  have hrem : dirVerts CT p q \ Dtot = R.biUnion (fun r => dirVerts CT q r \ D r) := by
    rw [hpart]
    ext v
    simp only [Dtot, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, not_or]
    constructor
    · rintro ⟨hv1 | ⟨r, hr, hvr⟩, hnq, hnotD⟩
      · exact absurd hv1 hnq
      · exact ⟨r, hr, hvr, fun h => hnotD ⟨r, hr, h⟩⟩
    · rintro ⟨r, hr, hvr, hvDr⟩
      refine ⟨Or.inr ⟨r, hr, hvr⟩,
        fun hq' => Finset.disjoint_left.mp hdisj_top (Finset.mem_sdiff.mpr hq') (Finset.mem_biUnion.mpr ⟨r, hr, hvr⟩), ?_⟩
      rintro ⟨r', hr', hvDr'⟩
      by_cases hrr : r = r'
      · subst hrr; exact hvDr hvDr'
      · exact Finset.disjoint_left.mp (hdir_disj hr hr' hrr) hvr
          ((show D r' ⊆ dirVerts CT q r' by simp [D, hr', hDsub r' hr']) hvDr')
  have hcomp : compCount G (dirVerts CT p q \ Dtot) =
      ∑ r ∈ R, compCount G (dirVerts CT q r \ D r) := by
    rw [hrem]
    exact compCount_biUnion_of_no_edges G R _
      (fun r1 hr1 r2 hr2 hne => (hdir_disj hr1 hr2 hne).mono Finset.sdiff_subset Finset.sdiff_subset)
      (fun r1 hr1 r2 hr2 hne u hu w hw => hno_edge r1 hr1 r2 hr2 hne u (Finset.sdiff_subset hu) w (Finset.sdiff_subset hw))
  have hle := le_qDir CT t p q hDtot_sub
  rw [hcomp, hDtot_card] at hle
  push_cast at hle
  rw [Finset.mul_sum] at hle
  have hqsum : ∑ r ∈ R, qDir CT t q r =
      ∑ r ∈ R, (t * (compCount G (dirVerts CT q r \ D r) : ℝ) - ((D r).card : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simpa [D, hr] using (hDopt r hr).symm
  rw [hqsum, Finset.sum_sub_distrib]
  linarith

lemma delta_le_delta_insert_adj (t : ℝ) {U : Finset (Fin CT.n)} (hU : U.Nonempty)
    (hconv : TreeConn CT.isTree U) {p q : Fin CT.n} (hp : p ∈ U) (hq : q ∉ U) (hpq : CT.T.Adj p q) :
    Delta CT t U ≤ Delta CT t (insert q U) := by
  have hdiff := delta_insert_adj_sub CT t hU hconv hp hq hpq
  have hge := qDir_ge_sum_children CT t hpq
  linarith

/-- **Lemma 3 (Monotonicity of `Δ`).** If `U ⊆ U'` are nonempty tree-convex collections of bags,
then `Δ(U) ≤ Δ(U')`. -/
lemma delta_mono (t : ℝ) {U U' : Finset (Fin CT.n)} (hU : U.Nonempty)
    (hconv : TreeConn CT.isTree U) (hconv' : TreeConn CT.isTree U') (hsub : U ⊆ U') :
    Delta CT t U ≤ Delta CT t U' := by
  suffices h : ∀ k : ℕ, ∀ U : Finset (Fin CT.n), U.Nonempty → TreeConn CT.isTree U → U ⊆ U' →
      (U' \ U).card = k → Delta CT t U ≤ Delta CT t U' from
    h (U' \ U).card U hU hconv hsub rfl
  intro k
  induction k with
  | zero =>
    intro U _ _ hsub h0
    have heq : U = U' := Finset.Subset.antisymm hsub
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    rw [heq]
  | succ k ih =>
    intro W hW hconvW hsubW hcardW
    have hne_sdiff : (U' \ W).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hne_sdiff
    obtain ⟨hwU', hwW⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨u, huW⟩ := hW
    obtain ⟨p, q, hpq, hpW, hqW, _, hq_on, _, _⟩ :=
      exists_boundary_step_on_walk (treePath CT.isTree u w) huW hwW
    have hqU' : q ∈ U' := hconv' u (hsubW huW) w hwU' q hq_on
    have h1 := delta_le_delta_insert_adj CT t ⟨u, huW⟩ hconvW hpW hqW hpq
    have hsub1 : insert q W ⊆ U' := Finset.insert_subset hqU' hsubW
    have hcard1 : (U' \ insert q W).card = k := by
      have : U' \ insert q W = (U' \ W).erase q := by ext x; simp [not_or]; tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hqU', hqW⟩), hcardW]
      omega
    exact h1.trans (ih (insert q W) (Finset.insert_nonempty q W)
      (treeConn_insert_adj CT.isTree hconvW hpW hpq) hsub1 hcard1)

/-! ### Section 4: Leaf Separators, Disjointness, and Simultaneous Restoration -/

/-- A bag `L` is a leaf of the clique tree `CT.T` if it has a unique neighbor `P`. -/
def IsLeaf (L : Fin CT.n) : Prop :=
  ∃! P : Fin CT.n, CT.T.Adj L P

/-- Every tree on `n ≥ 2` vertices has at least two leaves (in fact, for any vertex `r`, the
furthest vertex from `r` has degree 1; and starting from that leaf gives a second distinct leaf). -/
lemma exists_leaf_ne {r : Fin CT.n} (h2 : 2 ≤ CT.n) :
    ∃ L : Fin CT.n, L ≠ r ∧ IsLeaf CT L := by
  obtain ⟨L, _, hmax⟩ := Finset.univ.exists_max_image
    (fun x => (treePath CT.isTree r x).length) ⟨⟨0, CT.hn⟩, Finset.mem_univ _⟩
  have hLr : L ≠ r := by
    intro h
    subst h
    have hex : ∃ y : Fin CT.n, y ≠ L := by
      by_contra hall; push Not at hall
      have : Fintype.card (Fin CT.n) ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
      rw [Fintype.card_fin] at this; omega
    obtain ⟨y, hy⟩ := hex
    have hle := hmax y (Finset.mem_univ y)
    rw [treePath_self, Walk.length_nil] at hle
    exact hy ((treePath_length_eq_zero_iff CT.isTree).mp (Nat.eq_zero_of_le_zero hle)).symm
  -- Let `P` be the penultimate vertex on `treePath r L` (first vertex of `(treePath r L).reverse`)
  obtain ⟨P, hLP, rest, hr⟩ := walk_cases_ne (treePath CT.isTree r L).reverse hLr
  refine ⟨L, hLr, P, hLP, fun Q hLQ => ?_⟩
  by_contra hQP
  have hrev_path : (Walk.cons hLP rest).IsPath := hr ▸ (treePath_isPath CT.isTree r L).reverse
  have hL_not_in_rest : L ∉ rest.support := by
    have hnd := hrev_path.support_nodup
    rw [Walk.support_cons] at hnd
    exact (List.nodup_cons.mp hnd).1
  have hQ_not_in : Q ∉ (treePath CT.isTree r L).support := by
    intro hQmem
    have hQneL : Q ≠ L := hLQ.ne.symm
    have hQrest : Q ∈ rest.support := by
      have : Q ∈ (treePath CT.isTree r L).reverse.support := by
        rwa [Walk.support_reverse, List.mem_reverse]
      rw [hr, Walk.support_cons, List.mem_cons] at this
      exact this.resolve_left hQneL
    have hpath_PQ : ((rest.takeUntil Q hQrest).cons hLP).IsPath := by
      refine Walk.IsPath.cons ?_ ?_
      · exact hrev_path.of_cons.takeUntil hQrest
      · exact fun h => hL_not_in_rest (Walk.support_takeUntil_subset_support rest hQrest h)
    have hlen_gt : 1 < ((rest.takeUntil Q hQrest).cons hLP).length := by
      simp only [Walk.length_cons]
      obtain ⟨_, _, _, htk⟩ := walk_cases_ne (rest.takeUntil Q hQrest) (Ne.symm hQP)
      rw [htk]; simp
    have heq := treePath_eq_of_isPath CT.isTree hpath_PQ
    rw [treePath_adj CT.isTree hLQ] at heq
    have := congrArg Walk.length heq
    simp at this; omega
  have hpath_rQ : ((treePath CT.isTree r L).append (Walk.cons hLQ Walk.nil)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
    rw [List.nodup_append]
    refine ⟨(treePath_isPath CT.isTree r L).support_nodup, List.nodup_singleton Q, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    exact hQ_not_in hx
  have heq := treePath_eq_of_isPath CT.isTree hpath_rQ
  have hle := hmax Q (Finset.mem_univ Q)
  rw [← heq, Walk.length_append] at hle
  simp at hle

/-- If `L` is a leaf with neighbor `P`, then `side CT.isTree P L = {L}` and `dirVerts CT P L = bag L \ bag P`. -/
lemma side_leaf {P L : Fin CT.n} (hLP : CT.T.Adj L P) (huniq : ∀ Q, CT.T.Adj L Q → Q = P) :
    side CT.isTree P L = {L} := by
  ext k
  simp only [mem_side_iff, Finset.mem_singleton]
  constructor
  · intro hk
    cases hp : treePath CT.isTree L k with
    | nil => rfl
    | @cons _ Q _ hLQ rest =>
      exfalso
      have hQP := huniq Q hLQ
      subst hQP
      exact hk (by unfold onPath; rw [hp]; simp)
  · rintro rfl; rw [onPath_self_iff]; exact hLP.ne.symm

lemma dirVerts_leaf {P L : Fin CT.n} (hLP : CT.T.Adj L P) (huniq : ∀ Q, CT.T.Adj L Q → Q = P) :
    dirVerts CT P L = CT.bag L \ CT.bag P := by
  unfold dirVerts bagUnion adhesion
  rw [side_leaf CT hLP huniq, Finset.singleton_biUnion]
  ext v; simp [and_comm]

lemma qDir_leaf {t : ℝ} (ht : 0 < t) {P L : Fin CT.n} (hLP : CT.T.Adj L P)
    (huniq : ∀ Q, CT.T.Adj L Q → Q = P) :
    qDir CT t P L = t := by
  refine le_antisymm ?_ (le_qDir_of_adj CT ht hLP.symm)
  obtain ⟨D, hDsub, hDopt⟩ := exists_opt_qDir CT t P L
  rw [← hDopt]
  have hcl : G.IsClique ((dirVerts CT P L \ D : Finset V) : Set V) := by
    have hsub : dirVerts CT P L \ D ⊆ CT.bag L := by
      rw [dirVerts_leaf CT hLP huniq]
      exact Finset.sdiff_subset.trans Finset.sdiff_subset
    exact (CT.bag_clique L).subset hsub
  have hc : (compCount G (dirVerts CT P L \ D) : ℝ) ≤ 1 := by
    exact_mod_cast compCount_le_one_of_clique G hcl
  have hd : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Every vertex in `R_L = bag L \ bag P` is simplicial in `G`! -/
lemma leaf_private_simplicial {P L : Fin CT.n} (hLP : CT.T.Adj L P)
    (huniq : ∀ Q, CT.T.Adj L Q → Q = P) {v : V} (hv : v ∈ CT.bag L \ CT.bag P) :
    IsSimplicialIn G Finset.univ v := by
  have hv_dir : v ∈ dirVerts CT P L := by rwa [dirVerts_leaf CT hLP huniq]
  have hocc : occSubtree CT v = {L} := by
    refine Finset.Subset.antisymm ?_ ?_
    · rw [← side_leaf CT hLP huniq]
      exact (mem_dirVerts_iff_occSubtree_subset CT hLP.symm v).mp hv_dir
    · simp [occSubtree, (Finset.mem_sdiff.mp hv).1]
  intro a ha b hb hab
  have ha' : a ∈ CT.bag L := by
    obtain ⟨i, hvi, hai⟩ := CT.cover_edge v (Finset.mem_univ _) a (Finset.mem_univ _)
      (Finset.mem_filter.mp ha).2
    have hiL : i = L := Finset.mem_singleton.mp (hocc ▸ (by simp [occSubtree, hvi]))
    exact hiL ▸ hai
  have hb' : b ∈ CT.bag L := by
    obtain ⟨i, hvi, hbi⟩ := CT.cover_edge v (Finset.mem_univ _) b (Finset.mem_univ _)
      (Finset.mem_filter.mp hb).2
    have hiL : i = L := Finset.mem_singleton.mp (hocc ▸ (by simp [occSubtree, hvi]))
    exact hiL ▸ hbi
  exact CT.bag_clique L ha' hb' hab

/-- **Equation (4):** Every leaf separator `B_L = bag P ∩ bag L` has size `|B_L| ≥ 2t`. -/
lemma leaf_sep_ge_two_mul {t : ℝ} (ht : 0 < t) (hT : IsTough G t)
    {P L : Fin CT.n} (hLP : CT.T.Adj L P) :
    2 * t ≤ ((adhesion CT P L).card : ℝ) := by
  have h1 := adhesion_ge_sum_qDir CT ht hT hLP.symm
  have h2 := le_qDir_of_adj CT ht hLP.symm
  have h3 := le_qDir_of_adj CT ht hLP
  linarith

/-- Adding leaf `L` to a connected collection `U` containing its unique neighbor `P` (with `L ∉ U`)
increases `Δ` by `|R_L| + t ≥ t + 1`. -/
lemma delta_insert_leaf {t : ℝ} (ht : 0 < t) {U : Finset (Fin CT.n)} (hU : U.Nonempty)
    (hconv : TreeConn CT.isTree U) {P L : Fin CT.n} (hLP : CT.T.Adj L P)
    (huniq : ∀ Q, CT.T.Adj L Q → Q = P) (hPU : P ∈ U) (hLU : L ∉ U) :
    Delta CT t (insert L U) - Delta CT t U = ((CT.bag L \ CT.bag P).card : ℝ) + t := by
  have hdiff := delta_insert_adj_sub CT t hU hconv hPU hLU hLP.symm
  have hfilt : Finset.univ.filter (fun r => CT.T.Adj L r ∧ r ≠ P) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hLr, hne⟩; exact hne (huniq r hLr)
  rw [hfilt, Finset.sum_empty, sub_zero, qDir_leaf CT ht hLP huniq] at hdiff
  have hsd : CT.bag L \ adhesion CT P L = CT.bag L \ CT.bag P := by
    ext v; simp [adhesion]
  rwa [hsd] at hdiff

/-- **Equation (5):** For distinct `x, y ∈ B_L`, `Δ(T_x ∪ T_y) < 2t + 2`. -/
lemma delta_occSubtree_union_lt {t : ℝ} (_ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    {P L : Fin CT.n} (hLP : CT.T.Adj L P) (huniq : ∀ Q, CT.T.Adj L Q → Q = P)
    {x y : V} (hx : x ∈ adhesion CT P L) (hy : y ∈ adhesion CT P L) (hxy_ne : x ≠ y) :
    Delta CT t (occSubtree CT x ∪ occSubtree CT y) < 2 * t + 2 := by
  obtain ⟨v, hv⟩ := dirVerts_nonempty CT hLP.symm
  rw [dirVerts_leaf CT hLP huniq] at hv
  have hsim := leaf_private_simplicial CT hLP huniq hv
  have hvL : v ∈ CT.bag L := (Finset.mem_sdiff.mp hv).1
  have hv_ne_x : v ≠ x := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ (Finset.mem_inter.mp hx).1)
  have hv_ne_y : v ≠ y := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ (Finset.mem_inter.mp hy).1)
  have hvx : G.Adj v x := CT.bag_clique L hvL (Finset.mem_inter.mp hx).2 hv_ne_x
  have hvy : G.Adj v y := CT.bag_clique L hvL (Finset.mem_inter.mp hy).2 hv_ne_y
  have hxy : G.Adj x y := CT.bag_clique L (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy_ne
  have hnt := hMin s(x, y) ((mem_edgeSet G).mpr hxy)
  unfold IsTough at hnt
  push Not at hnt
  obtain ⟨Sset, hc_gt, hS_lt⟩ := hnt
  let S : Finset V := Sset.toFinset
  have hS_coe : (S : Set V) = Sset := Set.coe_toFinset Sset
  rw [← hS_coe] at hc_gt hS_lt
  rw [Set.ncard_coe_finset] at hS_lt
  obtain ⟨hxS, hyS, hiso_x, hiso_y⟩ := isolation_lemma hT hsim hvx hvy hxy_ne hc_gt hS_lt
  let U := occSubtree CT x ∪ occSubtree CT y
  have hLx : L ∈ occSubtree CT x := by simp [occSubtree, (Finset.mem_inter.mp hx).2]
  have hLy : L ∈ occSubtree CT y := by simp [occSubtree, (Finset.mem_inter.mp hy).2]
  have hU_ne : U.Nonempty := ⟨L, Finset.mem_union_left _ hLx⟩
  have hU_conv : TreeConn CT.isTree U :=
    treeConn_union_of_inter_nonempty CT.isTree (CT.rip x) (CT.rip y) hLx hLy
  -- Every vertex of `bagUnion CT U \ {x, y}` lies in `S`!
  have hU_sub_S : bagUnion CT U \ {x, y} ⊆ S := by
    intro w hw
    obtain ⟨hwU, hwnxy⟩ := Finset.mem_sdiff.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnxy
    have hw_or : w ∈ bagUnion CT (occSubtree CT x) ∨ w ∈ bagUnion CT (occSubtree CT y) := by
      obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hwU
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, h1, hwi⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, h2, hwi⟩)
    rcases hw_or with h1 | h2
    · rcases (bagUnion_occSubtree_iff CT x w).mp h1 with rfl | hadj
      · exact absurd rfl hwnxy.1
      · exact hiso_x w hadj hwnxy.2
    · rcases (bagUnion_occSubtree_iff CT y w).mp h2 with rfl | hadj
      · exact absurd rfl hwnxy.2
      · exact hiso_y w hadj hwnxy.1
  have hxU : x ∈ bagUnion CT U := Finset.mem_biUnion.mpr ⟨L, Finset.mem_union_left _ hLx, (Finset.mem_inter.mp hx).2⟩
  have hyU : y ∈ bagUnion CT U := Finset.mem_biUnion.mpr ⟨L, Finset.mem_union_left _ hLx, (Finset.mem_inter.mp hy).2⟩
  -- Decompose `S` into `(bagUnion CT U \ {x, y}) ⊔ ⨆_{e ∈ ∂U} (S ∩ dirVerts e)`!
  have hS_part : S = (bagUnion CT U \ {x, y}) ∪
      (boundaryEdges CT.T U).biUnion (fun e => S ∩ dirVerts CT e.1 e.2) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hwS
      by_cases hwU : w ∈ bagUnion CT U
      · exact Or.inl ⟨hwU, fun h => by rcases h with rfl | rfl <;> contradiction⟩
      · right
        have hmem : w ∈ Finset.univ \ bagUnion CT U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩
        rw [bagUnion_compl_partition CT hU_ne hU_conv, Finset.mem_biUnion] at hmem
        obtain ⟨e, he, hwe⟩ := hmem
        exact ⟨e, he, hwS, hwe⟩
    · rintro (h | ⟨_, _, hwS, _⟩)
      · exact hU_sub_S (Finset.mem_sdiff.mpr ⟨h.1, by simpa using h.2⟩)
      · exact hwS
  have hS_card : S.card = (bagUnion CT U).card - 2 +
      ∑ e ∈ boundaryEdges CT.T U, (S ∩ dirVerts CT e.1 e.2).card := by
    have hdisj1 : Disjoint (bagUnion CT U \ {x, y})
        ((boundaryEdges CT.T U).biUnion fun e => S ∩ dirVerts CT e.1 e.2) := by
      rw [Finset.disjoint_biUnion_right]
      intro e he
      have hsub : S ∩ dirVerts CT e.1 e.2 ⊆ Finset.univ \ bagUnion CT U :=
        Finset.inter_subset_right.trans (dirVerts_subset_compl_bagUnion CT hU_conv he)
      exact Finset.disjoint_sdiff.mono Finset.sdiff_subset hsub
    have hcard_xy : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy_ne
    have hsub_xy : ({x, y} : Finset V) ⊆ bagUnion CT U := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    calc S.card
        = (bagUnion CT U \ {x, y} ∪ (boundaryEdges CT.T U).biUnion fun e => S ∩ dirVerts CT e.1 e.2).card :=
            congrArg Finset.card hS_part
      _ = (bagUnion CT U \ {x, y}).card + ((boundaryEdges CT.T U).biUnion fun e => S ∩ dirVerts CT e.1 e.2).card :=
            Finset.card_union_of_disjoint hdisj1
      _ = (bagUnion CT U).card - 2 + ∑ e ∈ boundaryEdges CT.T U, (S ∩ dirVerts CT e.1 e.2).card := by
            rw [Finset.card_sdiff_of_subset hsub_xy, hcard_xy, Finset.card_biUnion]
            intro e1 he1 e2 he2 hne
            exact (boundary_dirVerts_pairwiseDisjoint CT hU_ne hU_conv he1 he2 hne).mono
              Finset.inter_subset_right Finset.inter_subset_right
  -- Decompose surviving vertices `(G - xy) - S`: `{x}`, `{y}`, plus `dirVerts e \ (S ∩ dirVerts e)`!
  let H := G.deleteEdges {s(x, y)}
  have hH_compl : Finset.univ \ S = ({x, y} : Finset V) ∪
      (boundaryEdges CT.T U).biUnion (fun e => dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2)) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hwS
      by_cases hwU : w ∈ bagUnion CT U
      · left
        by_contra hnot
        exact hwS (hU_sub_S (Finset.mem_sdiff.mpr ⟨hwU, by simpa using hnot⟩))
      · right
        have hmem : w ∈ Finset.univ \ bagUnion CT U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩
        rw [bagUnion_compl_partition CT hU_ne hU_conv, Finset.mem_biUnion] at hmem
        obtain ⟨e, he, hwe⟩ := hmem
        exact ⟨e, he, hwe, fun h => hwS h.1⟩
    · rintro ((rfl | rfl) | ⟨_, _, hwe, hnot⟩)
      · exact hxS
      · exact hyS
      · exact fun h => hnot ⟨h, hwe⟩
  -- Neither `x` nor `y` has any edges in `H` to anything in `Finset.univ \ S`!
  have hH_iso_x : ∀ w ∈ Finset.univ \ S, ¬ H.Adj x w := by
    intro w hw hadj
    have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
    have hwy : w ≠ y := fun h => hadj.2 ⟨by simp [h], h ▸ hxy_ne⟩
    exact hwS (hiso_x w hadj.1 hwy)
  have hH_iso_y : ∀ w ∈ Finset.univ \ S, ¬ H.Adj y w := by
    intro w hw hadj
    have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
    have hwx : w ≠ x := fun h => hadj.2 ⟨by simp [h, Sym2.eq_swap], h ▸ hxy_ne.symm⟩
    exact hwS (hiso_y w hadj.1 hwx)
  have hH_on_dir : ∀ e ∈ boundaryEdges CT.T U,
      compCount H (dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2)) =
        compCount G (dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2)) := by
    intro e he
    unfold compCount
    have heq : H.induce ((dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2) : Finset V) : Set V) =
        G.induce ((dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2) : Finset V) : Set V) := by
      ext ⟨u, hu⟩ ⟨w, hw⟩
      simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      intro _ hexy
      have hsub_compl : dirVerts CT e.1 e.2 ⊆ Finset.univ \ bagUnion CT U :=
        dirVerts_subset_compl_bagUnion CT hU_conv he
      have hu_nU : u ∉ bagUnion CT U := (Finset.mem_sdiff.mp (hsub_compl (Finset.sdiff_subset hu))).2
      rcases Sym2.eq_iff.mp hexy with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hu_nU hxU
      · exact hu_nU hyU
    rw [heq]
  have hH_comp : numComponents H (S : Set V) =
      2 + ∑ e ∈ boundaryEdges CT.T U, compCount G (dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2)) := by
    rw [numComponents_eq_compCount_sdiff, hH_compl]
    have hdisj_xy_rest : Disjoint ({x, y} : Finset V)
        ((boundaryEdges CT.T U).biUnion fun e => dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2)) := by
      rw [Finset.disjoint_biUnion_right]
      intro e he
      have hsub : dirVerts CT e.1 e.2 ⊆ Finset.univ \ bagUnion CT U :=
        dirVerts_subset_compl_bagUnion CT hU_conv he
      refine Finset.disjoint_left.mpr fun w hw hwe => ?_
      have hwnU := (Finset.mem_sdiff.mp (hsub (Finset.sdiff_subset hwe))).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hwnU hxU
      · exact hwnU hyU
    rw [compCount_union_of_no_edges H hdisj_xy_rest (fun a ha b hb => by
      have hb_compl : b ∈ Finset.univ \ S := by
        rw [hH_compl]; exact Finset.mem_union_right _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hH_iso_x b hb_compl
      · exact hH_iso_y b hb_compl)]
    have hxy_comp : compCount H ({x, y} : Finset V) = 2 := by
      rw [show ({x, y} : Finset V) = {x} ∪ {y} by ext w; simp]
      rw [compCount_union_of_no_edges H (Finset.disjoint_singleton.mpr hxy_ne) (fun a ha b hb => by
        rw [Finset.mem_singleton] at ha hb; subst ha hb
        exact fun h => h.2 ⟨by simp, hxy_ne⟩)]
      rw [compCount_eq_one_of_clique H (Finset.singleton_nonempty x) (by simp [IsClique]),
        compCount_eq_one_of_clique H (Finset.singleton_nonempty y) (by simp [IsClique])]
    rw [hxy_comp]
    congr 1
    rw [compCount_biUnion_of_no_edges H _ _
      (fun e1 he1 e2 he2 hne => (boundary_dirVerts_pairwiseDisjoint CT hU_ne hU_conv he1 he2 hne).mono
        Finset.sdiff_subset Finset.sdiff_subset)
      (fun e1 he1 e2 he2 hne u hu w hw hadj =>
        no_edge_between_boundary_dirVerts CT hU_ne hU_conv he1 he2 hne
          (Finset.sdiff_subset hu) (Finset.sdiff_subset hw) hadj.1)]
    exact Finset.sum_congr rfl hH_on_dir
  -- Combine `hS_lt`, `hS_card`, `hH_comp`, and `le_qDir`!
  have hsum_le : ∑ e ∈ boundaryEdges CT.T U,
      (t * (compCount G (dirVerts CT e.1 e.2 \ (S ∩ dirVerts CT e.1 e.2)) : ℝ) -
        ((S ∩ dirVerts CT e.1 e.2).card : ℝ)) ≤
      ∑ e ∈ boundaryEdges CT.T U, qDir CT t e.1 e.2 :=
    Finset.sum_le_sum fun e _ => le_qDir CT t e.1 e.2 Finset.inter_subset_right
  have hU_ge2 : 2 ≤ (bagUnion CT U).card := by
    have : ({x, y} : Finset V) ⊆ bagUnion CT U := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy_ne).symm
      _ ≤ (bagUnion CT U).card := Finset.card_le_card this
  rw [hS_card, hH_comp] at hS_lt
  rw [Nat.cast_add, Nat.cast_sub hU_ge2, Nat.cast_sum, Nat.cast_add, Nat.cast_sum] at hS_lt
  rw [mul_add, Finset.mul_sum] at hS_lt
  rw [Finset.sum_sub_distrib] at hsum_le
  change Delta CT t U < 2 * t + 2
  rw [Delta]
  simp only [Nat.cast_ofNat] at hS_lt
  linarith

/-- Witness region `U_L(x, y) = (T_x ∪ T_y).erase L`. -/
noncomputable def witnessRegion (L : Fin CT.n) (x y : V) : Finset (Fin CT.n) :=
  (occSubtree CT x ∪ occSubtree CT y).erase L

lemma witnessRegion_nonempty {P L : Fin CT.n} (hLP : CT.T.Adj L P)
    {x y : V} (hx : x ∈ adhesion CT P L) : (witnessRegion CT L x y).Nonempty := by
  refine ⟨P, Finset.mem_erase.mpr ⟨hLP.ne.symm, Finset.mem_union_left _ ?_⟩⟩
  simp [occSubtree, (Finset.mem_inter.mp hx).1]

lemma witnessRegion_treeConn {P L : Fin CT.n} (_hLP : CT.T.Adj L P)
    (huniq : ∀ Q, CT.T.Adj L Q → Q = P)
    {x y : V} (hx : x ∈ adhesion CT P L) (hy : y ∈ adhesion CT P L) :
    TreeConn CT.isTree (witnessRegion CT L x y) := by
  have hLx : L ∈ occSubtree CT x := by simp [occSubtree, (Finset.mem_inter.mp hx).2]
  have hLy : L ∈ occSubtree CT y := by simp [occSubtree, (Finset.mem_inter.mp hy).2]
  have hconv := treeConn_union_of_inter_nonempty CT.isTree (CT.rip x) (CT.rip y) hLx hLy
  intro u hu v hv w hw
  rw [witnessRegion, Finset.mem_erase] at hu hv ⊢
  refine ⟨?_, hconv u hu.2 v hv.2 w hw⟩
  intro hwL; subst w
  -- A leaf `L` cannot lie in the interior of a path between two vertices `u, v ≠ L`!
  have hsplit := treePath_eq_append CT.isTree hw
  have hnd := (treePath_isPath CT.isTree u v).support_nodup
  obtain ⟨Q1, hLQ1, _, h1⟩ := walk_cases_ne (treePath CT.isTree u L).reverse (Ne.symm hu.1)
  obtain ⟨Q2, hLQ2, _, h2⟩ := walk_cases_ne (treePath CT.isTree L v) (Ne.symm hv.1)
  have hQ1 : Q1 = P := huniq Q1 hLQ1
  have hQ2 : Q2 = P := huniq Q2 hLQ2
  subst Q1; subst Q2
  rw [hsplit, Walk.support_append, List.nodup_append] at hnd
  have hP1 : P ∈ (treePath CT.isTree u L).support := by
    have : P ∈ (treePath CT.isTree u L).reverse.support := by rw [h1]; simp
    rwa [Walk.support_reverse, List.mem_reverse] at this
  have hP2 : P ∈ (treePath CT.isTree L v).support.tail := by
    rw [h2, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
  exact hnd.2.2 P hP1 P hP2 rfl

/-- **Equation (6):** `Δ(U_L(x, y)) < t + 1` for distinct `x, y ∈ B_L`. -/
lemma delta_witnessRegion_lt {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    {P L : Fin CT.n} (hLP : CT.T.Adj L P) (huniq : ∀ Q, CT.T.Adj L Q → Q = P)
    {x y : V} (hx : x ∈ adhesion CT P L) (hy : y ∈ adhesion CT P L) (hxy_ne : x ≠ y) :
    Delta CT t (witnessRegion CT L x y) < t + 1 := by
  have h5 := delta_occSubtree_union_lt CT ht hT hMin hLP huniq hx hy hxy_ne
  have hLx : L ∈ occSubtree CT x := by simp [occSubtree, (Finset.mem_inter.mp hx).2]
  have hins : insert L (witnessRegion CT L x y) = occSubtree CT x ∪ occSubtree CT y :=
    Finset.insert_erase (Finset.mem_union_left _ hLx)
  have hPU : P ∈ witnessRegion CT L x y :=
    Finset.mem_erase.mpr ⟨hLP.ne.symm, Finset.mem_union_left _ (by simp [occSubtree, (Finset.mem_inter.mp hx).1])⟩
  have hLU : L ∉ witnessRegion CT L x y := Finset.notMem_erase L _
  have hstep := delta_insert_leaf CT (by linarith : 0 < t) (witnessRegion_nonempty CT hLP hx)
    (witnessRegion_treeConn CT hLP huniq hx hy) hLP huniq hPU hLU
  rw [hins] at hstep
  have hRL_ge1 : (1 : ℝ) ≤ ((CT.bag L \ CT.bag P).card : ℝ) := by
    have hne := dirVerts_nonempty CT hLP.symm
    rw [dirVerts_leaf CT hLP huniq] at hne
    exact_mod_cast Finset.card_pos.mpr hne
  linarith

/-- **Lemma 4 (Distinct leaf separators are disjoint)** and `3 ≤ CT.n`. -/
lemma leaf_separators_disjoint {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    {P L Q M : Fin CT.n} (hLP : CT.T.Adj L P) (huniqL : ∀ R, CT.T.Adj L R → R = P)
    (hMQ : CT.T.Adj M Q) (huniqM : ∀ R, CT.T.Adj M R → R = Q) (hLM : L ≠ M) :
    Disjoint (adhesion CT P L) (adhesion CT Q M) := by
  rw [Finset.disjoint_left]
  intro x hxL hxM
  -- Pick `y ∈ adhesion CT P L \ {x}` (exists since `|B_L| ≥ 2t > 2`)
  have hcardL := leaf_sep_ge_two_mul CT (by linarith) hT hLP
  have hcardL_gt1 : 1 < (adhesion CT P L).card := by
    have h2 : 2 < (adhesion CT P L).card := by
      have : (2 : ℝ) < ((adhesion CT P L).card : ℝ) := by linarith
      exact_mod_cast this
    omega
  obtain ⟨y, hyL, hxy⟩ := Finset.exists_mem_ne hcardL_gt1 x
  have h5 := delta_occSubtree_union_lt CT ht hT hMin hLP huniqL hxL hyL hxy.symm
  let U := occSubtree CT x ∪ occSubtree CT y
  have hLU : L ∈ U := Finset.mem_union_left _ (by simp [occSubtree, (Finset.mem_inter.mp hxL).2])
  have hMU : M ∈ U := Finset.mem_union_left _ (by simp [occSubtree, (Finset.mem_inter.mp hxM).2])
  have hPU : P ∈ U := Finset.mem_union_left _ (by simp [occSubtree, (Finset.mem_inter.mp hxL).1])
  have hQU : Q ∈ U := Finset.mem_union_left _ (by simp [occSubtree, (Finset.mem_inter.mp hxM).1])
  by_cases hLP_eq_M : P = M
  · -- Then `L` and `M` are adjacent leaves, so `T` has ONLY 2 bags `{L, M}`, hence `U = univ`!
    subst P
    have hQL : Q = L := (huniqM L hLP.symm).symm
    subst Q
    have huniv : U = Finset.univ := by
      ext k; simp only [Finset.mem_univ, iff_true]
      by_cases hkL : k = L
      · exact hkL ▸ hLU
      · obtain ⟨R, hLR, rest, hp⟩ := walk_cases_ne (treePath CT.isTree L k) (Ne.symm hkL)
        have hRM : R = M := huniqL R hLR
        subst R
        cases rest with
        | nil => exact hMU
        | @cons _ S _ hMS _ =>
          have hSL : S = L := huniqM S hMS
          subst S
          have hnd := (treePath_isPath CT.isTree L k).support_nodup
          rw [hp] at hnd; simp at hnd
    have hbd_empty : boundaryEdges CT.T U = ∅ := by
      ext e; simp [mem_boundaryEdges_iff, huniv]
    have hbag_all : (adhesion CT M L).card + (CT.bag L \ CT.bag M).card + (CT.bag M \ CT.bag L).card ≤
        (bagUnion CT U).card := by
      have h1 : Disjoint (adhesion CT M L) (CT.bag L \ CT.bag M) :=
        Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have h2 : Disjoint (adhesion CT M L ∪ (CT.bag L \ CT.bag M)) (CT.bag M \ CT.bag L) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2,
           Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1⟩
      have hsub : adhesion CT M L ∪ (CT.bag L \ CT.bag M) ∪ (CT.bag M \ CT.bag L) ⊆ bagUnion CT U := by
        intro v hv
        simp only [adhesion, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hv
        rcases hv with (⟨hvM, _⟩ | ⟨hvL, _⟩) | ⟨hvM, _⟩
        · exact Finset.mem_biUnion.mpr ⟨M, hMU, hvM⟩
        · exact Finset.mem_biUnion.mpr ⟨L, hLU, hvL⟩
        · exact Finset.mem_biUnion.mpr ⟨M, hMU, hvM⟩
      have hcard_u := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1] at hcard_u
      exact hcard_u
    have hRL : 1 ≤ (CT.bag L \ CT.bag M).card := by
      have hne := dirVerts_nonempty CT hLP.symm; rw [dirVerts_leaf CT hLP huniqL] at hne
      exact Finset.card_pos.mpr hne
    have hRM : 1 ≤ (CT.bag M \ CT.bag L).card := by
      have hne := dirVerts_nonempty CT hLP; rw [dirVerts_leaf CT hLP.symm huniqM] at hne
      exact Finset.card_pos.mpr hne
    rw [Delta, hbd_empty, Finset.sum_empty, sub_zero] at h5
    have hbagR : ((adhesion CT M L).card : ℝ) + ((CT.bag L \ CT.bag M).card : ℝ) +
        ((CT.bag M \ CT.bag L).card : ℝ) ≤ ((bagUnion CT U).card : ℝ) := by exact_mod_cast hbag_all
    have hRLR : (1 : ℝ) ≤ ((CT.bag L \ CT.bag M).card : ℝ) := by exact_mod_cast hRL
    have hRMR : (1 : ℝ) ≤ ((CT.bag M \ CT.bag L).card : ℝ) := by exact_mod_cast hRM
    linarith
  · -- `P ≠ M`, so `U' = (U.erase L).erase M` is nonempty (contains `P`!) and has boundary edges `(P, L)` and `(Q, M)`!
    let U1 := U.erase L
    let U' := U1.erase M
    have hQU' : Q ∈ U' := by
      have hQL : Q ≠ L := fun h => hLP_eq_M (huniqL M (h ▸ hMQ.symm)).symm
      exact Finset.mem_erase.mpr ⟨hMQ.ne.symm, Finset.mem_erase.mpr ⟨hQL, hQU⟩⟩
    have hPU' : P ∈ U' := Finset.mem_erase.mpr ⟨hLP_eq_M, Finset.mem_erase.mpr ⟨hLP.ne.symm, hPU⟩⟩
    have hU'_ne : U'.Nonempty := ⟨P, hPU'⟩
    have hU1_conv : TreeConn CT.isTree U1 := witnessRegion_treeConn CT hLP huniqL hxL hyL
    have hU'_conv : TreeConn CT.isTree U' := by
      intro u hu v hv w hw
      rw [Finset.mem_erase] at hu hv ⊢
      refine ⟨?_, hU1_conv u hu.2 v hv.2 w hw⟩
      intro hwM; subst w
      have hsplit := treePath_eq_append CT.isTree hw
      have hnd := (treePath_isPath CT.isTree u v).support_nodup
      obtain ⟨R1, hMR1, _, h1⟩ := walk_cases_ne (treePath CT.isTree u M).reverse (Ne.symm hu.1)
      obtain ⟨R2, hMR2, _, h2⟩ := walk_cases_ne (treePath CT.isTree M v) (Ne.symm hv.1)
      have hR1 : R1 = Q := huniqM R1 hMR1
      have hR2 : R2 = Q := huniqM R2 hMR2
      subst R1; subst R2
      rw [hsplit, Walk.support_append, List.nodup_append] at hnd
      have hQ1 : Q ∈ (treePath CT.isTree u M).support := by
        have : Q ∈ (treePath CT.isTree u M).reverse.support := by rw [h1]; simp
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hQ2 : Q ∈ (treePath CT.isTree M v).support.tail := by
        rw [h2, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
      exact hnd.2.2 Q hQ1 Q hQ2 rfl
    have hbd_ge2 : 2 ≤ (boundaryEdges CT.T U').card := by
      have h1 : (P, L) ∈ boundaryEdges CT.T U' :=
        mem_boundaryEdges_iff.mpr ⟨hPU', fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl, hLP.symm⟩
      have h2 : (Q, M) ∈ boundaryEdges CT.T U' :=
        mem_boundaryEdges_iff.mpr ⟨hQU', Finset.notMem_erase M _, hMQ.symm⟩
      have hne : (P, L) ≠ (Q, M) := fun h => hLM (Prod.mk.inj h).2
      calc 2 = ({(P, L), (Q, M)} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ (boundaryEdges CT.T U').card := Finset.card_le_card (by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> assumption)
    have h0 := delta_nonneg CT (by linarith : 0 < t) hT hU'_ne hU'_conv hbd_ge2
    have hstep1 := delta_insert_leaf CT (by linarith : 0 < t) hU'_ne hU'_conv hMQ huniqM hQU' (Finset.notMem_erase M _)
    have hU1_eq : insert M U' = U1 := Finset.insert_erase (Finset.mem_erase.mpr ⟨hLM.symm, hMU⟩)
    rw [hU1_eq] at hstep1
    have hstep2 := delta_insert_leaf CT (by linarith : 0 < t) (witnessRegion_nonempty CT hLP hxL) hU1_conv
      hLP huniqL (Finset.mem_erase.mpr ⟨hLP.ne.symm, hPU⟩) (Finset.notMem_erase L _)
    have hU_eq : insert L U1 = U := Finset.insert_erase hLU
    rw [show witnessRegion CT L x y = U1 from rfl, hU_eq] at hstep2
    have hRL : (1 : ℝ) ≤ ((CT.bag L \ CT.bag P).card : ℝ) := by
      have hne := dirVerts_nonempty CT hLP.symm; rw [dirVerts_leaf CT hLP huniqL] at hne
      exact_mod_cast Finset.card_pos.mpr hne
    have hRM : (1 : ℝ) ≤ ((CT.bag M \ CT.bag Q).card : ℝ) := by
      have hne := dirVerts_nonempty CT hMQ.symm; rw [dirVerts_leaf CT hMQ huniqM] at hne
      exact_mod_cast Finset.card_pos.mpr hne
    linarith

/-- If `G` is non-complete and minimally `t`-tough (`t > 1`), then `CT.n ≥ 3`. -/
lemma three_le_n {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    (hnc : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) : 3 ≤ CT.n := by
  have h2 : 2 ≤ CT.n := by
    by_contra hlt
    have h1 : CT.n = 1 := by have := CT.hn; omega
    obtain ⟨a, b, hab, hnadj⟩ := hnc
    obtain ⟨ia, hia⟩ := CT.cover_vert a (Finset.mem_univ a)
    obtain ⟨ib, hib⟩ := CT.cover_vert b (Finset.mem_univ b)
    have heq : ia = ib := Fin.ext (by omega)
    exact hnadj (CT.bag_clique ia hia (heq ▸ hib) hab)
  by_contra hlt
  have heq2 : CT.n = 2 := by omega
  let L : Fin CT.n := ⟨0, by omega⟩
  let M : Fin CT.n := ⟨1, by omega⟩
  have hLM : L ≠ M := by intro h; have := congrArg Fin.val h; simp [L, M] at this
  have hconn := CT.isTree.1 L M
  obtain ⟨p⟩ := hconn
  have hadj : CT.T.Adj L M := by
    obtain ⟨Q, hLQ, _, _⟩ := walk_cases_ne p hLM
    have hQM : Q = M := by
      apply Fin.ext; have hQlt := Q.isLt; have hQL : Q ≠ L := hLQ.ne.symm
      have hQv : Q.val ≠ 0 := fun h => hQL (Fin.ext h)
      dsimp [M]; omega
    exact hQM ▸ hLQ
  have huniqL : ∀ R, CT.T.Adj L R → R = M := fun R hLR => by
    apply Fin.ext; have := R.isLt; have hRL : R.val ≠ 0 := fun h => hLR.ne.symm (Fin.ext h); dsimp [M]; omega
  have huniqM : ∀ R, CT.T.Adj M R → R = L := fun R hMR => by
    apply Fin.ext; have := R.isLt; have hRM : R.val ≠ 1 := fun h => hMR.ne.symm (Fin.ext h); dsimp [L]; omega
  have hdisj := leaf_separators_disjoint CT ht hT hMin hadj huniqL hadj.symm huniqM hLM
  have hcard := leaf_sep_ge_two_mul CT (by linarith) hT hadj
  have hne : (adhesion CT M L).Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < ((adhesion CT M L).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.mp hdisj hx (by simpa [adhesion, Finset.inter_comm] using hx)

/-- **Lemma 5 (Simultaneous Restoration).** Fix a leaf `L` (neighbor `P`), distinct `x, y ∈ B_L`,
and `U = U_L(x, y)`. If `Z ⊆ B_L` satisfies `occSubtree CT b \ {L} ⊆ U` for every `b ∈ Z`, then
`|Z| ≤ Δ(U) < t + 1`. -/
lemma simultaneous_restoration {t : ℝ} (ht : 1 < t) (hT : IsTough G t)
    (hMin : ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t)
    (hnc : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b)
    {P L : Fin CT.n} (hLP : CT.T.Adj L P) (huniqL : ∀ R, CT.T.Adj L R → R = P)
    {x y : V} (hx : x ∈ adhesion CT P L) (hy : y ∈ adhesion CT P L) (hxy_ne : x ≠ y)
    {Z : Finset V} (hZ_sub : Z ⊆ adhesion CT P L)
    (hZ_cov : ∀ b ∈ Z, (occSubtree CT b).erase L ⊆ witnessRegion CT L x y) :
    (Z.card : ℝ) ≤ Delta CT t (witnessRegion CT L x y) ∧
    Delta CT t (witnessRegion CT L x y) < t + 1 := by
  let U := witnessRegion CT L x y
  have hU_ne : U.Nonempty := witnessRegion_nonempty CT hLP hx
  have hU_conv := witnessRegion_treeConn CT hLP huniqL hx hy
  have hlt := delta_witnessRegion_lt CT ht hT hMin hLP huniqL hx hy hxy_ne
  refine ⟨?_, hlt⟩
  -- `(P, L)` is a boundary edge of `U`, AND there exists another leaf `M ≠ L` outside `U`!
  have hPU : P ∈ U := Finset.mem_erase.mpr
    ⟨hLP.ne.symm, Finset.mem_union_left _ (by simp [occSubtree, (Finset.mem_inter.mp hx).1])⟩
  have hPL_bd : (P, L) ∈ boundaryEdges CT.T U :=
    mem_boundaryEdges_iff.mpr ⟨hPU, Finset.notMem_erase L _, hLP.symm⟩
  have h3 := three_le_n CT ht hT hMin hnc
  obtain ⟨M, hML, Q, hMQ, huniqM⟩ := exists_leaf_ne CT (r := L) (by omega)
  have hM_not_U : M ∉ U := by
    intro hMU
    have hM_xy := (Finset.mem_erase.mp hMU).2
    have hdisj := leaf_separators_disjoint CT ht hT hMin hLP huniqL hMQ huniqM hML.symm
    rcases Finset.mem_union.mp hM_xy with hMx | hMy
    · have hxM : x ∈ CT.bag M := (Finset.mem_filter.mp hMx).2
      -- `x ∈ bag L` and `x ∈ bag M` with `L ≠ M` forces `x ∈ bag Q` by running intersection!
      have hQ_on : onPath CT.isTree M L Q := by
        obtain ⟨R, hMR, _, hp⟩ := walk_cases_ne (treePath CT.isTree M L) hML
        have hRQ := huniqM R hMR; subst R; unfold onPath; rw [hp]; simp
      have hxQ : x ∈ CT.bag Q := by
        have := CT.rip x M (by simp [hxM]) L (by simp [(Finset.mem_inter.mp hx).2]) Q hQ_on
        simpa using this
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_inter.mpr ⟨hxQ, hxM⟩)
    · have hyM : y ∈ CT.bag M := (Finset.mem_filter.mp hMy).2
      have hQ_on : onPath CT.isTree M L Q := by
        obtain ⟨R, hMR, _, hp⟩ := walk_cases_ne (treePath CT.isTree M L) hML
        have hRQ := huniqM R hMR; subst R; unfold onPath; rw [hp]; simp
      have hyQ : y ∈ CT.bag Q := by
        have := CT.rip y M (by simp [hyM]) L (by simp [(Finset.mem_inter.mp hy).2]) Q hQ_on
        simpa using this
      exact Finset.disjoint_left.mp hdisj hy (Finset.mem_inter.mpr ⟨hyQ, hyM⟩)
  obtain ⟨eM, ⟨heM_bd, hM_side⟩, _⟩ := existsUnique_boundary_of_not_mem CT.isTree hU_ne hU_conv hM_not_U
  have heM_ne : eM ≠ (P, L) := by
    intro heq; subst heq
    rw [side_leaf CT hLP huniqL, Finset.mem_singleton] at hM_side
    exact hML hM_side
  -- Pick optimizers `D_e` for every `e ∈ boundaryEdges CT.T U` (with `D_{(P,L)} = ∅`)!
  have hex : ∀ e ∈ boundaryEdges CT.T U, ∃ D ⊆ dirVerts CT e.1 e.2,
      t * (compCount G (dirVerts CT e.1 e.2 \ D) : ℝ) - (D.card : ℝ) = qDir CT t e.1 e.2 :=
    fun e _ => exists_opt_qDir CT t e.1 e.2
  choose Dopt hDsub hDopt using hex
  let D : (Fin CT.n × Fin CT.n) → Finset V := fun e =>
    if he : e ∈ boundaryEdges CT.T U then
      if e = (P, L) then ∅ else Dopt e he
    else ∅
  have hD_sub : ∀ e ∈ boundaryEdges CT.T U, D e ⊆ dirVerts CT e.1 e.2 := by
    intro e he; simp only [D, he, dite_true]; split_ifs
    · exact Finset.empty_subset _
    · exact hDsub e he
  have hD_opt : ∀ e ∈ boundaryEdges CT.T U,
      t * (compCount G (dirVerts CT e.1 e.2 \ D e) : ℝ) - ((D e).card : ℝ) = qDir CT t e.1 e.2 := by
    intro e he; simp only [D, he, dite_true]; split_ifs with heq
    · subst heq
      rw [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, sub_zero,
        qDir_leaf CT (by linarith : 0 < t) hLP huniqL]
      have hc1 : compCount G (dirVerts CT P L) = 1 :=
        compCount_eq_one_of_clique G (dirVerts_nonempty CT hLP.symm)
          ((CT.bag_clique L).subset (by rw [dirVerts_leaf CT hLP huniqL]; exact Finset.sdiff_subset))
      rw [hc1, Nat.cast_one, mul_one]
    · exact hDopt e he
  -- Delete `S = (bagUnion CT U \ Z) ∪ ⨆_{e ∈ ∂U} D e`!
  let S : Finset V := (bagUnion CT U \ Z) ∪ (boundaryEdges CT.T U).biUnion D
  have hZ_in_U : Z ⊆ bagUnion CT U := fun b hb =>
    Finset.mem_biUnion.mpr ⟨P, hPU, (Finset.mem_inter.mp (hZ_sub hb)).1⟩
  have hdisj_US : Disjoint (bagUnion CT U \ Z) ((boundaryEdges CT.T U).biUnion D) := by
    rw [Finset.disjoint_biUnion_right]
    intro e he
    exact Finset.disjoint_sdiff.mono Finset.sdiff_subset ((hD_sub e he).trans (dirVerts_subset_compl_bagUnion CT hU_conv he))
  have hS_card : S.card = (bagUnion CT U).card - Z.card +
      ∑ e ∈ boundaryEdges CT.T U, (D e).card := by
    rw [Finset.card_union_of_disjoint hdisj_US, Finset.card_sdiff_of_subset hZ_in_U, Finset.card_biUnion]
    intro e1 he1 e2 he2 hne
    exact (boundary_dirVerts_pairwiseDisjoint CT hU_ne hU_conv he1 he2 hne).mono
      (hD_sub e1 he1) (hD_sub e2 he2)
  -- Surviving set `Finset.univ \ S = (Z ∪ dirVerts P L) ⊔ ⨆_{e ∈ ∂U \ {(P, L)}} (dirVerts e \ D e)`!
  let B' := (boundaryEdges CT.T U).erase (P, L)
  have hcompl_S : Finset.univ \ S =
      (Z ∪ dirVerts CT P L) ∪ B'.biUnion (fun e => dirVerts CT e.1 e.2 \ D e) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, S, B', Finset.mem_erase, not_or]
    constructor
    · rintro ⟨hvU_Z, hnotD⟩
      by_cases hvU : v ∈ bagUnion CT U
      · left; left
        by_contra hvZ; exact hvU_Z ⟨hvU, hvZ⟩
      · have hmem : v ∈ Finset.univ \ bagUnion CT U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
        rw [bagUnion_compl_partition CT hU_ne hU_conv, Finset.mem_biUnion] at hmem
        obtain ⟨e, he, hve⟩ := hmem
        by_cases hePL : e = (P, L)
        · subst hePL; exact Or.inl (Or.inr hve)
        · exact Or.inr ⟨e, ⟨hePL, he⟩, hve, fun h => hnotD ⟨e, he, h⟩⟩
    · rintro ((hvZ | hvPL) | ⟨e, ⟨hePL, he⟩, hve, hvDe⟩)
      · refine ⟨fun h => h.2 hvZ, ?_⟩
        rintro ⟨e, he, hvDe⟩
        exact (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hU_conv he (hD_sub e he hvDe))).2 (hZ_in_U hvZ)
      · refine ⟨fun h => (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hU_conv hPL_bd hvPL)).2 h.1, ?_⟩
        rintro ⟨e, he, hvDe⟩
        by_cases hePL : e = (P, L)
        · subst hePL; simp [D, he] at hvDe
        · exact Finset.disjoint_left.mp
            (boundary_dirVerts_pairwiseDisjoint CT hU_ne hU_conv hPL_bd he (Ne.symm hePL))
            hvPL (hD_sub e he hvDe)
      · refine ⟨fun h => (Finset.mem_sdiff.mp (dirVerts_subset_compl_bagUnion CT hU_conv he hve)).2 h.1, ?_⟩
        rintro ⟨e', he', hvDe'⟩
        by_cases hee : e = e'
        · subst hee; exact hvDe hvDe'
        · exact Finset.disjoint_left.mp
            (boundary_dirVerts_pairwiseDisjoint CT hU_ne hU_conv he he' hee)
            hve (hD_sub e' he' hvDe')
  -- No vertex of `Z ∪ dirVerts CT P L` has any edge to `dirVerts CT e.1 e.2` for `e ∈ B'`!
  have hno_Z_B' : ∀ b ∈ Z ∪ dirVerts CT P L, ∀ e ∈ B', ∀ w ∈ dirVerts CT e.1 e.2, ¬ G.Adj b w := by
    intro b hb e he w hw hbw
    obtain ⟨hePL, he_bd⟩ := Finset.mem_erase.mp he
    rcases Finset.mem_union.mp hb with hbZ | hbPL
    · obtain ⟨i, hib, hiw⟩ := CT.cover_edge b (Finset.mem_univ _) w (Finset.mem_univ _) hbw
      have hiw' : i ∈ occSubtree CT w := by simp [occSubtree, hiw]
      have hi_side := (mem_dirVerts_iff_occSubtree_subset CT (mem_boundaryEdges_iff.mp he_bd).2.2 w).mp
        hw hiw'
      have hi_not_U := (Finset.mem_sdiff.mp (side_subset_compl_of_boundary CT.isTree hU_conv he_bd hi_side)).2
      have hi_L : i = L := by
        by_contra hiL
        exact hi_not_U (hZ_cov b hbZ (Finset.mem_erase.mpr ⟨hiL, by simp [occSubtree, hib]⟩))
      subst hi_L
      exact Finset.disjoint_left.mp
        (boundary_sides_pairwiseDisjoint CT.isTree hU_ne hU_conv hPL_bd he_bd (Ne.symm hePL))
        (right_mem_side CT.isTree hLP.symm) hi_side
    · exact no_edge_between_boundary_dirVerts CT hU_ne hU_conv hPL_bd he_bd (Ne.symm hePL) hbPL hw hbw
  -- Compute `numComponents G S = 1 + ∑_{e ∈ B'} c(X_e \ D_e) = ∑_{e ∈ ∂U} c(X_e \ D_e)`!
  have hZPL_clique : G.IsClique ((Z ∪ dirVerts CT P L : Finset V) : Set V) := by
    refine (CT.bag_clique L).subset ?_
    refine Finset.union_subset (fun b hb => (Finset.mem_inter.mp (hZ_sub hb)).2) ?_
    rw [dirVerts_leaf CT hLP huniqL]; exact Finset.sdiff_subset
  have hZPL_ne : (Z ∪ dirVerts CT P L).Nonempty :=
    (dirVerts_nonempty CT hLP.symm).mono Finset.subset_union_right
  have hcomp_S : numComponents G (S : Set V) =
      ∑ e ∈ boundaryEdges CT.T U, compCount G (dirVerts CT e.1 e.2 \ D e) := by
    rw [numComponents_eq_compCount_sdiff, hcompl_S]
    have hdisj_left : Disjoint (Z ∪ dirVerts CT P L)
        (B'.biUnion fun e => dirVerts CT e.1 e.2 \ D e) := by
      rw [Finset.disjoint_biUnion_right]
      intro e he
      obtain ⟨hePL, he_bd⟩ := Finset.mem_erase.mp he
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Finset.disjoint_sdiff.mono hZ_in_U (Finset.sdiff_subset.trans (dirVerts_subset_compl_bagUnion CT hU_conv he_bd))
      · exact (boundary_dirVerts_pairwiseDisjoint CT hU_ne hU_conv hPL_bd he_bd (Ne.symm hePL)).mono_right
          Finset.sdiff_subset
    rw [compCount_union_of_no_edges G hdisj_left (fun a ha b hb => by
      obtain ⟨e, he, hbe⟩ := Finset.mem_biUnion.mp hb
      exact hno_Z_B' a ha e he b (Finset.sdiff_subset hbe))]
    rw [compCount_eq_one_of_clique G hZPL_ne hZPL_clique]
    rw [compCount_biUnion_of_no_edges G B' _
      (fun e1 he1 e2 he2 hne => (boundary_dirVerts_pairwiseDisjoint CT hU_ne hU_conv
        (Finset.mem_of_mem_erase he1) (Finset.mem_of_mem_erase he2) hne).mono
        Finset.sdiff_subset Finset.sdiff_subset)
      (fun e1 he1 e2 he2 hne u hu w hw => no_edge_between_boundary_dirVerts CT hU_ne hU_conv
        (Finset.mem_of_mem_erase he1) (Finset.mem_of_mem_erase he2) hne
        (Finset.sdiff_subset hu) (Finset.sdiff_subset hw))]
    have hPL_c1 : compCount G (dirVerts CT P L \ D (P, L)) = 1 := by
      simp only [D, hPL_bd, dite_true, ite_true, Finset.sdiff_empty]
      exact compCount_eq_one_of_clique G (dirVerts_nonempty CT hLP.symm)
        ((CT.bag_clique L).subset (by rw [dirVerts_leaf CT hLP huniqL]; exact Finset.sdiff_subset))
    rw [← hPL_c1]
    have hadd := Finset.add_sum_erase (boundaryEdges CT.T U)
      (fun e => compCount G (dirVerts CT e.1 e.2 \ D e)) hPL_bd
    dsimp only at hadd
    dsimp only [B']
    exact hadd
  have hc_ge2 : 1 < numComponents G (S : Set V) := by
    rw [hcomp_S]
    have h1 := opt_compCount_pos CT (by linarith : 0 < t) (mem_boundaryEdges_iff.mp hPL_bd).2.2
      (hD_sub (P, L) hPL_bd) (hD_opt (P, L) hPL_bd)
    dsimp only at h1
    have h2 := opt_compCount_pos CT (by linarith : 0 < t) (mem_boundaryEdges_iff.mp heM_bd).2.2
      (hD_sub eM heM_bd) (hD_opt eM heM_bd)
    have hsum2 : compCount G (dirVerts CT P L \ D (P, L)) +
        compCount G (dirVerts CT eM.1 eM.2 \ D eM) ≤
        ∑ e ∈ boundaryEdges CT.T U, compCount G (dirVerts CT e.1 e.2 \ D e) := by
      have hpair : ({(P, L), eM} : Finset _) ⊆ boundaryEdges CT.T U := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      calc compCount G (dirVerts CT P L \ D (P, L)) + compCount G (dirVerts CT eM.1 eM.2 \ D eM)
          = ∑ e ∈ ({(P, L), eM} : Finset _), compCount G (dirVerts CT e.1 e.2 \ D e) := by
              rw [Finset.sum_pair heM_ne.symm]
        _ ≤ _ := Finset.sum_le_sum_of_subset hpair
    omega
  have hT_S := hT (S : Set V) hc_ge2
  rw [Set.ncard_coe_finset, hS_card, hcomp_S,
    Nat.cast_add, Nat.cast_sub (Finset.card_le_card hZ_in_U), Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum] at hT_S
  have hqsum : ∑ e ∈ boundaryEdges CT.T U, qDir CT t e.1 e.2 =
      ∑ e ∈ boundaryEdges CT.T U, (t * (compCount G (dirVerts CT e.1 e.2 \ D e) : ℝ) - ((D e).card : ℝ)) :=
    Finset.sum_congr rfl fun e he => (hD_opt e he).symm
  rw [Delta, hqsum, Finset.sum_sub_distrib]
  linarith

end Accounting

end PresencisProofs.Arxiv260305100
