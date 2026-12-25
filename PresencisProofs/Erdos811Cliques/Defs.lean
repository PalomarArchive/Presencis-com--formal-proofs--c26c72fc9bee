module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 811 (Axenovich–Clemen Cliques Conjecture): Core Definitions & Lexicographic Power

Defines the verbatim `SimpleGraph.IsRainbow`, `Erdos811.IsBalanced`, and
`Erdos811.HasRainbowProperty`, together with a clean symmetric-coloring interface and
the Axenovich–Clemen lexicographic power reduction (`no_rainbow_property_of_base`):
a single balanced `q.choose 2`-coloring of `K_N` (`N ≥ 2`, `N ≡ 1 [MOD q.choose 2]`) with no
rainbow `K_q` yields balanced colorings of `K_{N^k}` with no rainbow `K_q` for all `k ≥ 1`,
refuting `HasRainbowProperty (⊤ : SimpleGraph (Fin q))`.
-/

namespace SimpleGraph

/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

end SimpleGraph

open Filter SimpleGraph

namespace Erdos811

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`. -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

/-! ## Edge count of `⊤ : SimpleGraph (Fin q)` -/

lemma top_edgeSet_ncard (q : ℕ) :
    ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard = q.choose 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have h1 : (⊤ : SimpleGraph (Fin q)).edgeSet.toFinset = (⊤ : SimpleGraph (Fin q)).edgeFinset := by
    ext e
    simp
  rw [h1]
  have hcard : 2 * (⊤ : SimpleGraph (Fin q)).edgeFinset.card = q * (q - 1) := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin q))
    rw [← hsum]
    have hdeg : ∀ v : Fin q, (⊤ : SimpleGraph (Fin q)).degree v = q - 1 := by
      intro v
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      have hnv : (⊤ : SimpleGraph (Fin q)).neighborSet v = {u | u ≠ v} := by
        ext u; simp [ne_comm]
      have hcard' : ((⊤ : SimpleGraph (Fin q)).neighborSet v).toFinset = Finset.univ.erase v := by
        ext u; simp [hnv]
      rw [hcard', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    simp [hdeg]
  have hch : 2 * q.choose 2 = q * (q - 1) := Nat.choose_two_right q ▸ by
    have heven : Even (q * (q - 1)) := Nat.even_mul_pred_self q
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  omega

/-! ## Symmetric coloring interface on an arbitrary finite type `V` -/

/-- A symmetric `m`-coloring of `K_V`, represented as a function `V → V → Fin m`
satisfying `col u v = col v u` for `u ≠ v`. -/
structure SymColoring (V : Type*) [Fintype V] (m : ℕ) where
  col : V → V → Fin m
  symm : ∀ u v, u ≠ v → col u v = col v u

namespace SymColoring

variable {V : Type*} [Fintype V] {m : ℕ}

/-- Every vertex sees exactly `d` neighbors of each color. -/
def IsRegular [DecidableEq V] (C : SymColoring V m) (d : ℕ) : Prop :=
  ∀ (i : Fin m) (v : V), (Finset.univ.filter fun u => u ≠ v ∧ C.col v u = i).card = d

/-- No `q`-element subset of `V` has all pairwise edge colors distinct. -/
def NoRainbowClique (C : SymColoring V m) (q : ℕ) : Prop :=
  ∀ (S : Finset V), S.card = q →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ c ≠ d ∧ s(a, b) ≠ s(c, d) ∧ C.col a b = C.col c d

/-- Convert a `SymColoring (Fin n) m` into a `TopEdgeLabeling (Fin n) (Fin m)`. -/
def toTopEdgeLabeling {n : ℕ} (C : SymColoring (Fin n) m) :
    TopEdgeLabeling (Fin n) (Fin m) :=
  EdgeLabeling.mk (fun u v _ => C.col u v) (fun u v h => (C.symm u v h).symm)

lemma toTopEdgeLabeling_get {n : ℕ} (C : SymColoring (Fin n) m) (u v : Fin n) (h : u ≠ v) :
    EdgeLabeling.get C.toTopEdgeLabeling u v h = C.col u v :=
  EdgeLabeling.get_mk (fun u v _ => C.col u v) (fun u v h => (C.symm u v h).symm) u v h

lemma isBalanced_toTopEdgeLabeling {n : ℕ} (C : SymColoring (Fin n) m)
    (hreg : C.IsRegular ((n - 1) / m)) :
    IsBalanced C.toTopEdgeLabeling := by
  intro i v
  rw [Set.ncard_eq_toFinset_card']
  have hset : ((C.toTopEdgeLabeling.labelGraph i).neighborSet v).toFinset =
      Finset.univ.filter (fun u => u ≠ v ∧ C.col v u = i) := by
    ext u
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [TopEdgeLabeling.labelGraph_adj]
    constructor
    · rintro ⟨hvu, hcol⟩
      rw [C.toTopEdgeLabeling_get v u hvu] at hcol
      exact ⟨hvu.symm, hcol⟩
    · rintro ⟨huv, hcol⟩
      refine ⟨huv.symm, ?_⟩
      rw [C.toTopEdgeLabeling_get v u huv.symm]
      exact hcol
  rw [hset]
  exact hreg i v

lemma noRainbow_toTopEdgeLabeling {n q : ℕ} (C : SymColoring (Fin n) m)
    (hno : C.NoRainbowClique q) :
    ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C.toTopEdgeLabeling := by
  intro f hrb
  let S : Finset (Fin n) := Finset.univ.image f.toHom
  have hcard : S.card = q := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne_e, hcol⟩ := hno S hcard
  rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨ic, _, rfl⟩
  rcases Finset.mem_image.mp hd with ⟨id', _, rfl⟩
  have hiab : ia ≠ ib := fun h => hab (congrArg f.toHom h)
  have hicd : ic ≠ id' := fun h => hcd (congrArg f.toHom h)
  let e1 : (⊤ : SimpleGraph (Fin q)).edgeSet := ⟨s(ia, ib), by simpa using hiab⟩
  let e2 : (⊤ : SimpleGraph (Fin q)).edgeSet := ⟨s(ic, id'), by simpa using hicd⟩
  have hpull1 : EdgeLabeling.pullback C.toTopEdgeLabeling f.toHom e1 = C.col (f.toHom ia) (f.toHom ib) := by
    rw [EdgeLabeling.pullback_apply]
    have hmap : f.toHom.mapEdgeSet e1 = ⟨s(f.toHom ia, f.toHom ib), by simpa using hab⟩ := rfl
    rw [hmap, ← EdgeLabeling.get_eq C.toTopEdgeLabeling (f.toHom ia) (f.toHom ib) hab,
      C.toTopEdgeLabeling_get]
  have hpull2 : EdgeLabeling.pullback C.toTopEdgeLabeling f.toHom e2 = C.col (f.toHom ic) (f.toHom id') := by
    rw [EdgeLabeling.pullback_apply]
    have hmap : f.toHom.mapEdgeSet e2 = ⟨s(f.toHom ic, f.toHom id'), by simpa using hcd⟩ := rfl
    rw [hmap, ← EdgeLabeling.get_eq C.toTopEdgeLabeling (f.toHom ic) (f.toHom id') hcd,
      C.toTopEdgeLabeling_get]
  have hpull : EdgeLabeling.pullback C.toTopEdgeLabeling f.toHom e1 =
      EdgeLabeling.pullback C.toTopEdgeLabeling f.toHom e2 := by
    rw [hpull1, hpull2, hcol]
  have heq := hrb hpull
  have hs : s(ia, ib) = s(ic, id') := congrArg Subtype.val heq
  apply hne_e
  rw [Sym2.eq_iff] at hs ⊢
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

/-- Transport a `SymColoring` along an equivalence `e : W ≃ V`. -/
def reindex {W : Type*} [Fintype W] (C : SymColoring V m) (e : W ≃ V) : SymColoring W m where
  col u v := C.col (e u) (e v)
  symm u v h := C.symm (e u) (e v) (fun h' => h (e.injective h'))

lemma isRegular_reindex {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (C : SymColoring V m) (e : W ≃ V) {d : ℕ}
    (hreg : C.IsRegular d) : (C.reindex e).IsRegular d := by
  intro i w
  have hbij : (Finset.univ.filter fun u : W => u ≠ w ∧ C.col (e w) (e u) = i).card =
      (Finset.univ.filter fun u : V => u ≠ e w ∧ C.col (e w) u = i).card := by
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨fun h => hu.1 (e.injective h), hu.2⟩
    · intro u₁ _ u₂ _ h
      exact e.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact ⟨fun h => hv.1 (by rw [← e.apply_symm_apply v, h]), hv.2⟩
  change (Finset.univ.filter fun u : W => u ≠ w ∧ C.col (e w) (e u) = i).card = d
  rw [hbij]
  exact hreg i (e w)

lemma noRainbowClique_reindex {W : Type*} [Fintype W] [DecidableEq V]
    (C : SymColoring V m) (e : W ≃ V) {q : ℕ}
    (hno : C.NoRainbowClique q) : (C.reindex e).NoRainbowClique q := by
  intro S hS
  have hcard : (S.image e).card = q := by
    rw [Finset.card_image_of_injective _ e.injective, hS]
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hcol⟩ := hno (S.image e) hcard
  rcases Finset.mem_image.mp ha with ⟨wa, hwa, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨wb, hwb, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨wc, hwc, rfl⟩
  rcases Finset.mem_image.mp hd with ⟨wd, hwd, rfl⟩
  refine ⟨wa, hwa, wb, hwb, wc, hwc, wd, hwd,
    fun h => hab (congrArg e h), fun h => hcd (congrArg e h), ?_, hcol⟩
  intro h
  apply hne
  rw [Sym2.eq_iff] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-! ## Lexicographic product of two symmetric colorings -/

/-- Lexicographic product `C₁ ⊠ C₂` on `V × W`: edges between distinct `V`-fibers take their
color from `C₁`, and edges within a `V`-fiber take their color from `C₂`. -/
def lexProd {W : Type*} [Fintype W] [DecidableEq V]
    (C₁ : SymColoring V m) (C₂ : SymColoring W m) : SymColoring (V × W) m where
  col p q := if p.1 = q.1 then C₂.col p.2 q.2 else C₁.col p.1 q.1
  symm p q h := by
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      rw [if_pos h1, if_pos h1.symm]
      exact C₂.symm p.2 q.2 h2
    · have h1' : q.1 ≠ p.1 := Ne.symm h1
      rw [if_neg h1, if_neg h1']
      exact C₁.symm p.1 q.1 h1

lemma isRegular_lexProd {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (C₁ : SymColoring V m) (C₂ : SymColoring W m) {d₁ d₂ : ℕ}
    (h1 : C₁.IsRegular d₁) (h2 : C₂.IsRegular d₂) :
    (C₁.lexProd C₂).IsRegular (d₁ * Fintype.card W + d₂) := by
  intro i ⟨v, w⟩
  let A := Finset.univ.filter (fun p : V × W => p ≠ (v, w) ∧ (C₁.lexProd C₂).col (v, w) p = i)
  let A₁ := A.filter (fun p => p.1 ≠ v)
  let A₂ := A.filter (fun p => p.1 = v)
  have hpart : A.card = A₁.card + A₂.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_filter]; intro p _ hne heq; exact hne heq
  change A.card = d₁ * Fintype.card W + d₂
  rw [hpart]
  have hA1 : A₁.card = d₁ * Fintype.card W := by
    have hprod : A₁ = (Finset.univ.filter fun u : V => u ≠ v ∧ C₁.col v u = i) ×ˢ (Finset.univ : Finset W) := by
      ext ⟨u, y⟩
      simp only [A₁, A, lexProd, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hcol⟩, huv⟩
        have hv : ¬ v = u := Ne.symm huv
        rw [if_neg hv] at hcol
        exact ⟨huv, hcol⟩
      · rintro ⟨huv, hcol⟩
        have hv : ¬ v = u := Ne.symm huv
        refine ⟨⟨fun h => huv h.1, ?_⟩, huv⟩
        rw [if_neg hv]
        exact hcol
    rw [hprod, Finset.card_product, h1 i v, Finset.card_univ]
  have hA2 : A₂.card = d₂ := by
    have hbij : A₂.card = (Finset.univ.filter fun y : W => y ≠ w ∧ C₂.col w y = i).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · rintro ⟨u, y⟩ hp
        simp only [A₂, A, lexProd, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Prod.mk.injEq] at hp ⊢
        rcases hp with ⟨⟨hne, hcol⟩, rfl⟩
        rw [if_pos rfl] at hcol
        exact ⟨fun hy => hne ⟨rfl, hy⟩, hcol⟩
      · rintro ⟨u₁, y₁⟩ hp₁ ⟨u₂, y₂⟩ hp₂ hy
        simp only [A₂, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) hy
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(v, y), ?_, rfl⟩
        simp only [A₂, A, lexProd, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Prod.mk.injEq, ↓reduceIte]
        exact ⟨⟨hy.1, hy.2⟩, trivial⟩
    rw [hbij]
    exact h2 i w
  rw [hA1, hA2]

lemma noRainbowClique_lexProd {W : Type*} [Fintype W] [DecidableEq V]
    (C₁ : SymColoring V m) (C₂ : SymColoring W m) {q : ℕ}
    (h1 : C₁.NoRainbowClique q) (h2 : C₂.NoRainbowClique q) :
    (C₁.lexProd C₂).NoRainbowClique q := by
  intro S hS
  classical
  by_cases h_inj : Set.InjOn Prod.fst (S : Set (V × W))
  · have hcard : (S.image Prod.fst).card = q := by
      rw [Finset.card_image_of_injOn h_inj, hS]
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, h12, h34, hne_e, hcol⟩ := h1 (S.image Prod.fst) hcard
    rcases Finset.mem_image.mp hv₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hv₃ with ⟨p₃, hp₃, rfl⟩
    rcases Finset.mem_image.mp hv₄ with ⟨p₄, hp₄, rfl⟩
    refine ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄,
      fun h => h12 (congrArg Prod.fst h), fun h => h34 (congrArg Prod.fst h), ?_, ?_⟩
    · intro h
      apply hne_e
      rw [Sym2.eq_iff] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · simp only [lexProd, h12, h34, ↓reduceIte]
      exact hcol
  · rw [Set.InjOn] at h_inj
    push Not at h_inj
    obtain ⟨p₁, hp₁, p₂, hp₂, heq1, hne12⟩ := h_inj
    by_cases h_all : ∀ p ∈ S, p.1 = p₁.1
    · have h_inj2 : Set.InjOn Prod.snd (S : Set (V × W)) := by
        intro x hx y hy hxy
        exact Prod.ext ((h_all x hx).trans (h_all y hy).symm) hxy
      have hcard : (S.image Prod.snd).card = q := by
        rw [Finset.card_image_of_injOn h_inj2, hS]
      obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, w₄, hw₄, h12, h34, hne_e, hcol⟩ := h2 (S.image Prod.snd) hcard
      rcases Finset.mem_image.mp hw₁ with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨q₂, hq₂, rfl⟩
      rcases Finset.mem_image.mp hw₃ with ⟨q₃, hq₃, rfl⟩
      rcases Finset.mem_image.mp hw₄ with ⟨q₄, hq₄, rfl⟩
      refine ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, q₄, hq₄,
        fun h => h12 (congrArg Prod.snd h), fun h => h34 (congrArg Prod.snd h), ?_, ?_⟩
      · intro h
        apply hne_e
        rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · have hq12 : q₁.1 = q₂.1 := (h_all q₁ hq₁).trans (h_all q₂ hq₂).symm
        have hq34 : q₃.1 = q₄.1 := (h_all q₃ hq₃).trans (h_all q₄ hq₄).symm
        simp only [lexProd, hq12, hq34, ↓reduceIte]
        exact hcol
    · push Not at h_all
      obtain ⟨p₃, hp₃, hne3⟩ := h_all
      have h13 : p₁.1 ≠ p₃.1 := Ne.symm hne3
      have h23 : p₂.1 ≠ p₃.1 := by rw [← heq1]; exact h13
      refine ⟨p₁, hp₁, p₃, hp₃, p₂, hp₂, p₃, hp₃,
        fun h => h13 (congrArg Prod.fst h), fun h => h23 (congrArg Prod.fst h), ?_, ?_⟩
      · intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h12, _⟩ | ⟨h13', _⟩
        · exact hne12 h12
        · exact h13 (congrArg Prod.fst h13')
      · simp only [lexProd, h23, ↓reduceIte, heq1]

end SymColoring

/-! ## Iterated lexicographic powers and the master reduction theorem -/

lemma exists_lex_power {N m q : ℕ} (hN : 1 ≤ N) (hmod : N ≡ 1 [MOD m])
    (hm : 0 < m)
    (C : SymColoring (Fin N) m)
    (hreg : C.IsRegular ((N - 1) / m))
    (hno : C.NoRainbowClique q) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ Ck : SymColoring (Fin (N ^ k)) m,
        Ck.IsRegular ((N ^ k - 1) / m) ∧ Ck.NoRainbowClique q := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨C.reindex (finCongr (pow_one N)), ?_, ?_⟩
      · simpa only [zero_add, pow_one] using C.isRegular_reindex (finCongr (pow_one N)) hreg
      · exact C.noRainbowClique_reindex (finCongr (pow_one N)) hno
    | succ k' =>
      obtain ⟨Ck, hregk, hnok⟩ := ih (Nat.succ_le_succ (Nat.zero_le k'))
      have heq : N ^ (k' + 2) = N * N ^ (k' + 1) := by ring
      let e : Fin (N ^ (k' + 2)) ≃ Fin N × Fin (N ^ (k' + 1)) :=
        (finCongr heq).trans finProdFinEquiv.symm
      let P := (C.lexProd Ck).reindex e
      refine ⟨P, ?_, ?_⟩
      · have hP := (C.lexProd Ck).isRegular_reindex e (C.isRegular_lexProd Ck hreg hregk)
        simp only [Fintype.card_fin] at hP
        have hdvd1 : m ∣ (N - 1) := (Nat.modEq_iff_dvd' hN).mp hmod.symm
        have hNk_pos : 1 ≤ N ^ (k' + 1) := Nat.one_le_pow _ _ hN
        have hmodk : N ^ (k' + 1) ≡ 1 [MOD m] := by
          simpa using hmod.pow (k' + 1)
        have hdvd2 : m ∣ (N ^ (k' + 1) - 1) := (Nat.modEq_iff_dvd' hNk_pos).mp hmodk.symm
        have hmul : m * ((N - 1) / m * N ^ (k' + 1) + (N ^ (k' + 1) - 1) / m) =
            N ^ (k' + 2) - 1 := by
          rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' hdvd1, Nat.mul_div_cancel' hdvd2]
          have h1 : (N - 1) * N ^ (k' + 1) + N ^ (k' + 1) = N * N ^ (k' + 1) := by
            cases N with
            | zero => omega
            | succ N' => simp [add_mul, one_mul, add_comm]
          have h2 : N ^ (k' + 2) = N * N ^ (k' + 1) := heq
          omega
        have hdiv : (N - 1) / m * N ^ (k' + 1) + (N ^ (k' + 1) - 1) / m =
            (N ^ (k' + 2) - 1) / m := by
          rw [← hmul, Nat.mul_div_cancel_left _ hm]
        rw [hdiv] at hP
        exact hP
      · exact (C.lexProd Ck).noRainbowClique_reindex e (C.noRainbowClique_lexProd Ck hno hnok)

/-- **Master Reduction (Axenovich–Clemen Lemma 2.2).**
To refute `HasRainbowProperty (⊤ : SimpleGraph (Fin q))` (for `q ≥ 2`), it suffices to exhibit
a single finite type `V` with `|V| ≥ 2`, `|V| ≡ 1 [MOD q.choose 2]`, and a balanced symmetric
`q.choose 2`-coloring of `K_V` containing no rainbow `K_q`. -/
theorem no_rainbow_property_of_base {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (hq : 2 ≤ q)
    (hV2 : 2 ≤ Fintype.card V)
    (hmod : Fintype.card V ≡ 1 [MOD q.choose 2])
    (C : SymColoring V (q.choose 2))
    (hreg : C.IsRegular ((Fintype.card V - 1) / q.choose 2))
    (hno : C.NoRainbowClique q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  intro hRP
  rw [HasRainbowProperty, Filter.eventually_atTop] at hRP
  obtain ⟨M, hM⟩ := hRP
  let N := Fintype.card V
  let m := q.choose 2
  have hm_pos : 0 < m := Nat.choose_pos hq
  have hncard : ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard = m := top_edgeSet_ncard q
  let eV : Fin N ≃ V := (Fintype.equivFin V).symm
  let C0 : SymColoring (Fin N) m := C.reindex eV
  have hreg0 : C0.IsRegular ((N - 1) / m) := C.isRegular_reindex eV hreg
  have hno0 : C0.NoRainbowClique q := C.noRainbowClique_reindex eV hno
  let k := M + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le M)
  have hNk_ge : M ≤ N ^ k := le_of_lt <|
    calc M < 2 ^ M := Nat.lt_two_pow_self
      _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ M)
      _ ≤ N ^ (M + 1) := Nat.pow_le_pow_left hV2 (M + 1)
  obtain ⟨Ck, hregk, hnok⟩ := exists_lex_power (by omega : 1 ≤ N) hmod hm_pos C0 hreg0 hno0 k hk1
  have hmodk : N ^ k ≡ 1 [MOD ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard] := by
    rw [hncard]
    simpa using hmod.pow k
  let Ck' : SymColoring (Fin (N ^ k)) ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard :=
    { col := fun u v => (Ck.col u v).cast hncard.symm
      symm := fun u v h => by simp [Ck.symm u v h] }
  have hregk' : Ck'.IsRegular ((N ^ k - 1) / ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard) := by
    intro i v
    have hfilt : (Finset.univ.filter fun u => u ≠ v ∧ Ck'.col v u = i) =
        (Finset.univ.filter fun u => u ≠ v ∧ Ck.col v u = i.cast hncard) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ck']
      constructor
      · rintro ⟨hne, h⟩; exact ⟨hne, by ext; simpa using congrArg Fin.val h⟩
      · rintro ⟨hne, h⟩; exact ⟨hne, by ext; simpa using congrArg Fin.val h⟩
    rw [hfilt]
    exact (hregk (i.cast hncard) v).trans (congrArg ((N ^ k - 1) / ·) hncard.symm)
  have hnok' : Ck'.NoRainbowClique q := by
    intro S hS
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hcol⟩ := hnok S hS
    exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, by simp [Ck', hcol]⟩
  obtain ⟨f, hrb⟩ := hM (N ^ k) hNk_ge hmodk Ck'.toTopEdgeLabeling
    (Ck'.isBalanced_toTopEdgeLabeling hregk')
  exact Ck'.noRainbow_toTopEdgeLabeling hnok' f hrb

end Erdos811
