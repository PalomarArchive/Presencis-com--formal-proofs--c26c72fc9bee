module

public import Mathlib

@[expose] public section

/-!
# Disproof of DeVos's Rainbow-Cycle Tournament Conjecture

Constructs an explicit `6`-vertex, `4`-colour tournament `(G, col)` on `Fin 6` with arcs:
`(0, 1, 2), (0, 2, 0), (0, 3, 2), (1, 2, 3), (1, 3, 0), (2, 3, 1), (2, 4, 3), (3, 4, 2),`
`(3, 5, 1), (4, 0, 0), (4, 1, 2), (4, 5, 3), (5, 0, 1), (5, 1, 0), (5, 2, 2)`.

We prove:
1. `G.IsTournament` (pure-kernel `decide`);
2. `(G, col)` has no rainbow directed cycle of any length `n + 3`:
   - `n = 0` (`3`-cycles) and `n = 1` (`4`-cycles) are ruled out by pure-kernel `decide`;
   - `n ≥ 2` (`(n + 3)`-cycles with `n + 3 ≥ 5`) are impossible by pigeonhole into `Fin 4`
     (`Fintype.card_le_of_injective`);
3. No vertex `v : Fin 6` reaches `v - 1` along any monochromatic directed path, certified by an
   explicit closed reachability bitmask `reach : Fin 6 → Fin 4 → Nat`.

Hence `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` is false.
Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Digraph

variable {V : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

namespace DevosRainbowCycle

/-- Boolean adjacency predicate of the `6`-vertex counterexample tournament. -/
def adj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 0, 2 | 0, 3 => true
  | 1, 2 | 1, 3 => true
  | 2, 3 | 2, 4 => true
  | 3, 4 | 3, 5 => true
  | 4, 0 | 4, 1 | 4, 5 => true
  | 5, 0 | 5, 1 | 5, 2 => true
  | _, _ => false

/-- The `6`-vertex witness tournament. -/
def G : Digraph (Fin 6) where
  Adj a b := adj a b = true

instance : DecidableRel G.Adj :=
  fun a b => inferInstanceAs (Decidable (adj a b = true))

/-- Symmetric `4`-colour arc colouring of `G`. -/
def col : Fin 6 → Fin 6 → Fin 4
  | 0, 1 | 1, 0 => 2
  | 0, 2 | 2, 0 => 0
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 0
  | 2, 3 | 3, 2 => 1
  | 2, 4 | 4, 2 => 3
  | 3, 4 | 4, 3 => 2
  | 3, 5 | 5, 3 => 1
  | 4, 0 | 0, 4 => 0
  | 4, 1 | 1, 4 => 2
  | 4, 5 | 5, 4 => 3
  | 5, 0 | 0, 5 => 1
  | 5, 1 | 1, 5 => 0
  | 5, 2 | 2, 5 => 2
  | _, _ => 0

/-- Bit `w` of `reach v i` certifies a closed superset of vertices reachable from `v`
along arcs of colour `i`; for every `v` and `i`, bit `(v - 1)` is `0`. -/
def reach : Fin 6 → Fin 4 → Nat :=
  ![![5, 1, 27, 1], ![10, 2, 2, 54], ![4, 45, 4, 52],
    ![8, 41, 26, 8], ![21, 16, 18, 48], ![42, 33, 36, 32]]

theorem isTournament : G.IsTournament := by
  refine ⟨?_, ?_⟩ <;> unfold G <;> decide

private theorem no_rainbow_3cycle (a b c : Fin 6)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a)
    (e1 : adj a b = true) (e2 : adj b c = true) (e3 : adj c a = true)
    (c1 : col a b ≠ col b c) (c2 : col b c ≠ col c a) (c3 : col c a ≠ col a b) : False := by
  have hall : ∀ x y z : Fin 6,
      (adj x y && adj y z && adj z x &&
       x != y && y != z && z != x &&
       col x y != col y z && col y z != col z x && col z x != col x y) = false := by decide
  have h := hall a b c
  simp [e1, e2, e3, bne_iff_ne, h1, h2, h3, c1, c2, c3] at h

private theorem no_rainbow_4cycle (a b c d : Fin 6)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (e1 : adj a b = true) (e2 : adj b c = true) (e3 : adj c d = true) (e4 : adj d a = true)
    (c1 : col a b ≠ col b c) (c2 : col a b ≠ col c d) (c3 : col a b ≠ col d a)
    (c4 : col b c ≠ col c d) (c5 : col b c ≠ col d a) (c6 : col c d ≠ col d a) : False := by
  have hall : ∀ x y z w : Fin 6,
      (adj x y && adj y z && adj z w && adj w x &&
       x != y && x != z && x != w && y != z && y != w && z != w &&
       col x y != col y z && col x y != col z w && col x y != col w x &&
       col y z != col z w && col y z != col w x && col z w != col w x) = false := by decide
  have h := hall a b c d
  simp [e1, e2, e3, e4, bne_iff_ne, h1, h2, h3, h4, h5, h6, c1, c2, c3, c4, c5, c6] at h

theorem no_rainbow_cycle :
    ¬ ∃ (n : ℕ) (p : Fin (n + 3) → Fin 6), Function.Injective p ∧
      (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ col (p i) (p (i + 1)) := by
  rintro ⟨n, p, hp, hadj, hcol⟩
  match n with
  | 0 =>
    exact no_rainbow_3cycle (p 0) (p 1) (p 2)
      (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
      (hadj 0) (hadj 1) (hadj 2)
      (hcol.ne (by decide)) (hcol.ne (by decide)) (hcol.ne (by decide))
  | 1 =>
    exact no_rainbow_4cycle (p 0) (p 1) (p 2) (p 3)
      (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
      (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
      (hadj 0) (hadj 1) (hadj 2) (hadj 3)
      (hcol.ne (by decide)) (hcol.ne (by decide)) (hcol.ne (by decide))
      (hcol.ne (by decide)) (hcol.ne (by decide)) (hcol.ne (by decide))
  | n + 2 =>
    have hle := Fintype.card_le_of_injective _ hcol
    simp only [Fintype.card_fin] at hle
    omega

theorem not_monoReachable_pred (v : Fin 6) : ¬ MonoReachable G col v (v - 1) := by
  rintro ⟨i, h⟩
  have self : ∀ (v : Fin 6) i, (reach v i).testBit v := by decide
  have pred : ∀ (v : Fin 6) i, (reach v i).testBit ↑(v - 1) = false := by decide
  have closed : ∀ v i (a b : Fin 6), (reach v i).testBit a → adj a b = true → col a b = i →
      (reach v i).testBit b := by decide
  have key : ∀ w, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ col a b = i) v w →
      (reach v i).testBit w := fun w hw => by
    induction hw with
    | refl => exact self v i
    | tail _ hab ih => exact closed v i _ _ ih hab.1 hab.2
  simpa [pred] using key _ h

end DevosRainbowCycle

/-- Disproof of DeVos's rainbow-cycle variant of the Sands–Sauer–Woodrow conjecture:
there exists a finite edge-coloured tournament (specifically on `Fin 6` with `4` colours)
having no rainbow directed cycle of any length `n + 3` and no vertex that reaches every other
vertex by a monochromatic directed path. -/
theorem sands_sauer_woodrow_rainbow_cycle_false :
    ¬ (∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C), G.IsTournament →
      (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
        (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ c (p i) (p (i + 1))) →
      ∃ v, ∀ w, MonoReachable G c v w) := by
  intro h
  obtain ⟨v, hv⟩ := h DevosRainbowCycle.G DevosRainbowCycle.col
    DevosRainbowCycle.isTournament DevosRainbowCycle.no_rainbow_cycle
  exact DevosRainbowCycle.not_monoReachable_pred v (hv (v - 1))

end SandsSauerWoodrow
