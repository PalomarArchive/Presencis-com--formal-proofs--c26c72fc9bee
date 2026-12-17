module

public import Mathlib

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- A set of edges is critical if deleting them reduces the chromatic number. -/
def IsCriticalEdges (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

variable (G) in
/-- An edge is critical if deleting it reduces the chromatic number. -/
def IsCriticalEdge (e : Sym2 V) : Prop := G.IsCriticalEdges ({e} : Set (Sym2 V))

/-- A set of vertices is critical if deleting them reduces the chromatic number. -/
def Subgraph.IsCriticalVerts (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

/-- A vertex is critical if deleting it reduces the chromatic number. -/
def Subgraph.IsCriticalVertex (v : V) (G' : G.Subgraph) : Prop := G'.IsCriticalVerts {v}

variable (G) in
/-- A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`,
and deleting any single vertex reduces the chromatic number. -/
def IsCritical (k : ℕ) : Prop := G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end SimpleGraph

namespace Erdos1032

/-- A graph `G` is `k`-critical if it has chromatic number `k` and every proper subgraph has
chromatic number less than `k`. -/
def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

end Erdos1032

namespace SimpleGraph

private lemma lt_chromaticNumber_iff_not_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    n < G.chromaticNumber ↔ ¬ G.Colorable n := by
  rw [← chromaticNumber_le_iff_colorable, not_le]

private lemma le_chromaticNumber_iff_not_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : n ≠ 0) : n ≤ G.chromaticNumber ↔ ¬ G.Colorable (n - 1) := by
  let n + 1 := n; simp [ENat.add_one_le_iff, lt_chromaticNumber_iff_not_colorable]

end SimpleGraph

/-! Five blocks of odd cycles for the five-chromatic case of Erdős 1032. -/

namespace CriticalFive

open SimpleGraph

abbrev C := Fin 4
abbrev P := Fin 3
abbrev B := Fin 5
abbrev Row := C × C × C

def atPos (a : Row) (i : P) : C := if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2

abbrev Next (a b : Row) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2.1 ∧ a.1 ≠ b.2.2 ∧ a.2.1 ≠ b.2.2 ∧ a.2.2 ≠ b.1

abbrev Skip (a b : Row) : Prop := a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.1

abbrev Good (a : Row) : Prop :=
  ∀ i : P, atPos a (i + 1) = atPos a (i + 2) → atPos a i = atPos a (i + 1)

def rows : List Row :=
  [(0, 0, 0), (0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 2, 3), (0, 3, 1), (0, 3, 2),
   (1, 0, 2), (1, 0, 3), (1, 1, 1), (1, 2, 0), (1, 2, 3), (1, 3, 0), (1, 3, 2),
   (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 3), (2, 2, 2), (2, 3, 0), (2, 3, 1),
   (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 3, 3)]

private theorem mem_rows : ∀ a : Row, Good a → a ∈ rows := by decide +kernel

-- Normalize the first block before enumerating compatible prefixes.
def renameRow (f : C → C) (a : Row) : Row := (f a.1, f a.2.1, f a.2.2)

def normalizeColor (a : Row) (i : C) : C :=
  if a.1 = a.2.1 then i - a.1
  else if i = a.1 then 0 else if i = a.2.1 then 1 else if i = a.2.2 then 2 else 3

private theorem normalize_ok : ∀ a ∈ rows,
    (∀ i j : C, i ≠ j → normalizeColor a i ≠ normalizeColor a j) ∧
    renameRow (normalizeColor a) a ∈ ([(0,0,0), (0,1,2)] : List Row) := by
  decide +kernel

def nextB (a b : Row) : Bool :=
  a.1 != b.1 && a.1 != b.2.1 && a.1 != b.2.2 && a.2.1 != b.2.2 && a.2.2 != b.1

def skipB (a b : Row) : Bool :=
  a.2.1 != b.2.1 && a.2.2 != b.2.1

def noFiveCycle : Bool :=
  ([(0, 0, 0), (0, 1, 2)] : List Row).all fun a =>
    rows.all fun b => !nextB a b ||
      rows.all fun c => !(nextB b c && skipB a c) ||
        rows.all fun d => !(nextB c d && skipB b d && skipB d a) ||
          rows.all fun e => !(nextB d e && skipB c e && skipB e b && nextB e a)

private lemma nextB_of_next {a b : Row} (h : Next a b) : nextB a b = true := by
  simp only [nextB, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

private lemma skipB_of_skip {a b : Row} (h : Skip a b) : skipB a b = true := by
  simp only [skipB, Bool.and_eq_true, bne_iff_ne]
  exact h

private theorem noFiveCycle_ok : noFiveCycle = true := by decide +kernel

private theorem finite_obstruction :
    ∀ a ∈ ([(0,0,0), (0,1,2)] : List Row), ∀ b ∈ rows, Next a b →
    ∀ c ∈ rows, Next b c → Skip a c →
    ∀ d ∈ rows, Next c d → Skip b d → Skip d a →
    ∀ e ∈ rows, Next d e → Skip c e → Skip e b → Next e a → False := by
  intro a ha b hb hab c hc hbc hac d hd hcd hbd hda e he hde hce heb hea
  have h := noFiveCycle_ok
  unfold noFiveCycle at h
  have h1 := List.all_eq_true.mp h a ha
  have h2 := List.all_eq_true.mp h1 b hb
  rw [nextB_of_next hab] at h2
  have h3 := List.all_eq_true.mp (by simpa only [Bool.not_true, Bool.false_or] using h2) c hc
  rw [nextB_of_next hbc, skipB_of_skip hac] at h3
  have h4 := List.all_eq_true.mp (by simpa only [Bool.and_true, Bool.not_true, Bool.false_or] using h3) d hd
  rw [nextB_of_next hcd, skipB_of_skip hbd, skipB_of_skip hda] at h4
  have h5 := List.all_eq_true.mp (by simpa only [Bool.and_true, Bool.not_true, Bool.false_or] using h4) e he
  rw [nextB_of_next hde, skipB_of_skip hce, skipB_of_skip heb, nextB_of_next hea] at h5
  simp at h5

private theorem obstruction (R : B → Row) (good : ∀ b, Good (R b))
    (hn : ∀ b, Next (R b) (R (b+1))) (hk : ∀ b, Skip (R b) (R (b+2))) : False := by
  let f := normalizeColor (R 0)
  let S (b : B) := renameRow f (R b)
  obtain ⟨hi, hfirst⟩ := normalize_ok _ (mem_rows _ (good 0))
  have atS (b : B) (i : P) : atPos (S b) i = f (atPos (R b) i) := by
    fin_cases i <;> rfl
  have hs (b : B) : S b ∈ rows := by
    apply mem_rows
    intro i he
    rw [atS, atS] at he
    rw [atS, atS]
    exact congrArg f (good b i (by by_contra hne; exact hi _ _ hne he))
  have ns (b : B) : Next (S b) (S (b+1)) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hn b
    exact ⟨hi _ _ h₁, hi _ _ h₂, hi _ _ h₃, hi _ _ h₄, hi _ _ h₅⟩
  have ks (b : B) : Skip (S b) (S (b+2)) :=
    ⟨hi _ _ (hk b).1, hi _ _ (hk b).2⟩
  exact finite_obstruction (S 0) hfirst _ (hs 1) (ns 0) _ (hs 2) (ns 1) (ks 0)
    _ (hs 3) (ns 2) (ks 1) (ks 3) _ (hs 4) (ns 3) (ks 2) (ks 4) (ns 4)

def table (s : P) : B → Row :=
  if s = 0 then ![(1,0,0), (2,0,3), (1,1,1), (2,2,2), (3,3,3)]
  else if s = 1 then ![(0,1,0), (2,2,2), (3,3,3), (0,0,0), (2,1,3)]
  else ![(0,0,1), (2,2,2), (3,3,3), (1,1,1), (2,0,3)]

abbrev Allowed (v s z : P) : Prop :=
  v ≠ s ∧ (z = 0 → s = (if v = 0 then 1 else 0)) ∧
    (z = 1 → s = (if v = 1 then 2 else 1))

def paint (v s z : P) (b : B) (i k : P) : C :=
  if b = 0 ∧ i = v ∧ k = z then 1 else atPos (table s b) i

def triple (f : P → C) : Row := (f 0, f 1, f 2)

private theorem external_ok : ∀ v s z : P, Allowed v s z → ∀ b : B,
    Next (triple fun i => paint v s z b i 0)
      (triple fun i => paint v s z (b + 1) i 0) ∧
    Skip (triple fun i => paint v s z b i 1)
      (triple fun i => paint v s z (b + 2) i 0) := by decide +kernel

private theorem table_ok : ∀ (s : P) (b : B), b ≠ 0 → Good (table s b) := by decide +kernel

private theorem first_row : ∀ s i : P, atPos (table s 0) i = if i = s then 1 else 0 := by
  decide

private theorem three_colors : ∀ a b c : C, (b = c → a = b) →
    ∃ p q r : C, p ≠ q ∧ q ≠ r ∧ r ≠ p ∧ p ≠ a ∧ q ≠ a ∧ r ≠ a ∧
      p ≠ b ∧ r ≠ b ∧ q ≠ c := by decide +kernel

private theorem two_colors : ∀ a b u v w : C, a ≠ b →
    u ≠ a → u ≠ b → v ≠ a → v ≠ b → w ≠ a → w ≠ b → u ≠ v → v ≠ w → u = w := by
  decide +kernel

abbrev X (t : ℕ) := Fin t
abbrev Y (t : ℕ) := Fin (2 * t + 1)
abbrev V (t : ℕ) := B × P × (X t ⊕ Y t)

variable {t : ℕ}

def Step (i j : Y t) : Prop := i.val + 1 = j.val ∨ (i.val = 2 * t ∧ j.val = 0)

def Proper (f : Y t → C) : Prop := ∀ i j, Step i j → f i ≠ f j

private theorem odd_cycle {f : Y t → C} (hf : Proper f) (a b : C)
    (ha : ∀ y, f y ≠ a) (hb : ∀ y, f y ≠ b) : a = b := by
  by_contra h
  have aux (k : ℕ) (hk : k ≤ t) : f ⟨2 * k, by omega⟩ = f ⟨0, by omega⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine Eq.trans ?_ (ih (by omega))
      symm
      let i : Y t := ⟨2 * k + 1, by omega⟩
      let j : Y t := ⟨2 * k, by omega⟩
      let l : Y t := ⟨2 * (k+1), by omega⟩
      exact two_colors a b (f j) (f i) (f l) h (ha j) (hb j) (ha i) (hb i) (ha l) (hb l)
        (hf j i (Or.inl rfl)) (hf i l (Or.inl (by dsimp [i, l]; omega)))
  exact hf ⟨2*t, by omega⟩ ⟨0, by omega⟩ (Or.inr ⟨rfl, rfl⟩) (aux t le_rfl)

def side (i : P) (y : Y t) : P := if y.val % 2 = 0 then i + 1 else i + 2

def index (ht : 3 ≤ t) (y : Y t) : X t :=
  ⟨if y.val = 2 * t then 0 else y.val / 2, by split <;> omega⟩

private theorem side_ne (i : P) (y : Y t) : side i y ≠ i := by
  unfold side
  split <;> fin_cases i <;> decide

private theorem slots (ht : 3 ≤ t) (i j : P) (h : i ≠ j) :
    ∃ g : X t → Y t, Function.Injective g ∧ ∀ x, side i (g x) = j ∧ index ht (g x) = x := by
  have h' : ∀ a b : P, a ≠ b → a + 1 = b ∨ a + 2 = b := by decide
  rcases h' i j h with he | he
  · refine ⟨fun x => ⟨2 * x.val, by omega⟩, ?_, ?_⟩
    · intro a b hab
      have hval := congrArg Fin.val hab
      change 2 * a.val = 2 * b.val at hval
      exact Fin.ext (by omega)
    · intro x
      constructor
      · unfold side
        have h0 : 2 * x.val % 2 = 0 := by omega
        simp only [h0, ↓reduceIte]
        exact he
      · apply Fin.ext
        change (if 2 * x.val = 2 * t then 0 else 2 * x.val / 2) = x.val
        split <;> omega
  · refine ⟨fun x => ⟨2 * x.val + 1, by omega⟩, ?_, ?_⟩
    · intro a b hab
      have hval := congrArg Fin.val hab
      change 2 * a.val + 1 = 2 * b.val + 1 at hval
      exact Fin.ext (by omega)
    · intro x
      constructor
      · unfold side
        have h1 : ¬ (2 * x.val + 1) % 2 = 0 := by omega
        simp only [h1, ↓reduceIte]
        exact he
      · apply Fin.ext
        change (if 2 * x.val + 1 = 2 * t then 0 else (2 * x.val + 1) / 2) = x.val
        split <;> omega

def band (p q r : C) (y : Y t) : C :=
  if y.val = 2 * t then r else if y.val % 2 = 0 then p else q

private theorem band_proper (ht : 3 ≤ t) (p q r : C) (hp : p ≠ q) (hq : q ≠ r) (hr : r ≠ p) :
    Proper (band (t := t) p q r) := by
  intro i j h
  unfold Step at h
  unfold band
  split_ifs <;> first | exact hp | exact hp.symm | exact hq | exact hq.symm | exact hr | exact hr.symm | omega

def special (r : Y t) (a : C) (y : Y t) : C :=
  if y = r then a else if (y.val + (if y.val < r.val then 1 else 0)) % 2 = 0 then 2 else 3

private theorem special_proper (ht : 3 ≤ t) (r : Y t) (a : C) (ha : a = 0 ∨ a = 1) :
    Proper (special r a) := by
  intro i j h
  unfold Step at h
  unfold special
  simp only [Fin.ext_iff]
  rcases ha with rfl | rfl <;> split_ifs <;> first | decide | omega

private theorem special_ne {r y : Y t} {a b : C} (hb : b = 0 ∨ b = 1)
    (hr : y = r → a ≠ b) : special r a y ≠ b := by
  unfold special
  split
  · exact hr ‹_›
  · rcases hb with rfl | rfl <;> split_ifs <;> decide

def vx (b : B) (i : P) (x : X t) : V t := (b, i, .inl x)
def vy (b : B) (i : P) (y : Y t) : V t := (b, i, .inr y)
def x₀ (ht : 3 ≤ t) : X t := ⟨0, by omega⟩
def x₁ (ht : 3 ≤ t) : X t := ⟨1, by omega⟩

inductive Wire (ht : 3 ≤ t) : V t → V t → Prop
  | dense (b : B) (i : P) (x : X t) (y : Y t) : Wire ht (vx b i x) (vy b i y)
  | along (b : B) (i : P) (y r : Y t) (h : Step y r) :
      Wire ht (vy b i y) (vy b i r)
  | extra (b : B) (i : P) (y : Y t) :
      Wire ht (vy b i y) (vx b (side i y) (index ht y))
  | a (b : B) : Wire ht (vx b 0 (x₀ ht)) (vx (b+1) 0 (x₀ ht))
  | b (b : B) : Wire ht (vx b 0 (x₀ ht)) (vx (b+1) 1 (x₀ ht))
  | c (b : B) : Wire ht (vx b 0 (x₀ ht)) (vx (b+1) 2 (x₀ ht))
  | d (b : B) : Wire ht (vx b 1 (x₀ ht)) (vx (b+1) 2 (x₀ ht))
  | e (b : B) : Wire ht (vx b 2 (x₀ ht)) (vx (b+1) 0 (x₀ ht))
  | f (b : B) : Wire ht (vx b 1 (x₁ ht)) (vx (b+2) 1 (x₀ ht))
  | g (b : B) : Wire ht (vx b 2 (x₁ ht)) (vx (b+2) 1 (x₀ ht))

private theorem wire_ne (ht : 3 ≤ t) {u v : V t} (h : Wire ht u v) : u ≠ v := by
  have h1 : ∀ b : B, b ≠ b + 1 := by decide
  have h2 : ∀ b : B, b ≠ b + 2 := by decide
  cases h with
  | along b i y r h =>
    intro he
    have hyr : y = r := Sum.inr.inj (congrArg (fun z : V t => z.2.2) he)
    subst hyr
    unfold Step at h
    omega
  | dense => exact fun he => (by cases he)
  | extra => exact fun he => by cases (congrArg (fun z : V t => z.2.2) he)
  | a b | b b | c b | d b | e b => exact fun he => h1 b (congrArg Prod.fst he)
  | f b | g b => exact fun he => h2 b (congrArg Prod.fst he)

private theorem impossible (ht : 3 ≤ t) (L : V t → C)
    (h : ∀ u v, Wire ht u v → L u ≠ L v) : False := by
  let R (b : B) := triple (fun i => L (vx b i (x₀ ht)))
  have cy (b : B) (i : P) : Proper (fun y : Y t => L (vy b i y)) :=
    fun y r hh => h _ _ (.along b i y r hh)
  have mono (b : B) (i : P) (x : X t) : L (vx b i x) = atPos (R b) i := by
    have he : L (vx b i x) = L (vx b i (x₀ ht)) :=
      odd_cycle (cy b i) _ _ (fun y => (h _ _ (.dense b i x y)).symm)
        (fun y => (h _ _ (.dense b i (x₀ ht) y)).symm)
    rw [he]
    fin_cases i <;> rfl
  have good (b : B) : Good (R b) := by
    intro i he
    apply odd_cycle (cy b i)
    · intro y
      rw [← mono b i (x₀ ht)]
      exact (h _ _ (.dense b i (x₀ ht) y)).symm
    · intro y
      have hs := h _ _ (.extra b i y)
      rw [mono] at hs
      unfold side at hs
      split at hs
      · exact hs
      · rw [← he] at hs
        exact hs
  have hn (b : B) : Next (R b) (R (b+1)) :=
    ⟨h _ _ (.a b), h _ _ (.b b), h _ _ (.c b), h _ _ (.d b), h _ _ (.e b)⟩
  have hk (b : B) : Skip (R b) (R (b+2)) := by
    have f := h _ _ (.f b)
    have g := h _ _ (.g b)
    rw [mono b 1] at f
    rw [mono b 2] at g
    exact ⟨f, g⟩
  exact obstruction R good hn hk

def tag (x : X t) : P := if x.val = 0 then 0 else if x.val = 1 then 1 else 2

def tint (v s : P) (x : X t) (b : B) (i : P) (u : X t) : C :=
  if b = 0 ∧ i = v ∧ u = x then 1 else atPos (table s b) i

private theorem endpoints (ht : 3 ≤ t) (v s : P) (x : X t) (ha : Allowed v s (tag x))
    (b : B) :
    Next (triple fun i => tint v s x b i (x₀ ht))
      (triple fun i => tint v s x (b + 1) i (x₀ ht)) ∧
    Skip (triple fun i => tint v s x b i (x₁ ht))
      (triple fun i => tint v s x (b + 2) i (x₀ ht)) := by
  have h0 : x₀ ht = x ↔ (0 : P) = tag x := by
    unfold tag x₀
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  have h1 : x₁ ht = x ↔ (1 : P) = tag x := by
    unfold tag x₁
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp only [tint, h0, h1]
  exact external_ok v s _ ha b

private theorem plain_cycle (ht : 3 ≤ t) (v s : P) (x : X t) (b : B) (hb : b ≠ 0) (i : P) :
    ∃ f : Y t → C, Proper f ∧
      (∀ u y, tint v s x b i u ≠ f y) ∧
      (∀ y, f y ≠ tint v s x b (side i y) (index ht y)) := by
  obtain ⟨p, q, r, hp, hq, hr, hpa, hqa, hra, hpb, hrb, hqc⟩ :=
    three_colors _ _ _ (table_ok s b hb i)
  refine ⟨band p q r, band_proper ht p q r hp hq hr, ?_, ?_⟩
  · intro u y
    simp only [tint, hb, false_and, ite_false]
    unfold band
    split_ifs <;> exact Ne.symm (by assumption)
  · intro y
    simp only [tint, hb, false_and, ite_false]
    unfold band side
    split_ifs <;> first | assumption | omega

private theorem binary (v s i : P) (x u : X t) :
    tint v s x 0 i u = 0 ∨ tint v s x 0 i u = 1 := by
  unfold tint
  rw [first_row]
  split_ifs <;> simp

private theorem changed_cycle (ht : 3 ≤ t) (v s : P) (x : X t) (y : Y t)
    (hvs : v ≠ s) (hy : side v y ≠ s) (i : P) :
    ∃ f : Y t → C, Proper f ∧
      (∀ u z, tint v s x 0 i u = f z → i = v ∧ u = x ∧ z = y) ∧
      (∀ z, f z ≠ tint v s x 0 (side i z) (index ht z)) := by
  have hsel : ∃ (r : Y t) (a : C), (a = 0 ∨ a = 1) ∧
      (∀ u, tint v s x 0 i u = a → i = v ∧ u = x ∧ r = y) ∧
      a ≠ tint v s x 0 (side i r) (index ht r) := by
    by_cases hi : i = v
    · subst i
      refine ⟨y, 1, .inr rfl, ?_, ?_⟩
      · intro u hu
        by_cases e : u = x
        · exact ⟨rfl, e, rfl⟩
        · simp [tint, e, first_row, hvs] at hu
      · simp [tint, first_row, side_ne, hy]
    obtain ⟨g, _, hg⟩ := slots ht i v hi
    by_cases his : i = s
    · refine ⟨g x, 0, .inl rfl, ?_, ?_⟩
      · intro u hu
        subst i
        simp [tint, hi, first_row] at hu
      · rw [(hg x).1, (hg x).2]
        simp [tint]
    obtain ⟨w, hw⟩ : ∃ w : X t, w ≠ x := by
      by_cases h : x = x₀ ht
      · exact ⟨x₁ ht, by rw [h]; intro e; exact Nat.one_ne_zero (congrArg Fin.val e)⟩
      · exact ⟨x₀ ht, Ne.symm h⟩
    refine ⟨g w, 1, .inr rfl, ?_, ?_⟩
    · intro u hu
      simp [tint, hi, first_row, his] at hu
    · rw [(hg w).1, (hg w).2]
      simp [tint, hw, first_row, hvs]
  obtain ⟨r, a, ha, hd, he⟩ := hsel
  refine ⟨special r a, special_proper ht r a ha, ?_, ?_⟩
  · intro u z hz
    by_cases hzr : z = r
    · subst z
      simp only [special, ↓reduceIte] at hz
      exact hd u hz
    exact (special_ne (r := r) (y := z) (a := a) (binary v s i x u)
      (fun e => (hzr e).elim) hz.symm).elim
  · intro z
    apply special_ne (binary v s (side i z) x (index ht z))
    rintro rfl
    exact he

private theorem witness (ht : 3 ≤ t) (d : B) (v s : P) (x : X t) (y : Y t)
    (ha : Allowed v s (tag x)) (hy : side v y ≠ s) :
    ∃ L : V t → C, ∀ u w, Wire ht u w → L u = L w → u = vx d v x ∧ w = vy d v y := by
  have h (b : B) (i : P) :
      ∃ f : Y t → C, Proper f ∧
        (∀ u z, tint v s x (b-d) i u = f z → b = d ∧ i = v ∧ u = x ∧ z = y) ∧
        (∀ z, f z ≠ tint v s x (b-d) (side i z) (index ht z)) := by
    by_cases hb : b = d
    · subst b
      rw [sub_self]
      obtain ⟨f, hp, hd, he⟩ := changed_cycle ht v s x y ha.1 hy i
      exact ⟨f, hp, fun u z e => ⟨rfl, hd u z e⟩, he⟩
    obtain ⟨f, hp, hd, he⟩ := plain_cycle ht v s x (b-d) (sub_ne_zero.mpr hb) i
    exact ⟨f, hp, fun u z e => (hd u z e).elim, he⟩
  choose f hp hd he using h
  have hex (b : B) :
      Next (triple fun i => tint v s x (b-d) i (x₀ ht))
        (triple fun i => tint v s x (b+1-d) i (x₀ ht)) ∧
      Skip (triple fun i => tint v s x (b-d) i (x₁ ht))
        (triple fun i => tint v s x (b+2-d) i (x₀ ht)) := by
    rw [show b+1-d = b-d+1 by abel, show b+2-d = b-d+2 by abel]
    exact endpoints ht v s x ha (b-d)
  refine ⟨fun u => Sum.elim (tint v s x (u.1-d) u.2.1) (f u.1 u.2.1) u.2.2, ?_⟩
  intro u w hw e
  cases hw with
  | dense b i k r =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hd b i k r e
    exact ⟨rfl, rfl⟩
  | along b i z r hz => exact (hp b i z r hz e).elim
  | extra b i z => exact (he b i z e).elim
  | a b => exact ((hex b).1.1 e).elim
  | b b => exact ((hex b).1.2.1 e).elim
  | c b => exact ((hex b).1.2.2.1 e).elim
  | d b => exact ((hex b).1.2.2.2.1 e).elim
  | e b => exact ((hex b).1.2.2.2.2 e).elim
  | f b => exact ((hex b).2.1 e).elim
  | g b => exact ((hex b).2.2 e).elim

private theorem many (ht : 3 ≤ t) (u : V t) :
    ∃ g : Fin (t-2) → V t, Function.Injective g ∧
      ∀ k, ∃ L : V t → C, ∀ a b, Wire ht a b → L a = L b →
        (a = u ∧ b = g k) ∨ (a = g k ∧ b = u) := by
  rcases u with ⟨d, v, x | y⟩
  · have hav : ∀ i z : P, ∃ s : P, Allowed i s z := by decide
    obtain ⟨s, hs⟩ := hav v (tag x)
    have haux : ∀ a b : P, ∃ c : P, a ≠ c ∧ c ≠ b := by decide
    obtain ⟨w, hw, hw'⟩ := haux v s
    obtain ⟨g, hg, hg'⟩ := slots ht v w hw
    let j : Fin (t-2) → X t := fun k => ⟨k.val, by omega⟩
    refine ⟨fun k => vy d v (g (j k)), ?_, ?_⟩
    · intro a b h
      have hj := hg (Sum.inr.inj (congrArg (fun z : V t => z.2.2) h) :
        g (j a) = g (j b))
      exact Fin.ext (congrArg (Fin.val : X t → ℕ) hj)
    · intro k
      obtain ⟨L, h⟩ := witness ht d v s x (g (j k)) hs (by rw [(hg' _).1]; exact hw')
      exact ⟨L, fun a b e hL => Or.inl (h a b e hL)⟩
  · have hav : ∀ i j : P, ∃ s : P, Allowed i s 2 ∧ j ≠ s := by decide
    obtain ⟨s, hs, hy⟩ := hav v (side v y)
    let j : Fin (t-2) → X t := fun k => ⟨k.val + 2, by omega⟩
    refine ⟨fun k => vx d v (j k), ?_, ?_⟩
    · intro a b h
      have hj : j a = j b := Sum.inl.inj (congrArg (fun z : V t => z.2.2) h)
      have hval : a.val + 2 = b.val + 2 := congrArg Fin.val hj
      exact Fin.ext (by omega)
    · intro k
      have hj : tag (j k) = 2 := by
        have h0 : ¬ (j k).val = 0 := by dsimp [j]; omega
        have h1 : ¬ (j k).val = 1 := by dsimp [j]; omega
        simp only [tag, h0, h1, ↓reduceIte]
      obtain ⟨L, h⟩ := witness ht d v s (j k) y (by rw [hj]; exact hs) hy
      exact ⟨L, fun a b e hL => Or.inr (h a b e hL)⟩

section Extraction

variable {U : Type}

private theorem extract [Fintype U] (G : SimpleGraph U) (hG : ¬ G.Colorable 4) :
    ∃ H : SimpleGraph U, H ≤ G ∧ ¬ H.Colorable 4 ∧
      ∀ e ∈ H.edgeSet, (H.deleteEdges {e}).Colorable 4 := by
  classical
  let size (H : SimpleGraph U) := H.edgeSet.ncard
  have h : ∃ n : ℕ, ∃ H : SimpleGraph U, H ≤ G ∧ ¬ H.Colorable 4 ∧ size H = n :=
    ⟨_, G, le_rfl, hG, rfl⟩
  obtain ⟨H, hle, hn, heq⟩ := Nat.find_spec h
  refine ⟨H, hle, hn, ?_⟩
  intro e he
  let K := H.deleteEdges {e}
  have hK : K ≤ H := by
    intro a b hab
    change (H.deleteEdges {e}).Adj a b at hab
    rw [deleteEdges_adj] at hab
    exact hab.1
  have hs : K.edgeSet ⊆ H.edgeSet \ {e} := by
    intro f
    induction f using Sym2.ind with
    | _ a b =>
      intro hab
      change (H.deleteEdges {e}).Adj a b at hab
      rw [deleteEdges_adj] at hab
      exact ⟨H.mem_edgeSet.mpr hab.1, hab.2⟩
  by_contra hk
  have hlt : size K < Nat.find h := by
    rw [← heq]
    exact lt_of_le_of_lt (Set.ncard_le_ncard hs (Set.toFinite _))
      (Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _))
  exact Nat.find_min h hlt ⟨K, le_trans hK hle, hk, rfl⟩

private theorem critical [Nonempty U] (H : SimpleGraph U) (hn : ¬ H.Colorable 4)
    (hed : ∀ e ∈ H.edgeSet, (H.deleteEdges {e}).Colorable 4)
    (ha : ∀ v, ∃ u, H.Adj v u) : Erdos1032.IsKCritical H 5 := by
  classical
  have hl : (4 : ℕ∞) < H.chromaticNumber :=
    (SimpleGraph.lt_chromaticNumber_iff_not_colorable (n := 4)).mpr hn
  have hv (v : U) : ∃ c : U → C, ∀ a b, H.Adj a b → a ≠ v → b ≠ v → c a ≠ c b := by
    obtain ⟨u, hu⟩ := ha v
    obtain ⟨c⟩ := hed s(v,u) (H.mem_edgeSet.mpr hu)
    refine ⟨c, fun a b hab hav hbv => c.valid ?_⟩
    rw [deleteEdges_adj]
    refine ⟨hab, ?_⟩
    intro he
    change s(a,b) = s(v,u) at he
    rcases Sym2.eq_iff.mp he with he | he
    · exact hav he.1
    · exact hbv he.2
  have h5 : H.Colorable 5 := by
    obtain ⟨v⟩ := ‹Nonempty U›
    obtain ⟨c, hc⟩ := hv v
    refine ⟨Coloring.mk (fun u => if u = v then (4 : Fin 5) else (c u).castSucc) ?_⟩
    intro a b hab
    have hne := H.ne_of_adj hab
    by_cases h₁ : a = v <;> by_cases h₂ : b = v
    · exact (hne (h₁.trans h₂.symm)).elim
    · simp only [h₁, h₂, ↓reduceIte]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [h₁, h₂, ↓reduceIte]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [h₁, h₂, ↓reduceIte]
      exact fun h => hc a b hab h₁ h₂ (Fin.castSucc_injective 4 h)
  have hc5 : H.chromaticNumber = (5 : ℕ∞) :=
    le_antisymm (chromaticNumber_le_iff_colorable.mpr h5)
      ((SimpleGraph.le_chromaticNumber_iff_not_colorable (G := H) (n := 5) (by decide)).mpr hn)
  refine ⟨⟨hc5, ?_⟩, ?_⟩
  · intro v
    obtain ⟨c, hc⟩ := hv v
    let D := (⊤ : H.Subgraph).deleteVerts {v}
    have hd : D.coe.Colorable 4 := by
      refine ⟨Coloring.mk (fun a => c a.val) ?_⟩
      intro a b hab
      have ha : a.val ∈ (⊤ : H.Subgraph).verts \ {v} := a.property
      have hb : b.val ∈ (⊤ : H.Subgraph).verts \ {v} := b.property
      exact hc a.val b.val (D.adj_sub hab) ha.2 hb.2
    have htop : ¬ (⊤ : H.Subgraph).coe.Colorable 4 := by
      rintro ⟨f⟩
      refine hn ⟨Coloring.mk (fun a => f ⟨a, Set.mem_univ _⟩) ?_⟩
      intro a b hab
      exact f.valid (show (⊤ : H.Subgraph).coe.Adj
        ⟨a, Set.mem_univ _⟩ ⟨b, Set.mem_univ _⟩ from hab)
    exact lt_of_le_of_lt (chromaticNumber_le_iff_colorable.mpr hd)
      (SimpleGraph.lt_chromaticNumber_iff_not_colorable.mpr htop)
  · intro e he
    exact lt_of_le_of_lt (chromaticNumber_le_iff_colorable.mpr (hed e he)) hl

end Extraction

open scoped Classical in
private theorem build (ht : 3 ≤ t) {n : ℕ} (hn : 0 < n) (E : Fin n ≃ V t) :
    ∃ H : SimpleGraph (Fin n), Erdos1032.IsKCritical H 5 ∧ t - 2 ≤ H.minDegree := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => Wire ht (E u) (E v) ∨ Wire ht (E v) (E u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => wire_ne ht (h.elim id id) rfl⟩ }
  have hG : ¬ G.Colorable 4 := by
    rintro ⟨c⟩
    apply impossible ht (fun u => c (E.symm u))
    intro u v hw
    apply c.valid
    change Wire ht (E (E.symm u)) (E (E.symm v)) ∨ Wire ht (E (E.symm v)) (E (E.symm u))
    refine Or.inl ?_
    rw [E.apply_symm_apply, E.apply_symm_apply]
    exact hw
  obtain ⟨H, hle, hH, hed⟩ := extract G hG
  have hmany (u : Fin n) : ∃ f : Fin (t-2) → Fin n, Function.Injective f ∧
      ∀ k, H.Adj u (f k) := by
    obtain ⟨g, hg, hcert⟩ := many ht (E u)
    refine ⟨E.symm ∘ g, E.symm.injective.comp hg, ?_⟩
    intro k
    obtain ⟨L, hL⟩ := hcert k
    by_contra hmiss
    refine hH ⟨Coloring.mk (L ∘ E) ?_⟩
    intro a b hab he
    have move (a b : Fin n) (hw : Wire ht (E a) (E b)) (had : H.Adj a b)
        (heq : L (E a) = L (E b)) : False := by
      rcases hL _ _ hw heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' := E.injective ha
        have hb' : E.symm (g k) = b := by rw [← hb, E.symm_apply_apply]
        exact hmiss (by change H.Adj u (E.symm (g k)); rw [hb', ← ha']; exact had)
      · have hb' := E.injective hb
        have ha' : E.symm (g k) = a := by rw [← ha, E.symm_apply_apply]
        exact hmiss (by change H.Adj u (E.symm (g k)); rw [ha', ← hb']; exact had.symm)
    have hwire : Wire ht (E a) (E b) ∨ Wire ht (E b) (E a) := hle hab
    exact hwire.elim (fun h => move _ _ h hab he) (fun h => move _ _ h hab.symm he.symm)
  let inst : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨H, critical H hH hed ?_, ?_⟩
  · intro v
    obtain ⟨f, _, hf⟩ := hmany v
    exact ⟨_, hf ⟨0, by omega⟩⟩
  · obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
    rw [hv, ← card_neighborFinset_eq_degree]
    obtain ⟨f, hi, hf⟩ := hmany v
    have hsub : Finset.univ.image f ⊆ H.neighborFinset v := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact (H.mem_neighborFinset _ _).mpr (hf i)
    simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hsub

open scoped Classical in
theorem linear_minimum_degree :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), Erdos1032.IsKCritical G 5 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) := by
  classical
  refine ⟨1 / 150, by norm_num, Filter.frequently_atTop.mpr ?_⟩
  intro m
  let t := m + 3
  let n := 15 * (3 * t + 1)
  have ht : 3 ≤ t := by unfold t; omega
  have hc : Fintype.card (V t) = n := by
    change Fintype.card (Fin 5 × Fin 3 × (Fin t ⊕ Fin (2 * t + 1))) = n
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sum]
    simp only [Fintype.card_fin]
    unfold n
    ring
  obtain ⟨H, hcrit, hd⟩ := build ht (n := n) (by unfold n; omega)
    (Fintype.equivFinOfCardEq hc).symm
  refine ⟨n, by unfold n t; omega, H, hcrit, ?_⟩
  have h : n ≤ 150 * H.minDegree := by unfold n; omega
  have h' : (n : ℝ) ≤ 150 * (H.minDegree : ℝ) := by exact_mod_cast h
  linarith only [h']

end CriticalFive

namespace Erdos1032

open scoped Classical in
theorem erdos_1032.variants.five :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), IsKCritical G 5 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) :=
  CriticalFive.linear_minimum_degree

end Erdos1032
