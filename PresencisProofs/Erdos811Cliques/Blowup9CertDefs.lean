module

public import PresencisProofs.Erdos811Cliques.Small

@[expose] public section

/-!
# Erdős Problem 811: `q = 9` GMP-Bitmask Search Definitions (`Blowup9CertDefs`)
-/

namespace Erdos811

/-- Coset index in `(ZMod 31)ˣ / H` where `H = {1, 5, 25, 30, 26, 6}` (`dlog_3(x) % 5`). -/
def coset31 (n : ℕ) : ℕ :=
  match n % 31 with
  | 0  => 0 | 1  => 0 | 2  => 4 | 3  => 1 | 4  => 3 | 5  => 0 | 6  => 0 | 7  => 3
  | 8  => 2 | 9  => 2 | 10 => 4 | 11 => 3 | 12 => 4 | 13 => 1 | 14 => 2 | 15 => 1
  | 16 => 1 | 17 => 2 | 18 => 1 | 19 => 4 | 20 => 3 | 21 => 4 | 22 => 2 | 23 => 2
  | 24 => 3 | 25 => 0 | 26 => 0 | 27 => 3 | 28 => 1 | 29 => 4 | _  => 0

/-- Pure-kernel GMP bitmask search for `q = 9` for a fixed `a ∈ [2..15]`
(`A = {a, b, c}`, `B = {p1, p2}`, `C = {q1, q2}`, `P3 = {1}`, `P4 = {0}`, `p1 < q1`). -/
def filterCandsQ9 (a b c m3 : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs =>
    match tryAddBits [x, (x + 1) % 31, (x + a) % 31, (x + b) % 31, (x + c) % 31] m3 with
    | some mx => (x, mx) :: filterCandsQ9 a b c m3 xs
    | none => filterCandsQ9 a b c m3 xs

def filterQCandsQ9 (a b c p1 p2 m5 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (q, _) :: qs =>
    if q == p2 then filterQCandsQ9 a b c p1 p2 m5 qs
    else
      match tryAddBits [q, (q + 1) % 31, (q + a) % 31, (q + b) % 31, (q + c) % 31,
          (q + p1) % 31, (q + p2) % 31] m5 with
      | some mq => (q, mq) :: filterQCandsQ9 a b c p1 p2 m5 qs
      | none => filterQCandsQ9 a b c p1 p2 m5 qs

def checkQ2List (a b c p1 p2 q1 cab cac cbc cp m6 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (q2, _) :: rest =>
    let cq := coset31 (q2 - q1)
    if cq != cab && cq != cac && cq != cbc && cq != cp then
      match tryAddBits [q2, (q2 + 1) % 31, (q2 + a) % 31, (q2 + b) % 31, (q2 + c) % 31,
          (q2 + p1) % 31, (q2 + p2) % 31] m6 with
      | some _ => true
      | none => checkQ2List a b c p1 p2 q1 cab cac cbc cp m6 rest
    else checkQ2List a b c p1 p2 q1 cab cac cbc cp m6 rest

def checkQ1List (a b c p1 p2 cab cac cbc cp : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (q1, m6) :: rest =>
    if checkQ2List a b c p1 p2 q1 cab cac cbc cp m6 rest then true
    else checkQ1List a b c p1 p2 cab cac cbc cp rest

def checkP2List (a b c p1 cab cac cbc : ℕ) (remAll : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p2, m5) :: rest =>
    let cp := coset31 (p2 - p1)
    let ok :=
      if cp != cab && cp != cac && cp != cbc then
        let qcands := filterQCandsQ9 a b c p1 p2 m5 remAll
        if qcands.length < 2 then false
        else checkQ1List a b c p1 p2 cab cac cbc cp qcands
      else false
    if ok then true else checkP2List a b c p1 cab cac cbc remAll rest

def checkP1List (a b c cab cac cbc : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p1, m4) :: rest =>
    let rem := filterCandsQ9 a b c m4 (rest.map Prod.fst)
    let ok :=
      if rem.length < 3 then false
      else checkP2List a b c p1 cab cac cbc rem rem
    if ok then true else checkP1List a b c cab cac cbc rest

def allX2to30 : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

def searchQ9Body (a m1 b : ℕ) : Bool :=
  match tryAddBits [b, (b + 1) % 31] m1 with
  | none => false
  | some m2 =>
    let cab := coset31 (b - a)
    searchLoop
      (fun c =>
        let cac := coset31 (c - a)
        let cbc := coset31 (c - b)
        if cac == cab || cbc == cab || cbc == cac then false
        else
          match tryAddBits [c, (c + 1) % 31] m2 with
          | none => false
          | some m3 =>
            let cands := filterCandsQ9 a b c m3 allX2to30
            if cands.length < 4 then false
            else checkP1List a b c cab cac cbc cands)
      (b + 1) (31 - (b + 1))

def searchQ9ForRange (a bStart bFuel : ℕ) : Bool :=
  match tryAddBits [a, (a + 1) % 31] (pow2Small 1) with
  | none => false
  | some m1 => searchLoop (searchQ9Body a m1) bStart bFuel

def searchQ9For (a : ℕ) : Bool :=
  searchQ9ForRange a (a + 1) (30 - (a + 1))

lemma searchLoop_add (f : ℕ → Bool) : ∀ (start k1 k2 : ℕ),
    searchLoop f start (k1 + k2) = (searchLoop f start k1 || searchLoop f (start + k1) k2)
  | _, 0, _ => by simp [searchLoop]
  | start, k1 + 1, k2 => by
    have h1 : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    have h2 : start + (k1 + 1) = (start + 1) + k1 := by omega
    rw [h1, searchLoop, searchLoop, h2]
    cases f start with
    | true => simp
    | false => simpa using searchLoop_add f (start + 1) k1 k2

lemma searchQ9ForRange_add (a bStart k1 k2 : ℕ) :
    searchQ9ForRange a bStart (k1 + k2) =
      (searchQ9ForRange a bStart k1 || searchQ9ForRange a (bStart + k1) k2) := by
  simp only [searchQ9ForRange]
  cases tryAddBits [a, (a + 1) % 31] (pow2Small 1) with
  | none => rfl
  | some m1 => exact searchLoop_add (searchQ9Body a m1) bStart k1 k2

end Erdos811
