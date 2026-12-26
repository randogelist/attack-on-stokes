import HLChan.Composite194.Spine.Data
import HLChan.Composite194.Spine.Bounds

/-! Equations (190)–(194) of revision 8, with signed coefficients in ℤ. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

variable {h : Finset ℕ} {t : ℕ}

/-- The residue opposite to c is represented by q-c since c < q and f ∣ q. -/
def doubled (K : ℕ → ℕ → ℕ → ℤ) (t B : ℕ) (h : Finset ℕ) (q f m c : ℕ) : ℤ :=
  if reflectGap t B h then K f m c + K f m (q - c) else 2 * K f m c

/-- The nonunit part u is retained in the divisibility test. -/
def wideTerm (k a : ℕ) (r : Vec h t) (c : ℕ) : ℤ :=
  let u := Nat.gcd (modulus r) c
  let v := modulus r / u
  let S := (anchors t a).filter (fun m => m % 2 = 1 ∧ u ∣ m)
  ((magnitude k t / v.totient : ℕ) : ℤ) * vectorWeight r *
    ∑ f ∈ v.divisors.filter (fun f => t < f),
      ∑ m ∈ S, kernelJ f m c * bitWeight t m

def lowRow (B a : ℕ) (r : Vec h t) (c : ℕ) : ℤ :=
  let q := modulus r
  let S := (anchors t a).filter (fun m => Nat.Coprime m (smallMask t))
  ∑ f ∈ q.divisors.filter (fun f => 1 < f ∧ f ≤ t ∧ ¬ assignable B r f),
    ∑ m ∈ S, doubled kernelK t B h q f m c * headWeight t f m

/-- All large conductors occur, including assignable ones. -/
def highRow (k B a : ℕ) (r : Vec h t) (c : ℕ) : ℤ :=
  let q := modulus r
  let S := (anchors t a).filter (fun m => Nat.Coprime m (upperMask k t h))
  ∑ f ∈ q.divisors.filter (fun f => t < f),
    ∑ m ∈ S, doubled kernelJ t B h q f m c * bitWeight t m

def otherTerm (k B a : ℕ) (r : Vec h t) (c : ℕ) : ℤ :=
  ((magnitude k t / (modulus r).totient : ℕ) : ℤ) * vectorWeight r *
    (lowRow B a r c + highRow k B a r c)

def wideRow (k t a : ℕ) (h : Finset ℕ) : ℤ :=
  2 * ∑ r ∈ divisorVectors h t a, ∑ c ∈ residues r, wideTerm k a r c

def otherRow (k t B a : ℕ) (h : Finset ℕ) : ℤ :=
  ∑ r ∈ (divisorVectors h t a).filter (fun r => ¬ incidenceDrop B r),
    ∑ c ∈ (residues r).filter (fun c => Nat.Coprime c (modulus r)),
      otherTerm k B a r c

abbrev Cell := Finset ℕ × ℕ

/-- Positive gaps and the index j of a=1+j*t. -/
def cells (k t B : ℕ) : Finset Cell :=
  (((Finset.Ico 1 B).powersetCard (k - 1)).product (Finset.range B)).filter
    (fun z => z.2 * t + diameter z.1 < B ∧ gapAdmissible k z.1)

def multiplicity (t B : ℕ) (z : Cell) : ℕ :=
  min t (B - diameter z.1 - z.2 * t)

def signedRow (k t B : ℕ) (z : Cell) : ℤ :=
  let a := 1 + z.2 * t
  if wide k t B then wideRow k t a z.1 else otherRow k t B a z.1

/-- Square the signed sum before passing to naturals. -/
def numerator (k t B : ℕ) : ℕ :=
  k.factorial * ∑ z ∈ cells k t B, multiplicity t B z * (signedRow k t B z ^ 2).toNat

def denominator (k t B : ℕ) : ℕ :=
  4 * magnitude k t ^ 2 * t ^ (2 * k) * t ^ 2 * B ^ k

theorem denominator_pos (k t B : ℕ) (ht : 2 ≤ t) (hB : 1 ≤ B) :
    0 < denominator k t B := by
  have ht' : 0 < t := by omega
  have hB' : 0 < B := by omega
  unfold denominator magnitude
  positivity

/-- Exact arithmetic hypothesis (194). -/
def ARITH_194 : Prop :=
  ∀ k : ℕ, 2 ≤ k → IntegerBound (numerator k) (denominator k)

/-- Just the large pair boxes of (190). -/
def Wide194 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 ≤ t →
    ∀ B : ℕ, 1 ≤ B → B ≤ t ^ 2 → IsDyadic B → t ^ 2 ≤ 4 * B →
      numerator 2 t B ^ j ≤ t ^ 2 * denominator 2 t B ^ j

theorem wide_of_arith (hA : ARITH_194) : Wide194 := by
  intro j hj
  obtain ⟨t₀, h⟩ := hA 2 le_rfl j hj
  exact ⟨t₀, fun t ht ht' B hB hb hd _ => h t ht ht' B hB hb hd⟩

theorem arith_iff_ratios : ARITH_194 ↔
    ∀ k : ℕ, 2 ≤ k → RealBound (numerator k) (denominator k) := by
  unfold ARITH_194
  exact forall_congr' fun k => forall_congr' fun _ =>
    integerBound_iff _ _ (denominator_pos k)

end MasterPackage.HardyLittlewood.Composite194
