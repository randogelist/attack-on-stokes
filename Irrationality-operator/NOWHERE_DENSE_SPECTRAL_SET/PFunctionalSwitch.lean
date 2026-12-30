import NOWHERE_DENSE_SPECTRAL_SET.FiniteSeedCertificate

/-! Spectral P-functional specialization: Boolean carrier and frequency
coordinates, with cyclotomic polynomial-valued cubic gates. The three
finite variations give the exact endpoint difference, following the
Secondgen P-functional and osculating FDSP pattern. This is not an
identification with numerical odd-zeta coordinates or a proof of B01. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Polynomial
open scoped BigOperators

def maskIndicator {d : ℕ} (A : Finset (GridIndex d)) (a : GridIndex d) : ℚ :=
  if a ∈ A then 1 else 0

def maskFunctional {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x : GridIndex d → ℚ) (l l' : GridIndex d) : ℚ[X] :=
  ∑ a ∈ U, Polynomial.C (x a) * Polynomial.X ^ gridExponent q a l l'

/-- Direct finite P-functional on the mask coordinate space. -/
theorem NDS_maskFunctional_add {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x h : GridIndex d → ℚ) (l l' : GridIndex d) :
    maskFunctional q U (x+h) l l' =
      maskFunctional q U x l l' + maskFunctional q U h l l' := by
  unfold maskFunctional
  simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem NDS_maskFunctional_indicator {d : ℕ} (q : ℕ)
    (U A : Finset (GridIndex d)) (hA : A ⊆ U) (l l' : GridIndex d) :
    maskFunctional q U (maskIndicator A) l l' = gridMask q A l l' := by
  unfold maskFunctional gridMask
  calc
    _ = ∑ a ∈ A, Polynomial.C (maskIndicator A a) *
        Polynomial.X ^ gridExponent q a l l' := by
      symm
      apply Finset.sum_subset hA
      intro a _ ha
      simp [maskIndicator,ha]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [maskIndicator,ha]

/-- Every distinct pair of selected frequencies activates a mask zero.
Other pairs give the zero polynomial. -/
def spectralGate {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x y : GridIndex d → ℚ) (l l' : GridIndex d) : ℚ[X] :=
  Polynomial.C (y l * y l') * maskFunctional q U x l l'

def gateJet1 {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x y h k : GridIndex d → ℚ) (l l' : GridIndex d) : ℚ[X] :=
  Polynomial.C (y l*y l')*maskFunctional q U h l l' +
  Polynomial.C (k l*y l'+y l*k l')*maskFunctional q U x l l'

def gateJet2 {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x y h k : GridIndex d → ℚ) (l l' : GridIndex d) : ℚ[X] :=
  Polynomial.C (k l*y l'+y l*k l')*maskFunctional q U h l l' +
  Polynomial.C (k l*k l')*maskFunctional q U x l l'

def gateJet3 {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (h k : GridIndex d → ℚ) (l l' : GridIndex d) : ℚ[X] :=
  Polynomial.C (k l*k l')*maskFunctional q U h l l'

def gateIncrement {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x y h k : GridIndex d → ℚ) (l l' : GridIndex d) : ℚ[X] :=
  gateJet1 q U x y h k l l' + gateJet2 q U x y h k l l' +
    gateJet3 q U h k l l'

/-- Exact, finite-order P-functional identity with simultaneous shape
and spectrum increments. No higher-order remainder. -/
theorem NDS_gate_exact_increment {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x y h k : GridIndex d → ℚ) (l l' : GridIndex d) :
    spectralGate q U (x+h) (y+k) l l' =
      spectralGate q U x y l l' + gateIncrement q U x y h k l l' := by
  unfold spectralGate gateIncrement gateJet1 gateJet2 gateJet3
  rw [NDS_maskFunctional_add]
  simp only [Pi.add_apply,map_add,map_mul]
  ring

/-- Cyclotomic divisibility accommodates discrete steps; first-order
annihilation alone is not required or sufficient when frequencies change. -/
theorem NDS_gate_preservation_iff {d : ℕ} (q : ℕ) (U : Finset (GridIndex d))
    (x y h k : GridIndex d → ℚ) (l l' : GridIndex d)
    (hold : cyclotomic q ℚ ∣ spectralGate q U x y l l') :
    cyclotomic q ℚ ∣ spectralGate q U (x+h) (y+k) l l' ↔
      cyclotomic q ℚ ∣ gateIncrement q U x y h k l l' := by
  rw [NDS_gate_exact_increment]
  constructor
  · intro hn
    have H := dvd_sub hn hold
    have he : spectralGate q U x y l l' + gateIncrement q U x y h k l l' -
        spectralGate q U x y l l' = gateIncrement q U x y h k l l' := by ring
    rwa [he] at H
  · exact dvd_add hold

def gateCheck {d : ℕ} (q : ℕ) (U A L : Finset (GridIndex d)) : Prop :=
  ∀ l ∈ U, ∀ l' ∈ U, l ≠ l' →
    cyclotomic q ℚ ∣ spectralGate q U (maskIndicator A) (maskIndicator L) l l'

/-- Exact equivalence with the off-diagonal finite spectral mask tests.
Equal cardinality and coordinate bounds remain explicit in gridCyclotomicPair. -/
theorem NDS_gateCheck_iff {d : ℕ} (q : ℕ) (U A L : Finset (GridIndex d))
    (hA : A ⊆ U) (hL : L ⊆ U) :
    gateCheck q U A L ↔
      ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → cyclotomic q ℚ ∣ gridMask q A l l' := by
  constructor
  · intro h l hl l' hl' hne
    have H := h l (hL hl) l' (hL hl') hne
    rw [spectralGate,NDS_maskFunctional_indicator q U A hA] at H
    simpa [maskIndicator,hl,hl'] using H
  · intro h l _ l' _ hne
    by_cases hl : l ∈ L
    · by_cases hl' : l' ∈ L
      · rw [spectralGate,NDS_maskFunctional_indicator q U A hA]
        simpa [maskIndicator,hl,hl'] using h l hl l' hl' hne
      · simp [spectralGate,maskIndicator,hl']
    · simp [spectralGate,maskIndicator,hl]

/-- Single finite algebraic acceptance test for the full simultaneous
indicator update. Both sides test actual arithmetic polynomial masks. -/
theorem NDS_gateCheck_discrete_update {d : ℕ} (q : ℕ)
    (U A L A' L' : Finset (GridIndex d)) (hold : gateCheck q U A L) :
    gateCheck q U A' L' ↔
      ∀ l ∈ U, ∀ l' ∈ U, l ≠ l' →
        cyclotomic q ℚ ∣ gateIncrement q U (maskIndicator A) (maskIndicator L)
          (maskIndicator A'-maskIndicator A) (maskIndicator L'-maskIndicator L) l l' := by
  have ha : maskIndicator A + (maskIndicator A'-maskIndicator A) =
      maskIndicator A' := by abel
  have hl : maskIndicator L + (maskIndicator L'-maskIndicator L) =
      maskIndicator L' := by abel
  constructor
  · intro hn l hu l' hu' hne
    apply (NDS_gate_preservation_iff q U _ _ _ _ l l' (hold l hu l' hu' hne)).mp
    rw [ha,hl]
    exact hn l hu l' hu' hne
  · intro hn l hu l' hu' hne
    have H := (NDS_gate_preservation_iff q U _ _ _ _ l l' (hold l hu l' hu' hne)).mpr
      (hn l hu l' hu' hne)
    rw [ha,hl] at H
    exact H

#print axioms NDS_maskFunctional_add
#print axioms NDS_maskFunctional_indicator
#print axioms NDS_gate_exact_increment
#print axioms NDS_gate_preservation_iff
#print axioms NDS_gateCheck_iff
#print axioms NDS_gateCheck_discrete_update

end NowhereDenseSpectralNative
