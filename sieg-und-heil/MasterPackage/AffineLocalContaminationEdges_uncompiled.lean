import MasterPackage.LocalPrimePowerSpacing_uncompiled
import MasterPackage.AffineFiniteWindowError_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.AffineLocalContaminationEdges_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineFiniteWindowError_uncompiled
open LocalPrimePowerSpacing_uncompiled

/-! UNCOMPILED. Apply the exponent/block estimate to the literal local
affine contamination. The square-root scale is a spacing parameter,
rather than a prefix loss. The actual local bound has quotient-block
lengths for each affine form. No asymptotic rate is assumed here. -/

theorem affine_eval_monotone (L : AffineForm) : Monotone L.eval := by
  intro n m hnm
  unfold AffineForm.eval
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hnm) _

theorem self_le_affine_eval (L : AffineForm) (hL : 0 < L.slope) (n : ℕ) :
    n ≤ L.eval n := by
  unfold AffineForm.eval
  have hh := Nat.mul_le_mul_right n (show 1 ≤ L.slope from hL)
  simp only [one_mul] at hh
  omega

theorem affine_localHigherPowerMass_le
    (L : AffineForm) (hL : 0 < L.slope) (R X : ℕ) :
    (∑ n ∈ Finset.Icc R X, higherPowerWeight (L.eval n)) ≤
      localHigherPowerMass (L.eval R) (L.eval X) := by
  classical
  have hinj := affine_eval_injective L hL
  have hsub : (Finset.Icc R X).image L.eval ⊆
      Finset.Icc (L.eval R) (L.eval X) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr
      ⟨affine_eval_monotone L hl, affine_eval_monotone L hu⟩
  calc
    _ = ∑ n ∈ (Finset.Icc R X).image L.eval, higherPowerWeight n :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ _ := by
      unfold localHigherPowerMass
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => higherPowerWeight_nonneg n)

def coordinateLocalPowerBound (L : AffineForm) (X Y q : ℕ) : ℝ :=
  (((Nat.log 2 (L.eval Y) + 1) *
      (L.eval Y / q + 1 - L.eval (X + 1) / q) : ℕ) : ℝ) *
        Real.log (L.eval Y : ℝ)

def localAffineContaminationEnvelope (S : FiniteAffineSystem) (X Y q : ℕ) : ℝ :=
  (Real.log (affineEnvelope S Y : ℝ)) ^ (S.forms.card - 1) *
    ∑ L ∈ S.forms, coordinateLocalPowerBound L X Y q

/-- Local loss controlled by the local higher-power mass of each form.
The global affine envelope is used solely to bound the OTHER factors. -/
theorem LOCAL_AFFINE_CONTAMINATION_COORDINATE_BOUND
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (X Y : ℕ) :
    affinePrimePowerContamination S (X + 1) Y ≤
      (Real.log (affineEnvelope S Y : ℝ)) ^ (S.forms.card - 1) *
        ∑ L ∈ S.forms, localHigherPowerMass (L.eval (X + 1)) (L.eval Y) := by
  classical
  let B : ℝ := Real.log (affineEnvelope S Y : ℝ)
  have hB : 0 ≤ B := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ affineEnvelope S Y from affineEnvelope_pos S Y))
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc (X + 1) Y)
      (L : AffineForm) (hL : L ∈ S.forms) :
      ArithmeticFunction.vonMangoldt (L.eval n) ≤ B := by
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    have hn0 : 0 < n := by omega
    have hLn : 0 < L.eval n := hn0.trans_le (self_le_affine_eval L (hSlopes L hL) n)
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hLn)
        (by exact_mod_cast (affine_eval_le_envelope S L hL n Y hnhi)))
  unfold affinePrimePowerContamination
  change _ ≤ B ^ (S.forms.card - 1) *
    ∑ L ∈ S.forms, localHigherPowerMass (L.eval (X + 1)) (L.eval Y)
  calc
    _ ≤ ∑ n ∈ Finset.Icc (X + 1) Y,
        B ^ (S.forms.card - 1) *
          (∑ L ∈ S.forms, higherPowerWeight (L.eval n)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact contaminationTerm_le_coordinate_sum S n B hB (hterm n hn)
    _ = B ^ (S.forms.card - 1) *
        (∑ L ∈ S.forms, ∑ n ∈ Finset.Icc (X + 1) Y,
          higherPowerWeight (L.eval n)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
      apply Finset.sum_le_sum
      intro L hL
      exact affine_localHigherPowerMass_le L (hSlopes L hL) (X + 1) Y

/-- Explicit local bound for any positive block length q with q^2 <= X+1.
For example one may take q = floor(sqrt(X+1)) for a sharper certificate. -/
theorem LOCAL_AFFINE_CONTAMINATION_ENVELOPE
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (X Y q : ℕ) (hXY : X < Y) (hq : 0 < q) (hSquare : q ^ 2 ≤ X + 1) :
    affinePrimePowerContamination S (X + 1) Y ≤
      localAffineContaminationEnvelope S X Y q := by
  apply (LOCAL_AFFINE_CONTAMINATION_COORDINATE_BOUND S hSlopes X Y).trans
  unfold localAffineContaminationEnvelope
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro L hL
    have hA := hSquare.trans (self_le_affine_eval L (hSlopes L hL) (X + 1))
    have hB : 1 ≤ L.eval Y :=
      (show 1 ≤ Y by omega).trans (self_le_affine_eval L (hSlopes L hL) Y)
    exact LOCAL_HIGHER_POWER_MASS_BOUND (L.eval (X + 1)) (L.eval Y) q hq hA hB
  · apply pow_nonneg
    exact Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ affineEnvelope S Y from affineEnvelope_pos S Y))

/-- Unlike a prefix subtraction, this exact mass bound only pays the
proper powers in the actual queried window. -/
theorem FINITE_PRIME_WINDOW_MASS_LOWER_LOCAL
    (S : FiniteAffineSystem) (σ : ℝ) (X Y : ℕ) (hXY : X ≤ Y) :
    σ * ((Y : ℝ) - (X : ℝ)) -
      affinePrefixError S σ X - affinePrefixError S σ Y -
      affinePrimePowerContamination S (X + 1) Y ≤
      affinePrimePatternMass S (X + 1) Y := by
  have hx : S.weightedCorrelation X - σ * (X : ℝ) ≤
      affinePrefixError S σ X := le_abs_self _
  have hy : -(S.weightedCorrelation Y - σ * (Y : ℝ)) ≤
      affinePrefixError S σ Y := neg_le_abs _
  have hsplit := weightedCorrelation_window_split S X Y hXY
  have hdecomp := affineTailWeightedMass_decomposition S (X + 1) Y
  linarith only [hx, hy, hsplit, hdecomp]

theorem FINITE_WINDOW_HIT_OF_LOCAL_ERROR_BUDGET
    (S : FiniteAffineSystem) (σ : ℝ) (X Y : ℕ) (hXY : X ≤ Y)
    (hMargin : affinePrefixError S σ X + affinePrefixError S σ Y +
        affinePrimePowerContamination S (X + 1) Y <
          σ * ((Y : ℝ) - (X : ℝ))) :
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  have hMass := FINITE_PRIME_WINDOW_MASS_LOWER_LOCAL S σ X Y hXY
  have hp : 0 < affinePrimePatternMass S (X + 1) Y := by linarith
  have hd := affineTailWeightedMass_decomposition S (X + 1) Y
  have hdom : affinePrimePowerContamination S (X + 1) Y <
      affineTailWeightedMass S (X + 1) Y := by linarith
  obtain ⟨n, hn, hnY, hPrime⟩ :=
    PRIME_POWER_DOMINATION_TO_PATTERN_IN_WINDOW S (X + 1) Y hdom
  exact ⟨n, lt_of_lt_of_le (Nat.lt_succ_self X) hn, hnY, hPrime⟩

theorem FINITE_WINDOW_HIT_OF_LOCAL_ENVELOPE
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ : ℝ) (X Y q : ℕ) (hXY : X < Y)
    (hq : 0 < q) (hSquare : q ^ 2 ≤ X + 1)
    (hMargin : affinePrefixError S σ X + affinePrefixError S σ Y +
        localAffineContaminationEnvelope S X Y q <
          σ * ((Y : ℝ) - (X : ℝ))) :
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  apply FINITE_WINDOW_HIT_OF_LOCAL_ERROR_BUDGET S σ X Y hXY.le
  have hCont := LOCAL_AFFINE_CONTAMINATION_ENVELOPE S hSlopes X Y q hXY hq hSquare
  linarith only [hMargin, hCont]

end MasterPackage.AffineLocalContaminationEdges_uncompiled
