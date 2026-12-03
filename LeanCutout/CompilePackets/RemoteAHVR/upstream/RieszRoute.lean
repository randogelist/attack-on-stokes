import Mathlib
import Lib.Analytic.Landau.PolarLandau
import NativeGRHHVR

/-! Independent compiler test of the route from a finite prime sum to the HVR
Dirichlet GRH endpoint. The necessary Probe declarations and the fixed-modulus
SignedLandau proof are included below so this module can run even if another
stage fails. The polar identity and the cofinal arithmetic rate are explicit
hypotheses of the final theorem. -/

set_option maxHeartbeats 4000000

noncomputable section

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace NativePrimeProbe

/-- Ordinary primes in the residue class of one, with the usual logarithmic weight. -/
def primeWeight (M n : ℕ) : ℝ :=
  if n.Prime ∧ n % M = 1 % M then Real.log (n : ℝ) else 0

def classTheta (M : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, primeWeight M n

/-- The finite weighted prime sum at cutoff X. -/
def rieszPrimeSum (M : ℕ) (σ X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, ((X / (n : ℝ)) ^ σ - 1) * primeWeight M n

/-- Abel summation identifies the actual finite prime sum with a single weighted theta integral. -/
theorem riesz_eq_integral (M : ℕ) (σ X : ℝ) (hX : 0 < X) :
    rieszPrimeSum M σ X =
      σ * X ^ σ * ∫ t in Set.Ioc 1 X, t ^ (-σ - 1) * classTheta M t := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) X,
      DifferentiableAt ℝ (fun u : ℝ => u ^ (-σ)) t := by
    intro t ht
    have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hpos.ne')).differentiableAt
  have hi : IntegrableOn (deriv (fun t : ℝ => t ^ (-σ))) (Set.Icc 1 X) := by
    rw [Real.deriv_rpow_const']
    refine ContinuousOn.integrableOn_Icc ?_
    intro t ht
    have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const t (-σ - 1)
      (Or.inl hpos.ne'))).continuousWithinAt
  have ha :
      (∑ n ∈ Finset.Icc 0 ⌊X⌋₊, (n : ℝ) ^ (-σ) * primeWeight M n) =
        X ^ (-σ) * classTheta M X -
          (-σ) * ∫ t in Set.Ioc 1 X, t ^ (-σ - 1) * classTheta M t := by
    have h := sum_mul_eq_sub_integral_mul₀ (primeWeight M)
      (f := fun t : ℝ => t ^ (-σ)) (by simp [primeWeight]) X hd hi
    simpa only [classTheta, Real.deriv_rpow_const, mul_assoc,
      MeasureTheory.integral_const_mul] using h
  have hsplit : rieszPrimeSum M σ X =
      X ^ σ * (∑ n ∈ Finset.Icc 0 ⌊X⌋₊, (n : ℝ) ^ (-σ) * primeWeight M n) -
      classTheta M X := by
    unfold rieszPrimeSum classTheta
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.div_rpow hX.le (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
    simp only [div_eq_mul_inv]
    ring
  rw [hsplit, ha, Real.rpow_neg hX.le]
  field_simp [(Real.rpow_pos_of_pos hX σ).ne'] <;> ring

/-- Normalization giving limit 1/phi(M) if a fixed-modulus PNT is supplied. -/
def normalizedRiesz (M : ℕ) (σ X : ℝ) : ℝ :=
  rieszPrimeSum M σ X / ((σ / (1 - σ)) * X)

/-- Equivalent forms of the proposed lower bound, for every positive cutoff.
An arithmetic proof must still establish one of the two inequalities. -/
theorem rate_iff_primeLower (M : ℕ) (σ X μ C : ℝ)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hX : 0 < X) :
    (μ - C * X ^ (σ - 1) ≤ normalizedRiesz M σ X) ↔
    (σ / (1 - σ) * (μ * X - C * X ^ σ) ≤ rieszPrimeSum M σ X) := by
  have hscale : 0 < σ / (1 - σ) * X :=
    mul_pos (div_pos hσ (sub_pos.mpr hσ1)) hX
  have heq : (μ - C * X ^ (σ - 1)) * (σ / (1 - σ) * X) =
      σ / (1 - σ) * (μ * X - C * X ^ σ) := by
    rw [Real.rpow_sub hX σ 1, Real.rpow_one]
    field_simp [hX.ne', (sub_pos.mpr hσ1).ne'] <;> ring
  rw [normalizedRiesz, le_div_iff₀ hscale, heq]

end NativePrimeProbe
end

/-! Fixed-modulus analytic step for signed prime deficits. -/

noncomputable section

namespace GRHReorg.SignedLandau

open DirichletCharacter Filter MeasureTheory

/-- Prime-power Chebyshev sum for the class of 1, including modulus 1. -/
def classPsi (M : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    if n % M = 1 % M then ArithmeticFunction.vonMangoldt n else 0

/-- The weighted signed deficit integrated up to exp(v). -/
def primitive (M : ℕ) (σ v : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..Real.exp v,
    (t / (Nat.totient M : ℝ) - classPsi M t) * t ^ (-1 - σ)

/-- Sum of zero multiplicities of the pole-removed Dirichlet L-functions at one level. -/
def mass (M : ℕ) [NeZero M] (s : ℂ) : ℕ :=
  ∑ χ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL χ) s

def residue (M : ℕ) [NeZero M] (σ : ℝ) (w : ℂ) : ℂ :=
  (mass M (w + σ) : ℂ) / Nat.totient M / (w + σ) / w

/-- Polar continuation and the concrete residues for the transform of the signed primitive. -/
def PolarIdentity (M : ℕ) [NeZero M] (σ : ℝ) : Prop :=
  IsPolar (fun v ↦ Real.exp (-v) * primitive M σ v) (residue M σ)

def BoundedPrimitive (M : ℕ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ v : ℝ in atTop, primitive M σ v ≤ C

private theorem residue_real_nonneg (M : ℕ) [NeZero M] {σ x : ℝ}
    (hσ : 0 ≤ σ) (hx : 0 < x) : 0 ≤ (residue M σ (x : ℂ)).re := by
  have hcast : residue M σ (x : ℂ) =
      (((mass M ((x : ℂ) + σ) : ℝ) / Nat.totient M / (x + σ) / x : ℝ) : ℂ) := by
    simp only [residue, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [hcast, Complex.ofReal_re]
  positivity

/-- All characters at a fixed modulus are zero-free to the right of σ once the
explicit polar identity and the upper bound for the signed primitive are supplied. -/
theorem right_nonvanishing {M : ℕ} [NeZero M] {σ : ℝ} (hσ : 0 ≤ σ)
    (hp : PolarIdentity M σ) (hb : BoundedPrimitive M σ)
    (χ : DirichletCharacter ℂ M) (s : ℂ) (hs : σ < s.re) (hs1 : s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  classical
  intro hz
  have he : entireL χ s = 0 := by
    by_cases hc : χ = 1
    · subst χ
      rw [entireL, if_pos rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_eq_zero_of_right _ hz
    · simpa only [entireL, if_neg hc] using hz
  have hord : 0 < analyticOrderNatAt (entireL χ) s :=
    Nat.pos_of_ne_zero (fun h ↦ ((tendsto_sub_mul_logDeriv_entireL χ).1.mp h) he)
  have hm : 0 < mass M s := hord.trans_le
    (Finset.single_le_sum (f := fun ξ : DirichletCharacter ℂ M ↦ analyticOrderNatAt (entireL ξ) s)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ χ))
  let β := (s.re - σ) / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hgap : β < (s - (σ : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    dsimp [β]
    linarith
  obtain ⟨C, hC⟩ := hb
  have growth : ∀ᶠ v : ℝ in atTop,
      Real.exp (-v) * primitive M σ v ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [hC, eventually_ge_atTop (C / β)] with v hD hv
    have hCv : C ≤ β * v := by
      simpa [mul_comm] using (div_le_iff₀ hβ).mp hv
    have hE : primitive M σ v ≤ Real.exp (β * v) :=
      hD.trans (hCv.trans ((by linarith : β * v ≤ β * v + 1).trans (Real.add_one_le_exp _)))
    calc
      _ ≤ Real.exp (-v) * Real.exp (β * v) := mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  have hr := IsPolar.landau hp hβ
    (fun x hx ↦ residue_real_nonneg M hσ (hβ.trans hx)) growth hgap
  have hmass : (mass M s : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hphi : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (Nat.totient M)
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    simp at hs
    linarith
  have hw : s - (σ : ℂ) ≠ 0 := by
    intro h
    have e := congrArg Complex.re (sub_eq_zero.mp h)
    simp at e
    linarith
  unfold residue at hr
  rw [sub_add_cancel] at hr
  exact (div_ne_zero (div_ne_zero (div_ne_zero hmass hphi) hs0) hw) hr

end GRHReorg.SignedLandau

end

noncomputable section

namespace NativePrimeBridge

open Filter MeasureTheory DirichletCharacter GRHReorg.SignedLandau NativePrimeProbe
open scoped BigOperators Topology

private lemma primeWeight_nonneg (M n : ℕ) : 0 ≤ primeWeight M n := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  · exact le_rfl

private lemma classTheta_mono (M : ℕ) : Monotone (classTheta M) := by
  intro x y h
  unfold classTheta
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h))
    (fun n _ _ => primeWeight_nonneg M n)

private lemma classPsi_mono (M : ℕ) : Monotone (classPsi M) := by
  intro x y h
  unfold classPsi
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h))
  intro n _ _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem ordinary_primes_le_prime_powers (M : ℕ) (x : ℝ) :
    classTheta M x ≤ classPsi M x := by
  classical
  unfold classTheta classPsi
  have hset : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 ⌊x⌋₊)]
  have hz : primeWeight M 0 = 0 := by simp [primeWeight]
  rw [hz, zero_add]
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : n.Prime
  · simp [primeWeight, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · by_cases hr : n % M = 1 % M <;>
      simp [primeWeight, hn, hr, ArithmeticFunction.vonMangoldt_nonneg]

/-- Exact finite-sum version of the one-sided arithmetic rate; C may depend on M and σ. -/
def FiniteLower (M : ℕ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
    σ * X ^ σ * ((X ^ (1 - σ) - 1) / (1 - σ) / (Nat.totient M : ℝ) - C)
      ≤ rieszPrimeSum M σ X

/-- One-sided rate for the normalized ordinary-prime average at a fixed modulus. -/
def NormalizedRate (M : ℕ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
    1 / (Nat.totient M : ℝ) - C * X ^ (σ - 1) ≤ normalizedRiesz M σ X

theorem finiteLower_of_normalizedRate (M : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (h : NormalizedRate M σ) : FiniteLower M σ := by
  obtain ⟨C, hC⟩ := h
  let μ : ℝ := 1 / (Nat.totient M : ℝ)
  refine ⟨(C - μ) / (1 - σ), ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with X hXrate hX
  have hr := (rate_iff_primeLower M σ X μ C hσ hσ1 hX).mp hXrate
  have hp : X ^ σ * X ^ (1 - σ) = X := by
    rw [← Real.rpow_add hX, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
  calc
    _ = σ / (1 - σ) * (μ * (X ^ σ * X ^ (1 - σ)) - C * X ^ σ) := by
      dsimp [μ]
      ring
    _ ≤ _ := by rw [hp]; exact hr

private lemma main_mass (M : ℕ) {σ X : ℝ} (hσ1 : σ < 1) (hX : 1 ≤ X) :
    (∫ t in (1 : ℝ)..X, t / (Nat.totient M : ℝ) * t ^ (-1 - σ)) =
      (X ^ (1 - σ) - 1) / (1 - σ) / (Nat.totient M : ℝ) := by
  calc
    _ = ∫ t in (1 : ℝ)..X, t ^ (-σ) / (Nat.totient M : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hX] at ht
      have hpos : 0 < t := zero_lt_one.trans_le ht.1
      have he : t ^ (-1 - σ) * t = t ^ (-σ) := by
        rw [← Real.rpow_add_one hpos.ne', show -1 - σ + 1 = -σ by ring]
      calc
        _ = (t ^ (-1 - σ) * t) / (Nat.totient M : ℝ) := by ring
        _ = _ := by rw [he]
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith : -1 < -σ))]
      rw [Real.one_rpow, show -σ + 1 = 1 - σ by ring]

/-- The finite lower bound controls the actual signed prime-power primitive. -/
theorem boundedPrimitive_of_finiteLower (M : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (h : FiniteLower M σ) : BoundedPrimitive M σ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop (0 : ℝ)] with v hv hv0
  let X := Real.exp v
  have hX : 1 ≤ X := by simpa [X] using (Real.exp_le_exp.mpr hv0)
  have hpos : 0 < X := zero_lt_one.trans_le hX
  let w := fun t : ℝ => t ^ (-1 - σ)
  have hw : ContinuousOn w (Set.uIcc 1 X) := by
    rw [Set.uIcc_of_le hX]
    intro t ht
    exact (Real.continuousAt_rpow_const t (-1 - σ) (.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hm : IntervalIntegrable (fun t : ℝ => t / (Nat.totient M : ℝ) * w t) volume 1 X :=
    (((continuous_id.div_const _).continuousOn).mul hw).intervalIntegrable
  have hψ : IntervalIntegrable (fun t : ℝ => classPsi M t * w t) volume 1 X :=
    (classPsi_mono M).intervalIntegrable.mul_continuousOn hw
  have hθ : IntervalIntegrable (fun t : ℝ => w t * classTheta M t) volume 1 X :=
    (classTheta_mono M).intervalIntegrable.continuousOn_mul hw
  have hcmp : (∫ t in (1 : ℝ)..X, w t * classTheta M t) ≤
      ∫ t in (1 : ℝ)..X, classPsi M t * w t := by
    apply intervalIntegral.integral_mono_on hX hθ hψ
    intro t ht
    rw [mul_comm (w t)]
    exact mul_le_mul_of_nonneg_right (ordinary_primes_le_prime_powers M t)
      (Real.rpow_nonneg (zero_le_one.trans ht.1) _)
  have hid : rieszPrimeSum M σ X = (σ * X ^ σ) * ∫ t in (1 : ℝ)..X, w t * classTheta M t := by
    rw [intervalIntegral.integral_of_le hX]
    simpa only [w, show -1 - σ = -σ - 1 by ring] using riesz_eq_integral M σ X hpos
  change σ * X ^ σ * (_ - C) ≤ rieszPrimeSum M σ X at hv
  rw [hid] at hv
  have hlow := (mul_le_mul_iff_right₀ (mul_pos hσ (Real.rpow_pos_of_pos hpos σ))).mp hv
  change (∫ t in (1 : ℝ)..X, (t / (Nat.totient M : ℝ) - classPsi M t) * w t) ≤ C
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hm hψ]
  change (∫ t in (1 : ℝ)..X, t / (Nat.totient M : ℝ) * t ^ (-1 - σ)) - _ ≤ C
  rw [main_mass M hσ1 hX]
  linarith only [hlow, hcmp]

def sigma (j : ℕ) : ℝ := 1 / 2 + 1 / (j : ℝ)

local instance (j : ℕ) : NeZero j.factorial := ⟨Nat.factorial_ne_zero j⟩

def PolarAtFactorials : Prop := ∀ j : ℕ, 3 ≤ j → PolarIdentity j.factorial (sigma j)

def CofinalFiniteLower : Prop := ∀ b : ℕ, ∃ j : ℕ, b ≤ j ∧ 3 ≤ j ∧ FiniteLower j.factorial (sigma j)

theorem right_nonvanishing_of_finiteLower (hp : PolarAtFactorials) (hb : CofinalFiniteLower)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (s.re - 1 / 2))
  obtain ⟨j, hlevel, hj, hC⟩ := hb (max q n)
  have hqj : q ≤ j := (le_max_left q n).trans hlevel
  have hnj : n ≤ j := (le_max_right q n).trans hlevel
  have hnj' : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnj
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hdiff : 0 < s.re - 1 / 2 := by linarith
  have hmul : 1 < (j : ℝ) * (s.re - 1 / 2) := (div_lt_iff₀ hdiff).mp (hn.trans_le hnj')
  have hrecip : 1 / (j : ℝ) < s.re - 1 / 2 := (div_lt_iff₀ hjpos).mpr (by
    simpa only [mul_comm] using hmul)
  have hgap : sigma j < s.re := by unfold sigma; linarith
  have hdiv : q ∣ j.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero (NeZero.ne q)) hqj
  have hlift : DirichletCharacter.LFunction (χ.changeLevel hdiv) s = 0 := by
    rw [DirichletCharacter.LFunction_changeLevel hdiv χ (.inr hs1), hz, zero_mul]
  have hσ : 0 < sigma j := by unfold sigma; positivity
  have hrecip2 : 1 / (j : ℝ) < 1 / 2 := by
    apply (div_lt_iff₀ hjpos).mpr
    have hjreal : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hσ1 : sigma j < 1 := by unfold sigma; linarith
  exact (right_nonvanishing hσ.le (hp j hj) (boundedPrimitive_of_finiteLower _ hσ hσ1 hC)
    (χ.changeLevel hdiv) s hgap hs1) hlift

theorem hvr_GRH_of_finiteLower (hp : PolarAtFactorials) (hb : CofinalFiniteLower) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply NativeGRHHVR.textbookGRH_of_slitZeroFree
  apply NativeGRHHVR.slitZeroFree_of_primitiveRightNonvanishing
  intro q _ χ _ s hs hlt
  exact right_nonvanishing_of_finiteLower hp hb q χ s hs
    (fun he => (ne_of_lt hlt) (by simp [he]))

/-- Cofinal factorial-level version of the normalized HVR smoothing target. -/
def CofinalNormalizedRate : Prop :=
  ∀ b : ℕ, ∃ j : ℕ, b ≤ j ∧ 3 ≤ j ∧ NormalizedRate j.factorial (sigma j)

theorem hvr_GRH_of_normalizedRate (hp : PolarAtFactorials) (hr : CofinalNormalizedRate) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply hvr_GRH_of_finiteLower hp
  intro b
  obtain ⟨j, hb, hj, hrate⟩ := hr b
  have hjreal : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjrecip : 1 / (j : ℝ) < 1 / 2 := (div_lt_iff₀ hjpos).mpr (by linarith)
  have hs : 0 < sigma j := by unfold sigma; positivity
  have hs1 : sigma j < 1 := by unfold sigma; linarith
  exact ⟨j, hb, hj, finiteLower_of_normalizedRate _ hs hs1 hrate⟩

end NativePrimeBridge

#print axioms NativePrimeBridge.ordinary_primes_le_prime_powers
#print axioms NativePrimeBridge.boundedPrimitive_of_finiteLower
#print axioms NativePrimeBridge.right_nonvanishing_of_finiteLower
#print axioms NativePrimeBridge.hvr_GRH_of_finiteLower

#print axioms NativePrimeBridge.finiteLower_of_normalizedRate
#print axioms NativePrimeBridge.hvr_GRH_of_normalizedRate
