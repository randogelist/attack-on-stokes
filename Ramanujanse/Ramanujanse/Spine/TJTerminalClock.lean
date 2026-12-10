import Ramanujanse.Spine.AN02Calibration
import Ramanujanse.Spine.TJArithmeticGap
import MethbokeAddon.WeakFouriermanB.MaximalFrontRestriction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
TJ04 and an exact real-time secant receiver.
The square-root terminal upper clock bound holds for every hypothetical
actual finite maximal front, with no monotonicity assumption.
A positive uniform secant lower gap is equivalent to terminal lower
production and hence SSCB using the actual calibrated canonical family.

This does not prove existence of a finite front, or the mixed
arithmetic-to-physical comparison TX01. The C1 localization argument
for the literal derivative-free complex Toeplitz forms remains a
separate native formalization obligation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set Filter SingularClosure MeasureTheory
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open LanglandsAssembly.PoissonLelongTopLevel
open scoped ENNReal Topology

namespace Ramanujanse
noncomputable section

def tjClock (u : Velocity) (t : ℝ) : ℝ :=
  (1 + physicalHalfEnstrophy (u t))⁻¹

def tjFlux (u : Velocity) (t : ℝ) : ℝ :=
  normalizedPhysicalProduction (u t)

theorem TJ_CLOCK_POS (u : Velocity) (t : ℝ) : 0 < tjClock u t :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (physicalHalfEnstrophy_nonneg _))

theorem TJ_CLOCK_LE_ONE (u : Velocity) (t : ℝ) : tjClock u t ≤ 1 := by
  have he := physicalHalfEnstrophy_nonneg (u t)
  have hd : 0 < 1 + physicalHalfEnstrophy (u t) := by linarith
  unfold tjClock
  rw [← one_div]
  exact (div_le_iff₀ hd).mpr (by linarith)

theorem TJ_CLOCK_DERIV
    (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ)
    (H : InitialClassicalFront 1 T a.val u p)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (tjClock u) (-tjFlux u t) t := by
  have h := (PHYSICAL_HALF_ENSTROPHY_HAS_DERIV a T u p H t ht).const_add 1
  have hd : 1 + physicalHalfEnstrophy (u t) ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (physicalHalfEnstrophy_nonneg _)).ne'
  have hi := h.inv hd
  change HasDerivAt (fun r : ℝ => (1 + physicalHalfEnstrophy (u r))⁻¹) _ t
  refine hi.congr_deriv ?_
  unfold tjFlux normalizedPhysicalProduction scaledPhysicalProduction
  simp only [one_mul, neg_div]

theorem TJ_CLOCK_SQUARE_DERIV
    (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ)
    (H : InitialClassicalFront 1 T a.val u p)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => tjClock u r ^ 2)
      (-2 * (physicalEnstrophyRate 1 (u t) / 2) /
        (1 + physicalHalfEnstrophy (u t))^3) t := by
  have hd : 1 + physicalHalfEnstrophy (u t) ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (physicalHalfEnstrophy_nonneg _)).ne'
  have h := (TJ_CLOCK_DERIV a u p T H t ht).pow 2
  change HasDerivAt (fun r : ℝ => tjClock u r ^ 2) _ t
  refine h.congr_deriv ?_
  norm_num [tjClock, tjFlux, normalizedPhysicalProduction, scaledPhysicalProduction] <;>
    field_simp [hd] <;> ring

/-- All positive-time slices of an actual finite maximal front obey the
square-root upper reciprocal clock estimate, without assuming SSCB. -/
theorem TJ_TERMINAL_CLOCK_BOUND
    (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ)
    (hT : 0 < T)
    (H : MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T)) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ioo (0 : ℝ) T,
      tjClock u t ^ 2 ≤ K * (T-t) := by
  have HF := maximal_classical_front_restrict_le 1 T a.val u p (ENNReal.ofReal T) H hT le_rfl
  obtain ⟨C, hC, hc⟩ := INITIAL_FRONT_PHYSICAL_ENSTROPHY_CUBIC
  let K : ℝ := 8*C
  have hK : 0 < K := by dsimp only [K]; positivity
  let d : ℝ → ℝ := fun t => -2 * (physicalEnstrophyRate 1 (u t) / 2) /
    (1+physicalHalfEnstrophy (u t))^3
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun r => tjClock u r ^ 2) (d t) t :=
    TJ_CLOCK_SQUARE_DERIV a u p T HF t ht
  have hrate (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : -K ≤ d t := by
    have hc' := (hc 1 T unitViscosity_pos a.val u p HF t ht).2
    simp only [one_pow, div_one, one_mul] at hc'
    have hZ := physicalLaplacianSquare_nonneg (u t)
    have hraw : physicalEnstrophyRate 1 (u t) ≤ C * physicalDissipation (u t)^3 := by
      nlinarith only [hc', hZ]
    let e := physicalHalfEnstrophy (u t)
    have he : 0 ≤ e := physicalHalfEnstrophy_nonneg _
    have hden : 0 < 1+e := add_pos_of_pos_of_nonneg zero_lt_one he
    have hD : physicalDissipation (u t) = 2*e := by
      dsimp only [e, physicalHalfEnstrophy]
      ring
    rw [hD] at hraw
    have hraw' : physicalEnstrophyRate 1 (u t) / 2 ≤ 4*C*e^3 := by
      nlinarith only [hraw]
    have hplus : e ≤ 1+e := by linarith
    have hpow : e^3 ≤ (1+e)^3 :=
      pow_le_pow_left₀ he hplus 3
    have hmax := hraw'.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4*C))
    change -(8*C) ≤ -2 * (physicalEnstrophyRate 1 (u t)/2)/(1+e)^3
    apply (le_div_iff₀ (pow_pos hden 3)).mpr
    nlinarith only [hmax]
  have hsec (t r : ℝ) (ht : 0 < t) (htr : t < r) (hr : r < T) :
      tjClock u t ^ 2 ≤ tjClock u r ^ 2 + K*(r-t) := by
    have hcont : ContinuousOn (fun s => tjClock u s ^ 2) (Icc t r) := by
      intro s hs
      exact (hderiv s ⟨ht.trans_le hs.1, hs.2.trans_lt hr⟩).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hEq⟩ := exists_hasDerivAt_eq_slope
      (fun z => tjClock u z ^ 2) d htr hcont
      (fun z hz => hderiv z ⟨ht.trans hz.1, hz.2.trans hr⟩)
    have h := hrate s ⟨ht.trans hs.1, hs.2.trans hr⟩
    rw [hEq] at h
    have hh := (le_div_iff₀ (sub_pos.mpr htr)).mp h
    nlinarith only [hh]
  refine ⟨K, hK, ?_⟩
  intro t ht
  apply le_of_not_gt
  intro hbad
  let gap : ℝ := tjClock u t^2 - K*(T-t)
  have hgap : 0 < gap := sub_pos.mpr hbad
  let s : ℝ := (t+T)/2
  have hts : t < s := by dsimp only [s]; linarith [ht.2]
  have hsT : s < T := by dsimp only [s]; linarith [ht.2]
  obtain ⟨r, hr, hlarge⟩ := FINITE_MAXIMAL_TAIL_ENSTROPHY_UNBOUNDED a u p T H s
    ⟨(ht.1.trans hts).le, hsT⟩ (1/gap)
  have htr : t < r := hts.trans_le hr.1
  have hq : tjClock u r < gap := by
    have hp : 0 < 1+physicalHalfEnstrophy (u r) :=
      add_pos_of_pos_of_nonneg zero_lt_one (physicalHalfEnstrophy_nonneg _)
    have hm := (div_lt_iff₀ hgap).mp hlarge
    unfold tjClock
    rw [← one_div]
    apply (div_lt_iff₀ hp).mpr
    calc
      1 < physicalHalfEnstrophy (u r) * gap := hm
      _ ≤ gap * (1+physicalHalfEnstrophy (u r)) := by nlinarith only [hgap]
  have hq2 : tjClock u r^2 < gap := by
    have hh := mul_le_mul_of_nonneg_right (TJ_CLOCK_LE_ONE u r) (TJ_CLOCK_POS u r).le
    have hsquare : tjClock u r^2 ≤ tjClock u r := by nlinarith only [hh]
    exact hsquare.trans_lt hq
  have h := hsec t r ht.1 htr hr.2
  have hcompare := mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le t) hK.le
  dsimp only [gap] at hq2
  nlinarith only [h, hcompare, hq2]

/-- A derivative-free positive lower slope on a terminal tail of an actual
finite maximal front. This formulation involves no canonical witness. -/
def TerminalSecantGap (delta : ℝ) : Prop :=
  0 < delta ∧ ∃ (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ),
    0 < T ∧ MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T) ∧
    ∃ s ∈ Ioo (0 : ℝ) T,
      ∀ x ∈ Ico s T, ∀ y ∈ Ico s T, x < y →
        delta*(y-x) ≤ tjClock u x - tjClock u y

theorem TJ_TERMINAL_RATE_IFF_SECANT (delta : ℝ) :
    TerminalLowerRate delta ↔ TerminalSecantGap delta := by
  constructor
  · intro h
    unfold TerminalLowerRate at h
    rcases h with ⟨hd, a, u, p, T, hT, H, s, hs, hflux⟩
    unfold TerminalSecantGap
    have HF := maximal_classical_front_restrict_le 1 T a.val u p (ENNReal.ofReal T) H hT le_rfl
    let s' : ℝ := (s+T)/2
    have hs' : s < s' := by dsimp only [s']; linarith [hs.2]
    have hs'T : s' < T := by dsimp only [s']; linarith [hs.2]
    have hs'0 : 0 < s' := hs.1.trans_lt hs'
    refine ⟨hd, a, u, p, T, hT, H, s', ⟨hs'0, hs'T⟩, ?_⟩
    intro x hx y hy hxy
    have hx0 : 0 < x := hs'0.trans_le hx.1
    have hcont : ContinuousOn (tjClock u) (Icc x y) := by
      intro t ht
      exact (TJ_CLOCK_DERIV a u p T HF t
        ⟨hx0.trans_le ht.1, ht.2.trans_lt hy.2⟩).continuousAt.continuousWithinAt
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (tjClock u) (fun t => -tjFlux u t)
      hxy hcont (fun t ht => TJ_CLOCK_DERIV a u p T HF t
        ⟨hx0.trans ht.1, ht.2.trans hy.2⟩)
    have hδ : delta ≤ tjFlux u t :=
      hflux t ⟨hs'.le.trans (hx.1.trans ht.1.le), ht.2.trans hy.2⟩
    have hneg : -tjFlux u t ≤ -delta := neg_le_neg hδ
    rw [he] at hneg
    have hh := (div_le_iff₀ (sub_pos.mpr hxy)).mp hneg
    nlinarith only [hh]
  · intro h
    unfold TerminalSecantGap at h
    rcases h with ⟨hd, a, u, p, T, hT, H, s, hs, hsec⟩
    unfold TerminalLowerRate
    have HF := maximal_classical_front_restrict_le 1 T a.val u p (ENNReal.ofReal T) H hT le_rfl
    let f : ℝ → ℝ := fun t => tjClock u t + delta*t
    have ha : AntitoneOn f (Ioo s T) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with he | hlt
      · rw [he]
      · have hh := hsec x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩ hlt
        dsimp only [f]
        nlinarith only [hh]
    let s' : ℝ := (s+T)/2
    have hs' : s < s' := by dsimp only [s']; linarith [hs.2]
    have hs'T : s' < T := by dsimp only [s']; linarith [hs.2]
    refine ⟨hd, a, u, p, T, hT, H, s', ⟨(hs.1.trans hs').le, hs'T⟩, ?_⟩
    intro t ht
    have ht' : t ∈ Ioo s T := ⟨hs'.trans_le ht.1, ht.2⟩
    have ht0 : 0 < t := hs.1.trans ht'.1
    have hd' : HasDerivAt f (-tjFlux u t + delta) t := by
      have hh := (TJ_CLOCK_DERIV a u p T HF t ⟨ht0, ht.2⟩).fun_add
        ((hasDerivAt_id t).const_mul delta)
      simpa only [f, id_eq, mul_one] using hh
    have hnon := ha.derivWithin_nonpos (x := t)
    rw [hd'.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht')] at hnon
    change delta ≤ tjFlux u t
    linarith only [hnon]

theorem TJ_UNIT_STOPPED_IFF_POSITIVE_SECANT :
    StoppedCommutatorBound 1 ↔ ∃ delta : ℝ, TerminalSecantGap delta := by
  constructor
  · intro h
    obtain ⟨delta, hd⟩ := (TERMINAL_RATE_IFF_UNIT_STOPPED SMOOTH_SLAB_CALIBRATION).mpr h
    exact ⟨delta, (TJ_TERMINAL_RATE_IFF_SECANT delta).mp hd⟩
  · rintro ⟨delta, hd⟩
    exact (TERMINAL_RATE_IFF_UNIT_STOPPED SMOOTH_SLAB_CALIBRATION).mp
      ⟨delta, (TJ_TERMINAL_RATE_IFF_SECANT delta).mpr hd⟩

/-- Pure finite-form comparison receiver, retaining the mixed comparison
as an explicit hypothesis. It does not assert a physical form realization. -/
theorem TJ_MIXED_HALF_FORM_GAP (S : SatakeDatum)
    (hu : tjQuarterUpper S) (hd : tjQuarterDual S)
    (eta : ℝ) (hη : 0 < eta) (Q : ℕ → (ℕ → ℂ) → ℝ)
    (hcomp : ∀ m a, eta*tjArithmeticForm S (1/2) m a ≤ Q m a) :
    ∀ m a, (eta/3)*tjEnergy m a ≤ Q m a := by
  intro m a
  calc
    _ = eta*((1/3 : ℝ)*tjEnergy m a) := by ring
    _ ≤ eta*tjArithmeticForm S (1/2) m a :=
      mul_le_mul_of_nonneg_left (TJ_ARITHMETIC_HALF_SMOOTHED_BOUNDS S hu hd m a).1 hη.le
    _ ≤ _ := hcomp m a

end
end Ramanujanse
