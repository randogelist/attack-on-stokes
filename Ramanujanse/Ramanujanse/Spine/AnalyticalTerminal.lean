import Ramanujanse.Spine.FixedLevels
import MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound
import MethbokeAddon.WeakFouriermanB.StrongContinuation
import MethbokeAddon.WeakFouriermanB.LocalTimeTranslation
import MethbokeAddon.WeakFouriermanB.HomogeneousBudget
import MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Analytical route through actual maximal classical fronts, not a prescribed
cutoff cascade. SmoothSlabCalibration is the explicit general PDE adapter.
Local existence, continuation, time translation and the native stopped
predicate use the existing project source.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open scoped ENNReal

namespace Ramanujanse

noncomputable section

def physicalHalfEnstrophy (v : Field) : ℝ := physicalDissipation v / 2

def scaledPhysicalProduction (b : ℝ) (v : Field) : ℝ :=
  b * (physicalEnstrophyRate 1 v / 2) /
    (b + physicalHalfEnstrophy v) ^ 2

def normalizedPhysicalProduction (v : Field) : ℝ :=
  scaledPhysicalProduction 1 v

theorem physicalHalfEnstrophy_nonneg (v : Field) :
    0 ≤ physicalHalfEnstrophy v := by
  have hv : 0 ≤ physicalDissipation v :=
    MeasureTheory.integral_nonneg (gradientSquareDensity_nonneg v)
  unfold physicalHalfEnstrophy
  exact div_nonneg hv (by norm_num)

theorem PHYSICAL_HALF_ENSTROPHY_HAS_DERIV
    (a : SmoothDatum) (T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront 1 T a.val u p)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => physicalHalfEnstrophy (u r))
      (physicalEnstrophyRate 1 (u t) / 2) t := by
  unfold physicalHalfEnstrophy
  exact (initial_front_physicalEnstrophy_hasDerivAt
    1 T a.val u p H t ht).div_const (2 : ℝ)

/-- General convergence on every compact smooth slab of the literal
canonical paths. No singularity or arithmetic-dependent witness is assumed.
Native high-Sobolev convergence sufficient for this adapter remains open
as a formal derivation in this package. -/
def SmoothSlabCalibration : Prop :=
  ∀ (a : SmoothDatum) (T : ℝ) (u : Velocity) (p : Pressure),
    InitialClassicalFront 1 T a.val u p →
    ∀ S : ℝ, 0 ≤ S → S < T →
    ∀ b eps : ℝ, 0 < b → 0 < eps →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ t ∈ Icc (0 : ℝ) S,
        |canonicalEnstrophy 1 unitViscosity_pos a n t -
          physicalHalfEnstrophy (u t)| < eps ∧
        |canonicalDrift 1 unitViscosity_pos a b n t +
          scaledPhysicalProduction b (u t)| < eps

/-- Positive eventual lower rate at a finite maximal classical lifetime.
No stopped Galerkin witness occurs in this definition. -/
def TerminalLowerRate (delta : ℝ) : Prop :=
  0 < delta ∧ ∃ (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ),
    0 < T ∧ MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T) ∧
    ∃ s ∈ Ico (0 : ℝ) T,
      ∀ t ∈ Ico s T, delta ≤ normalizedPhysicalProduction (u t)

/-- Earlier compact pieces are bounded by smoothness; a bounded terminal
tail and mean-zero Poincare would contradict native H1 continuation. -/
theorem FINITE_MAXIMAL_TAIL_ENSTROPHY_UNBOUNDED
    (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ)
    (H : MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T))
    (s : ℝ) (hs : s ∈ Ico (0 : ℝ) T) (M : ℝ) :
    ∃ t ∈ Ico s T, M < physicalHalfEnstrophy (u t) := by
  classical
  by_contra hn
  have htail : ∀ t ∈ Ico s T, physicalHalfEnstrophy (u t) ≤ M := by
    intro t ht
    apply le_of_not_gt
    intro hlarge
    exact hn ⟨t, ht, hlarge⟩
  let S : ℝ := (s + T) / 2
  have hsT : s < T := hs.2
  have hsS : s < S := by dsimp only [S]; linarith only [hsT]
  have hST : S < T := by dsimp only [S]; linarith only [hsT]
  have hS : 0 < S := hs.1.trans_lt hsS
  have HF := H.finite_front S hS
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hS.le).mpr hST)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) s)).exists_bound_of_continuousOn
    (initial_physicalDissipation_continuousOn_Icc
      u S HF.velocity_smooth s hsS)
  let B : ℝ := max (C / 2) M
  have htop : ENNReal.ofReal T = ⊤ := by
    apply maximal_classical_lifetime_eq_top_of_uniform_H1
      1 (4 * B) a.val u p (ENNReal.ofReal T) unitViscosity_pos H
    intro t ht htmax
    have htT : t < T :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp htmax
    let V : ℝ := (t + T) / 2
    have htV : t < V := by dsimp only [V]; linarith only [htT]
    have hVT : V < T := by dsimp only [V]; linarith only [htT]
    have hV : 0 < V := ht.trans_lt htV
    have HV := H.finite_front V hV
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hV.le).mpr hVT)
    have hdata := initial_front_smooth_slices 1 V a.val u p HV t ⟨ht, htV⟩
    have he := smooth_periodic_meanZero_energy_le_dissipation
      (u t) hdata.smooth hdata.periodic hdata.mean_zero
    have hd : physicalHalfEnstrophy (u t) ≤ B := by
      by_cases hts : t ≤ s
      · have hCt : |physicalDissipation (u t)| ≤ C := by
          simpa only [Real.norm_eq_abs] using hC t ⟨ht, hts⟩
        have hDt := (le_abs_self _).trans hCt
        have hhalf : physicalHalfEnstrophy (u t) ≤ C / 2 := by
          unfold physicalHalfEnstrophy
          linarith only [hDt]
        exact hhalf.trans (show C / 2 ≤ B from le_max_left _ _)
      · exact (htail t ⟨(lt_of_not_ge hts).le, htT⟩).trans
          (show M ≤ B from le_max_right _ _)
    change physicalDissipation (u t) / 2 ≤ B at hd
    change physicalEnergy (u t) + physicalDissipation (u t) ≤ 4 * B
    linarith only [he, hd]
  exact ENNReal.ofReal_ne_top htop

/-- A positive rate at any reciprocal scale implies a uniformly positive
rate at unit scale. -/
theorem PHYSICAL_RATE_TO_UNIT
    (v : Field) (b gamma : ℝ) (hb : 0 < b) (hg : 0 < gamma)
    (hp : gamma ≤ scaledPhysicalProduction b v) :
    gamma * (min b 1) ^ 2 / b ≤ normalizedPhysicalProduction v := by
  let e : ℝ := physicalHalfEnstrophy v
  let r : ℝ := physicalEnstrophyRate 1 v / 2
  let c : ℝ := min b 1
  have he : 0 ≤ e := physicalHalfEnstrophy_nonneg v
  have hc : 0 < c := lt_min hb zero_lt_one
  have h1e : 0 < 1 + e := add_pos_of_pos_of_nonneg zero_lt_one he
  have hbe : 0 < b + e := add_pos_of_pos_of_nonneg hb he
  have hcomp : c * (1 + e) ≤ b + e := by
    calc
      c * (1 + e) = c + c * e := by ring
      _ ≤ b + 1 * e := add_le_add (min_le_left b 1)
        (mul_le_mul_of_nonneg_right (min_le_right b 1) he)
      _ = b + e := by ring
  have hsq : (c * (1 + e)) ^ 2 ≤ (b + e) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc.le h1e.le) hcomp 2
  change gamma ≤ b * r / (b + e) ^ 2 at hp
  have hr := (le_div_iff₀ (pow_pos hbe 2)).mp hp
  have hle : gamma * (c * (1 + e)) ^ 2 ≤ b * r :=
    (mul_le_mul_of_nonneg_left hsq hg.le).trans hr
  have hdiv : gamma * c ^ 2 * (1 + e) ^ 2 / b ≤ r := by
    apply (div_le_iff₀ hb).mpr
    calc
      gamma * c ^ 2 * (1 + e) ^ 2 =
          gamma * (c * (1 + e)) ^ 2 := by ring
      _ ≤ b * r := hle
      _ = r * b := by ring
  change gamma * c ^ 2 / b ≤ 1 * r / (1 + e) ^ 2
  simp only [one_mul]
  apply (le_div_iff₀ (pow_pos h1e 2)).mpr
  calc
    gamma * c ^ 2 / b * (1 + e) ^ 2 =
        gamma * c ^ 2 * (1 + e) ^ 2 / b := by ring
    _ ≤ r := hdiv

/-- Translate an actual positive-rate tail, use compact-slab convergence
at each fixed level, then apply the native diagonal receiver. -/
theorem UNIT_STOPPED_OF_TERMINAL_RATE
    (cal : SmoothSlabCalibration) (delta : ℝ)
    (h : TerminalLowerRate delta) : StoppedCommutatorBound 1 := by
  classical
  unfold TerminalLowerRate at h
  rcases h with ⟨hd, a, u, p, T, hT, H, s, hs, hrate⟩
  have hsT : s < T := hs.2
  let V : ℝ := (s + T) / 2
  have hsV : s < V := by dsimp only [V]; linarith only [hsT]
  have hVT : V < T := by dsimp only [V]; linarith only [hsT]
  have hV : 0 < V := hs.1.trans_lt hsV
  have HV := H.finite_front V hV
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hV.le).mpr hVT)
  let a' : SmoothDatum := ⟨u s,
    initial_front_smooth_slices 1 V a.val u p HV s ⟨hs.1, hsV⟩⟩
  let gamma : ℝ := delta / 2
  have hg : 0 < gamma := div_pos hd (by norm_num)
  apply UNIT_STOPPED_OF_FIXED_LEVELS a' gamma hg
  unfold FixedLevelBound
  intro m
  obtain ⟨r, hr, hbig⟩ := FINITE_MAXIMAL_TAIL_ENSTROPHY_UNBOUNDED
    a u p T H s hs ((m : ℝ) + 1)
  have hrT : r < T := hr.2
  have hsrle : s ≤ r := hr.1
  let S : ℝ := (r + T) / 2
  have hrS : r < S := by dsimp only [S]; linarith only [hrT]
  have hST : S < T := by dsimp only [S]; linarith only [hrT]
  have hS : 0 < S := (hs.1.trans hsrle).trans_lt hrS
  have HF := H.finite_front S hS
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hS.le).mpr hST)
  have Hshift : InitialClassicalFront 1 (S - s) a'.val
      (fun t => u (s + t)) (fun t => p (s + t)) :=
    initial_front_time_translate 1 S s a.val u p HF hs.1
  have hslab : 0 ≤ r - s := sub_nonneg.mpr hr.1
  let eps : ℝ := min gamma (physicalHalfEnstrophy (u r) - ((m : ℝ) + 1))
  have heps : 0 < eps := lt_min hg (sub_pos.mpr hbig)
  obtain ⟨n₀, hn₀⟩ := cal a' (S - s)
    (fun t => u (s + t)) (fun t => p (s + t)) Hshift
    (r - s) hslab (sub_lt_sub_right hrS s) 1 eps zero_lt_one heps
  refine ⟨n₀, ?_⟩
  intro n hn t ht
  have hx := (hn₀ n hn (r - s) ⟨hslab, le_rfl⟩).1
  have hsr : s + (r - s) = r := by ring
  change |canonicalEnstrophy 1 unitViscosity_pos a' n (r - s) -
    physicalHalfEnstrophy (u (s + (r - s)))| < eps at hx
  rw [hsr] at hx
  have hleft := (abs_lt.mp hx).1
  have hlarge : (m : ℝ) + 1 <
      canonicalEnstrophy 1 unitViscosity_pos a' n (r - s) := by
    have hepsle : eps ≤ physicalHalfEnstrophy (u r) - ((m : ℝ) + 1) :=
      min_le_right _ _
    linarith only [hepsle, hleft]
  have htle : t ≤ r - s := by
    apply le_of_not_gt
    intro hlate
    exact (not_lt_of_ge hlarge.le)
      (ht.2.2 (r - s) hslab hlate.le)
  have ht0 : 0 ≤ t := ht.1
  have hclose := (hn₀ n hn t ⟨ht0, htle⟩).2
  change |canonicalDrift 1 unitViscosity_pos a' 1 n t +
    scaledPhysicalProduction 1 (u (s + t))| < eps at hclose
  have hupper := (abs_lt.mp hclose).2
  have hst : s + t ∈ Ico s T := by
    change s ≤ s + t ∧ s + t < T
    exact ⟨by linarith only [ht0], by linarith only [htle, hrT]⟩
  have hp := hrate (s + t) hst
  change delta ≤ scaledPhysicalProduction 1 (u (s + t)) at hp
  have hepsle : eps ≤ gamma := min_le_left _ _
  have hgamma_eq : gamma = delta / 2 := rfl
  change canonicalDrift 1 unitViscosity_pos a' 1 n t ≤ -gamma
  linarith only [hupper, hp, hepsle, hgamma_eq]

/-- A native stopped bound implies a finite maximal lifetime and a
positive physical terminal rate, conditional on the general calibration. -/
theorem TERMINAL_RATE_OF_UNIT_STOPPED
    (cal : SmoothSlabCalibration) (h : StoppedCommutatorBound 1) :
    ∃ delta : ℝ, TerminalLowerRate delta := by
  classical
  unfold StoppedCommutatorBound at h
  rcases h with ⟨hν, a, b, gamma, R, hStopped⟩
  have hparts := hStopped
  unfold StoppedForDatum at hparts
  rcases hparts with ⟨hb, hg, _hRpos, hlim, n₀, hstop⟩
  let B : ℝ := max 0 (physicalH1Square a.val)
  obtain ⟨L, hL, hLocal⟩ := uniform_H1_local_initial_classical_front_exists
    1 B unitViscosity_pos (le_max_left _ _)
  obtain ⟨v, q, HF⟩ := hLocal a.val a.property (le_max_right _ _)
  obtain ⟨tau, u, p, H⟩ := maximal_classical_front_exists_of_front
    1 L a.val v q unitViscosity_pos hL HF
  have hclock : 0 < (1 : ℝ) / gamma := div_pos zero_lt_one hg
  have htaubound : tau ≤ ENNReal.ofReal (1 / gamma) := by
    apply le_of_not_gt
    intro hnot
    obtain ⟨S, _, hS1, hS2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hnot
    have hclockS : 1 / gamma < S :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hclock.le).mp hS1
    have hS : 0 < S := hclock.trans hclockS
    exact stopped_forbids_initial_front 1 hν a b gamma R hStopped
      S u p (H.finite_front S hS hS2) hclockS
  have hfinite : tau ≠ ⊤ :=
    ne_of_lt (htaubound.trans_lt ENNReal.ofReal_lt_top)
  let T : ℝ := tau.toReal
  have hT : 0 < T := ENNReal.toReal_pos H.lifetime_pos.ne' hfinite
  have hTeq : ENNReal.ofReal T = tau := ENNReal.ofReal_toReal hfinite
  have HM : MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T) := by
    rw [hTeq]
    exact H
  let delta : ℝ := gamma * (min b 1) ^ 2 / b
  have hd : 0 < delta :=
    div_pos (mul_pos hg (pow_pos (lt_min hb zero_lt_one) 2)) hb
  refine ⟨delta, ?_⟩
  unfold TerminalLowerRate
  refine ⟨hd, a, u, p, T, hT, HM, 0, ⟨le_rfl, hT⟩, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htT : t < T := ht.2
  change gamma * (min b 1) ^ 2 / b ≤ normalizedPhysicalProduction (u t)
  apply PHYSICAL_RATE_TO_UNIT (u t) b gamma hb hg
  apply le_of_not_gt
  intro hn
  have hgap : 0 < gamma - scaledPhysicalProduction b (u t) :=
    sub_pos.mpr hn
  have htau : ENNReal.ofReal t < tau := by
    rw [← hTeq]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mpr htT
  have htclock : t < 1 / gamma :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mp
      (htau.trans_le htaubound)
  let S : ℝ := (t + T) / 2
  have htS : t < S := by dsimp only [S]; linarith only [htT]
  have hST : S < T := by dsimp only [S]; linarith only [htT]
  have hS : 0 < S := ht0.trans_lt htS
  have HF := HM.finite_front S hS
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hS.le).mpr hST)
  obtain ⟨nC, hC⟩ := cal a S u p HF t ht.1 htS b
    (gamma - scaledPhysicalProduction b (u t)) hb hgap
  obtain ⟨C, hBound⟩ := initial_front_eventual_canonical_enstrophy_bound
    1 hν a S t u p HF htS
  obtain ⟨nB, hnB⟩ := eventually_atTop.mp hBound
  obtain ⟨nR, hnR⟩ := tendsto_atTop_atTop.mp hlim (C + 1)
  let n : ℕ := max n₀ (max nB (max nR nC))
  have h0 : n₀ ≤ n := le_max_left _ _
  have hB : nB ≤ n := (le_max_left nB _).trans (le_max_right _ _)
  have hR : nR ≤ n := (le_max_left nR nC).trans
    ((le_max_right nB _).trans (le_max_right _ _))
  have hCn : nC ≤ n := (le_max_right nR nC).trans
    ((le_max_right nB _).trans (le_max_right _ _))
  have hguard : PreHit (canonicalEnstrophy 1 hν a n)
      (R n) (1 / gamma) t := by
    refine ⟨ht.1, htclock, ?_⟩
    intro x hx hxt
    have hbx := hnB n hB x ⟨hx, hxt⟩
    have hrn := hnR n hR
    exact hbx.trans_lt (lt_of_lt_of_le (by linarith : C < C + 1) hrn)
  have hneg := hstop n h0 t hguard
  have hclose := (hC n hCn t ⟨ht0, le_rfl⟩).2
  change |canonicalDrift 1 hν a b n t +
    scaledPhysicalProduction b (u t)| <
    gamma - scaledPhysicalProduction b (u t) at hclose
  have hleft := (abs_lt.mp hclose).1
  linarith only [hneg, hleft]

theorem TERMINAL_RATE_IFF_UNIT_STOPPED (cal : SmoothSlabCalibration) :
    (∃ delta : ℝ, TerminalLowerRate delta) ↔
      StoppedCommutatorBound 1 := by
  constructor
  · rintro ⟨delta, h⟩
    exact UNIT_STOPPED_OF_TERMINAL_RATE cal delta h
  · exact TERMINAL_RATE_OF_UNIT_STOPPED cal

end
end Ramanujanse
