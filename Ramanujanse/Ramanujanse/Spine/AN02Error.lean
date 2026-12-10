import Ramanujanse.Spine.AN02Tail
import MethbokeAddon.EhrenfestObstruction.CanonicalErrorInequality
import MethbokeAddon.EhrenfestObstruction.SmallForcingBootstrap
import SingularClosure.TorusGalerkinSobolev
import SingularClosure.PeriodicPoincare

/-!
AN02 AC03--AC06: reuse the exact native forced equation and its
cross-transport estimate, replacing the reference H1-tail input by
the H5 high-pass theorem. A quantitative scalar fence gives N^-8
squared gradient error. Finite inverse lifting then gives H4 decay.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped BigOperators ContDiff Topology RealInnerProductSpace

namespace Ramanujanse
noncomputable section

theorem AN02_CANONICAL_ERROR_DIFFERENTIAL_INEQUALITY
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n t, t ∈ Ioo (0 : ℝ) T →
      ∃ d : ℝ,
        HasDerivAt
          (fun r => coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n r))
          d t ∧
        d ≤ C * (coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n t) +
              (coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n t)) ^ 3) +
            A / (((n + 1 : ℕ) : ℝ) ^ 8) := by
  obtain ⟨C₀, hC₀, hcross⟩ := FINITE_ERROR_CROSS_ENSTROPHY_INEQUALITY
  obtain ⟨M, hM, hnorm⟩ := initial_front_uniform_C1_norms ν S a.val u p H T hTS
  obtain ⟨K, hK, htail⟩ := AN02_REFERENCE_H1_TAIL_H5 ν S a.val u p H T hTS
  have hMpos : 0 < M := by linarith
  have hKpos : 0 < K := by linarith
  let C : ℝ := C₀ / ν ^ 3 + 24 * M ^ 2 / ν + 1
  let A : ℝ := 432 * M ^ 2 * K ^ 2 / ν
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : C₀ / ν ^ 3 ≤ C := by
    dsimp [C]
    have hB : 0 ≤ 24 * M ^ 2 / ν := by positivity
    linarith
  have hB : 24 * M ^ 2 / ν ≤ C := by
    dsimp [C]
    have hL₀ : 0 ≤ C₀ / ν ^ 3 := by positivity
    linarith
  refine ⟨C, A, hC, hA, ?_⟩
  intro n t ht
  have htS : t ∈ Ioo (0 : ℝ) S := ⟨ht.1, ht.2.trans hTS⟩
  have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have htIco : t ∈ Ico (0 : ℝ) S := ⟨ht.1.le, htS.2⟩
  let b : FourierCoeff := cutoffCoeff (n + 1) (datumFourierCoeff (u t))
  let v : Field := finiteSynthesis (n + 1) b
  let r : Field := u t - v
  let R : Field := physicalReferenceResidual (u t) v r
  have hUs := initial_front_smooth_slices ν S a.val u p H t htIco
  have hvs : ContDiff ℝ ∞ v := finiteSynthesis_contDiff (n + 1) b
  have hrs : ContDiff ℝ ∞ r := hUs.smooth.sub hvs
  have hRc : Continuous R := physicalReferenceResidual_continuous (u t) v r
    hUs.smooth hvs.continuous hrs
  have hvM : ∀ x ∈ unitCube, ‖v x‖ ≤ M := by
    intro x hx
    simpa only [v, b, finiteSynthesis_cutoffCoeff] using
      (hnorm (n + 1) t htIcc x hx).1
  have hDvM : ∀ x ∈ unitCube, ‖fderiv ℝ v x‖ ≤ M := by
    intro x hx
    simpa only [v, b, finiteSynthesis_cutoffCoeff] using
      (hnorm (n + 1) t htIcc x hx).2.1
  have hDUM : ∀ x ∈ unitCube, ‖fderiv ℝ (u t) x‖ ≤ M :=
    fun x hx => (hnorm (n + 1) t htIcc x hx).2.2
  have hRbound := physicalReferenceResidual_l2_le M hMpos.le (u t) v r
    hUs.smooth hvs.continuous hrs hDUM hvM
  have hrtail : (∫ x in unitCube, ‖r x‖ ^ 2) + physicalDissipation r ≤
      12 * ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 4 * K) ^ 2 := by
    simpa only [r, v, b, physicalReferenceTail, finiteSynthesis_cutoffCoeff] using
      htail n t htIcc
  have hRsmall : (∫ x in unitCube, ‖R x‖ ^ 2) ≤
      (6 * M ^ 2) * (12 * ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 4 * K) ^ 2) :=
    hRbound.trans (mul_le_mul_of_nonneg_left hrtail (by positivity))
  have heq : ∀ k ∈ cutoffModes (n + 1), ∀ i : Fin 3,
      HasDerivWithinAt (fun q => canonicalErrorCoeff ν hν a u n q k i)
        (galerkinRhs ν (n + 1) (canonicalErrorCoeff ν hν a u n t) k i +
          cutoffCoeff (n + 1) (fun l => coefficientLeray l
            (datumFourierCoeff (physicalErrorForcing v
              (finiteSynthesis (n + 1) (canonicalErrorCoeff ν hν a u n t)) R) l)) k i)
        univ t := by
    intro k hk i
    exact (initial_front_galerkin_error_hasDerivAt ν S a.val u p H (n + 1)
      (canonicalFamily ν hν a n) t htS k hk i).hasDerivWithinAt
  obtain ⟨d, hd, hineq⟩ := hcross ν hν M hMpos.le (n + 1)
    (canonicalErrorCoeff ν hν a u n) v R hvs hRc hvM hDvM univ t
    (canonicalErrorCoeff_support ν hν a u n t ht.1.le)
    (canonicalErrorCoeff_reality ν hν a u n t ht.1.le)
    (canonicalErrorCoeff_solenoidal_front ν hν a S u p H n t htIco) heq
  refine ⟨d, hd.hasDerivAt (by simp), ?_⟩
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hforce : (6 / ν) * (∫ x in unitCube, ‖R x‖ ^ 2) ≤
      A / (((n + 1 : ℕ) : ℝ) ^ 8) := by
    calc
      _ ≤ (6 / ν) * ((6 * M ^ 2) *
          (12 * ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 4 * K) ^ 2)) :=
        mul_le_mul_of_nonneg_left hRsmall (by positivity)
      _ = _ := by
        dsimp [A]
        field_simp [hν.ne', hN.ne'] <;> ring
  have hD := coefficientDissipation_nonneg (n + 1) (canonicalErrorCoeff ν hν a u n t)
  have hLcub := mul_le_mul_of_nonneg_right hL (pow_nonneg hD 3)
  have hBD := mul_le_mul_of_nonneg_right hB hD
  linarith

theorem AN02_CANONICAL_ERROR_RATE
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n t) ≤
        B / (((n + 1 : ℕ) : ℝ) ^ 8) := by
  obtain ⟨C, A, hC, hA, hdiff⟩ :=
    AN02_CANONICAL_ERROR_DIFFERENTIAL_INEQUALITY ν hν a S T u p H hTS
  let D : ℕ → ℝ → ℝ := fun n t =>
    coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n t)
  let ε : ℕ → ℝ := fun n => A / (((n + 1 : ℕ) : ℝ) ^ 8)
  let B : ℝ := 2 * A * Real.exp ((2 * C + 1) * T)
  have hB : 0 < B := by dsimp [B]; positivity
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 8).const_mul A
    simpa [ε, div_eq_mul_inv, inv_pow] using h
  have hscaled : Tendsto (fun n => 2 * ε n * Real.exp ((2 * C + 1) * T))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, zero_mul] using
      (hlim.const_mul 2).mul_const (Real.exp ((2 * C + 1) * T))
  have hsmall : ∀ᶠ n in atTop, 2 * ε n * Real.exp ((2 * C + 1) * T) < 1 :=
    hscaled.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨B, hB, ?_⟩
  filter_upwards [hsmall] with n hn
  have hε : 0 < ε n := by dsimp [ε]; positivity
  have hcont : ContinuousOn (D n) (Icc (0 : ℝ) T) :=
    canonical_error_dissipation_continuousOn_Icc ν hν a S T u p H hTS n
  have hinit : D n 0 ≤ 0 := (canonical_error_initial_dissipation ν hν a u H.initial n).le
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (D n) (deriv (D n) t) t := by
    intro t ht
    obtain ⟨rate, hrate, _⟩ := hdiff n t ht
    exact hrate.differentiableAt.hasDerivAt
  have hguard : ∀ t ∈ Ioo (0 : ℝ) T, D n t ≤ 1 →
      deriv (D n) t ≤ C * (D n t + (D n t) ^ 3) + ε n := by
    intro t ht _
    obtain ⟨rate, hrate, hbound⟩ := hdiff n t ht
    have heq : deriv (D n) t = rate := hrate.deriv
    rw [heq]
    exact hbound
  intro t ht
  have hbound := (guarded_cubic_small_forcing_bound_interior hC.le hε hn.le
    hcont hinit hderiv hguard t ht).1
  change D n t ≤ B / (((n + 1 : ℕ) : ℝ) ^ 8)
  calc
    D n t ≤ 2 * ε n * Real.exp ((2 * C + 1) * t) := hbound
    _ ≤ 2 * ε n * Real.exp ((2 * C + 1) * T) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
        (by positivity)
    _ = _ := by dsimp [B, ε]; ring

/-- Finite inverse estimate relative to the H1 norm, with literal
unit-period frequencies and N=n+1. -/
theorem AN02_FINITE_H4_INVERSE (n : ℕ) (c : FourierCoeff) :
    ‖finiteSobolev 4 (n + 1) c‖ ^ 2 ≤
      (2 * (1 + (2 * Real.pi) ^ 2) ^ 3) *
        (((n + 1 : ℕ) : ℝ) ^ 6) * coefficientDissipation (n + 1) c := by
  let N : ℕ := n + 1
  let L : ℝ := (1 + (2 * Real.pi) ^ 2) * (N : ℝ) ^ 2
  have hN : 1 ≤ (N : ℝ) := by
    have h : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le n)
    exact_mod_cast h
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hw (k : Frequency) (hk : k ∈ cutoffModes N) :
      0 ≤ 1 + (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ) ∧
        1 + (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ) ≤ L := by
    have hfreq : 0 ≤ (galerkinFreqSq k : ℝ) := by exact_mod_cast galerkinFreqSq_nonneg k
    have hfreq' : (galerkinFreqSq k : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h := ((mem_cutoffModes_iff N k).mp hk).2.2
      exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_left hfreq' (sq_nonneg (2 * Real.pi))
    refine ⟨by positivity, ?_⟩
    dsimp [L]
    nlinarith only [hmul, hN2]
  have hterm (k : Frequency) (hk : k ∈ cutoffModes N) (i : Fin 3) :
      (1 + (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)) ^ 4 *
        Complex.normSq (c k i) ≤
      L ^ 3 * ((1 + (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)) ^ 1 *
        Complex.normSq (c k i)) := by
    let x : ℝ := 1 + (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)
    have hx : 0 ≤ x := (hw k hk).1
    have hxL : x ≤ L := (hw k hk).2
    change x ^ 4 * Complex.normSq (c k i) ≤ L ^ 3 * (x ^ 1 * Complex.normSq (c k i))
    calc
      _ = x ^ 3 * (x ^ 1 * Complex.normSq (c k i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx hxL 3)
        (mul_nonneg (pow_nonneg hx 1) (Complex.normSq_nonneg _))
  have hnorm : ‖finiteSobolev 4 N c‖ ^ 2 ≤ L ^ 3 * ‖finiteSobolev 1 N c‖ ^ 2 := by
    rw [finiteSobolev_norm_sq 4 N c, finiteSobolev_norm_sq 1 N c, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hterm k hk i)
  have h1 : ‖finiteSobolev 1 N c‖ ^ 2 ≤ 2 * coefficientDissipation N c := by
    rw [finiteSobolev_H1_norm_sq]
    linarith only [coefficientEnergy_le_dissipation N c]
  change ‖finiteSobolev 4 N c‖ ^ 2 ≤
    (2 * (1 + (2 * Real.pi) ^ 2) ^ 3) * (N : ℝ) ^ 6 * coefficientDissipation N c
  calc
    _ ≤ L ^ 3 * ‖finiteSobolev 1 N c‖ ^ 2 := hnorm
    _ ≤ L ^ 3 * (2 * coefficientDissipation N c) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hL 3)
    _ = _ := by dsimp [L]; ring

theorem AN02_FINITE_ERROR_H4_SMALL
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      ‖finiteSobolev 4 (n + 1) (canonicalErrorCoeff ν hν a u n t)‖ < eps := by
  obtain ⟨B, hB, hrate⟩ := AN02_CANONICAL_ERROR_RATE ν hν a S T u p H hTS
  let C : ℝ := (2 * (1 + (2 * Real.pi) ^ 2) ^ 3) * B
  have hlim : Tendsto (fun n : ℕ => C / (((n + 1 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 0) := forcing_div_nat_succ_sq_tendsto_zero C
  have hsmall : ∀ᶠ n : ℕ in atTop, C / (((n + 1 : ℕ) : ℝ) ^ 2) < eps ^ 2 :=
    hlim.eventually (Iio_mem_nhds (sq_pos_of_pos heps))
  filter_upwards [hrate, hsmall] with n hn hs
  intro t ht
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  let c : FourierCoeff := canonicalErrorCoeff ν hν a u n t
  have hsq : ‖finiteSobolev 4 (n + 1) c‖ ^ 2 < eps ^ 2 := by
    calc
      _ ≤ (2 * (1 + (2 * Real.pi) ^ 2) ^ 3) * (((n + 1 : ℕ) : ℝ) ^ 6) *
          coefficientDissipation (n + 1) c := AN02_FINITE_H4_INVERSE n c
      _ ≤ (2 * (1 + (2 * Real.pi) ^ 2) ^ 3) * (((n + 1 : ℕ) : ℝ) ^ 6) *
          (B / (((n + 1 : ℕ) : ℝ) ^ 8)) :=
        mul_le_mul_of_nonneg_left (hn t ht) (by positivity)
      _ = C / (((n + 1 : ℕ) : ℝ) ^ 2) := by
        dsimp [C]
        field_simp [hN.ne'] <;> ring
      _ < eps ^ 2 := hs
  apply lt_of_not_ge
  intro hbad
  exact (not_le_of_gt hsq) (pow_le_pow_left₀ heps.le hbad 2)

/-- Literal coefficient error of the actual finite velocity minus the
actual smooth physical slice. No alternative limit solution is selected. -/
theorem AN02_FRONT_H4_COEFFICIENT_ERROR
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      ∃ c : TorusSobolev 4,
        c.val = datumFourierCoeff ((canonicalFamily ν hν a n).velocity t - u t) ∧
        ‖c‖ < eps := by
  obtain ⟨K, hK, hreference⟩ := initial_front_uniform_sobolev_norm ν S a.val u p H 5 T hTS
  have hhalf : 0 < eps / 2 := by positivity
  have hfinite := AN02_FINITE_ERROR_H4_SMALL ν hν a S T u p H hTS (eps / 2) hhalf
  have hlim : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) * K)
      atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const K
  have hsmall : ∀ᶠ n : ℕ in atTop, (((n + 1 : ℕ) : ℝ)⁻¹) * K < eps / 2 :=
    hlim.eventually (Iio_mem_nhds hhalf)
  filter_upwards [hfinite, hsmall] with n hn htail
  intro t ht
  let g := canonicalFamily ν hν a n
  have htime : t ∈ Ico (0 : ℝ) S := ⟨ht.1, ht.2.trans_lt hTS⟩
  have hu := initial_front_smooth_slices ν S a.val u p H t htime
  let v : TorusSobolev 5 := initialFrontSobolev 5 ν S a.val u p H t htime
  let w : TorusSobolev 4 := finiteSobolev 4 (n + 1) (canonicalErrorCoeff ν hν a u n t)
  let r : TorusSobolev 4 := an02Tail 4 1 (n + 1) (Nat.succ_pos n) v
  have hr : ‖r‖ < eps / 2 := by
    have hh := AN02_TAIL_NORM 4 1 (n + 1) (Nat.succ_pos n) v
    rw [pow_one] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left (hreference t ht) (by positivity))).trans_lt htail
  refine ⟨w - r, ?_, ?_⟩
  · have hwcut : cutoffCoeff (n + 1) (canonicalErrorCoeff ν hν a u n t) =
        canonicalErrorCoeff ν hν a u n t := by
      funext k i
      by_cases hk : k ∈ cutoffModes (n + 1)
      · exact cutoffCoeff_apply_of_mem _ hk i
      · rw [cutoffCoeff_apply_of_not_mem _ hk i,
          canonicalErrorCoeff_support ν hν a u n t ht.1 k hk i]
    have hw : w.val = canonicalErrorCoeff ν hν a u n t :=
      (finiteSobolev_coeff 4 (n + 1) _).trans hwcut
    have hrv : r.val = datumFourierCoeff (u t) -
        cutoffCoeff (n + 1) (datumFourierCoeff (u t)) :=
      AN02_TAIL_COEFF 4 1 (n + 1) (Nat.succ_pos n) v
        (initialFrontSobolev_meanZero 5 ν S a.val u p H t htime)
    have hgcoeff : datumFourierCoeff (g.velocity t) = g.coeff t := by
      change datumFourierCoeff (finiteSynthesis (n + 1) (g.coeff t)) = _
      rw [criticalGalerkin_datumFourierCoeff_finiteSynthesis _ _ (g.real_symmetry t ht.1)]
      exact g.cutoffCoeff_eq t ht.1
    have hgcont : Continuous (g.velocity t) :=
      (finiteSynthesis_contDiff (n + 1) (g.coeff t)).continuous
    change w.val - r.val = datumFourierCoeff (g.velocity t - u t)
    rw [hw, hrv, ehrenfest_datumFourierCoeff_sub _ _ hgcont hu.smooth.continuous, hgcoeff]
    change g.coeff t - cutoffCoeff (n + 1) (datumFourierCoeff (u t)) -
      (datumFourierCoeff (u t) - cutoffCoeff (n + 1) (datumFourierCoeff (u t))) =
        g.coeff t - datumFourierCoeff (u t)
    abel
  · have hw : ‖w‖ < eps / 2 := hn t ht
    exact (norm_sub_le w r).trans_lt (by linarith only [hw, hr])

end
end Ramanujanse
