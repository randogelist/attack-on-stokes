import MMSMPhysical.TotalAction.Realize.Spine.Late
import MMSMPhysical.TotalAction.Realize.Spine.Horizon

/-!
BX35. Connect the second pass of Fourier splitting with the high-frequency
remainder on the translated strip [t/2,t]. Only convergence on fixed
rescaled balls and exhaustion of the limiting integral are used at infinity.
The remainder for the changing physical balls is derived in this file.
-/
noncomputable section
open Filter Set Topology

namespace MMSMPhysical.TotalAction.Realize.Late

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν L t k p B : ℝ} {e R : ℝ → ℝ}

/-- The radius belongs to a half-strip of duration t/2. -/
theorem translated_radius (hd : 1 ≤ d) (ht : 0 < t) (hk : 0 < k)
    (hs : k ^ 2 * (t/2) = scale d ν) :
    t ^ (((d : ℝ)-1)/2) * k ^ (d-1) =
      (2 * scale d ν) ^ (((d : ℝ)-1)/2) := by
  let b := ((d : ℝ)-1)/2
  have he : t * k ^ 2 = 2 * scale d ν := by linarith only [hs]
  have hb : 2 * b = ((d-1 : ℕ) : ℝ) := by
    unfold b
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  have hp : (k ^ 2) ^ b = k ^ (d-1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hk.le, hb, Real.rpow_natCast]
  change t ^ b * k ^ (d-1) = (2 * scale d ν) ^ b
  rw [← he, Real.mul_rpow ht.le (sq_nonneg k), hp]

/-- Passing from 1 + t/2 to t only costs 2^p in the kinetic estimate. -/
theorem translated_energy (hp : 0 ≤ p) (ht : 0 < t) (he : 0 ≤ e (t/2))
    (h : e (t/2) * (1+t/2)^p ≤ B) :
    e (t/2) * t^p ≤ (2 : ℝ)^p * B := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hu : t ≤ 2 * (1 + t/2) := by linarith
  calc
    _ ≤ e (t/2) * (2 * (1+t/2))^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hu hp) he
    _ = (2 : ℝ)^p * (e (t/2) * (1+t/2)^p) := by
      rw [Real.mul_rpow h2 (by positivity : 0 ≤ 1+t/2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg h2 p)

/-- The translated initial velocity need only lie on a classical strip.
No new Schwartz datum at t/2 or restart of the selected flow is requested. -/
structure Translated (d : ℕ) (ν L : ℝ) (R : ℝ → ℝ) where
  e : ℝ → ℝ
  M : ℝ
  C : ℝ
  splitting : Split (((d : ℝ)+2)/2) (e 0) M C e
  nonneg : ∀ t, 0 ≤ t → 0 ≤ e t
  trunc : ℕ → ℝ → ℝ
  strip : ∀ t : ℝ, 0 < t → Eligible d ν (e (t/2)) (t/2) →
    ∃ u : Strip d ν (e (t/2)) (t/2) (radius d ν (t/2)) (R t),
      ∀ m, trunc m t = u.trunc m
  mass : ℕ → ℝ
  local_limit : ∀ m, Tendsto (fun t : ℝ => t ^ ((d : ℝ) + 1/2) * trunc m t)
    atTop (𝓝 (mass m))
  exhaustion : Tendsto mass atTop (𝓝 L)

theorem Translated.ready (s : Translated d ν L R) (hd : 5 ≤ d) (hv : 0 < ν) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ Eligible d ν (s.e (t/2)) (t/2) := by
  obtain ⟨N, _, hN⟩ := one_horizon (d := d) (by omega) hv (s.e 0)
  filter_upwards [eventually_ge_atTop (2 * horizon N)] with t ht
  have hh : horizon N ≤ t/2 := by linarith only [ht]
  have hp := (horizon_pos N).trans_le hh
  refine ⟨by linarith only [hp], ?_⟩
  have he := s.splitting.bound_initial _ hp.le
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he)
    (Real.rpow_nonneg (radius_pos d hv hp).le (((d : ℝ)-2)/2))).trans (hN _ hh)

/-- The single dyadic constant is independent of the truncation and time.
The small-frequency radius and the terminal window are linked by (63). -/
theorem Translated.remainder (s : Translated d ν L R) (hd : 5 ≤ d) (hv : 0 < ν) :
    ∃ C : ℝ, ∀ m : ℕ, ∀ᶠ t : ℝ in atTop,
      |t ^ ((d : ℝ) + 1/2) * R t - t ^ ((d : ℝ) + 1/2) * s.trunc m t| ≤
        C * (1/2 : ℝ)^m := by
  let p := ((d : ℝ)+2)/2
  let b := ((d : ℝ)-1)/2
  have hp : 3 < p := by
    have hh : (5 : ℝ) ≤ d := by exact_mod_cast hd
    unfold p
    linarith only [hh]
  have hp0 : 0 ≤ p := by linarith only [hp]
  obtain ⟨B, _, hB⟩ := s.splitting.bound hp
  let K := (2 * scale d ν)^b
  have hK : 0 ≤ K :=
    Real.rpow_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (scale_pos d hv).le) b
  refine ⟨K * (2 : ℝ)^d * ((2 : ℝ)^p * B), ?_⟩
  intro m
  filter_upwards [s.ready hd hv] with t ht
  have ht0 := ht.1
  have ht2 : 0 < t/2 := half_pos ht0
  obtain ⟨u, hu⟩ := s.strip t ht0 ht.2
  let k := radius d ν (t/2)
  have hk : 0 < k := radius_pos d hv ht2
  have hs : k ^ 2 * (t/2) = scale d ν := radius_eq d hv ht2
  have he := s.nonneg _ ht2.le
  obtain ⟨h0, hr⟩ := u.remainder (by omega) hv he ht2 hk hs ht.2 m
  have hupp := translated_energy (e := s.e) hp0 ht0 he (hB _ ht2.le)
  have hradius : t ^ b * k ^ (d-1) = K :=
    translated_radius (by omega) ht0 hk hs
  have hadd : (d : ℝ) + 1/2 = b + p := by unfold b p; ring
  rw [hu m, ← mul_sub, abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg ht0.le ((d : ℝ)+1/2)) h0)]
  calc
    _ ≤ t ^ ((d : ℝ)+1/2) * (k ^ (d-1) *
        ((2 : ℝ)^d * s.e (t/2) * (1/2 : ℝ)^m)) :=
      mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg ht0.le _)
    _ = K * (2 : ℝ)^d * (s.e (t/2) * t^p) * (1/2 : ℝ)^m := by
      rw [hadd, Real.rpow_add ht0, ← hradius]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hupp (by positivity)) (by positivity)

def Translated.profile (s : Translated d ν L R) (hd : 5 ≤ d) (hv : 0 < ν) :
    Profile d R L where
  ball := fun m t => t ^ ((d : ℝ)+1/2) * s.trunc m t
  mass := s.mass
  ball_limit := s.local_limit
  mass_limit := s.exhaustion
  remainder := s.remainder hd hv

end MMSMPhysical.TotalAction.Realize.Late
end
