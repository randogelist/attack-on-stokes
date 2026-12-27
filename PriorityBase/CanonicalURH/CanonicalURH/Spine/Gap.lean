import CanonicalURH.Spine.Herglotz

/-! The exact zero test uses only the slope rows. A single strict upper
bound needs an additional projection property, but a cofinal set of such
bounds works for arbitrary marked sets. No hypothesis of nonemptiness. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH

open EmporerAllDimensions.HerglotzDynamics
open EmporerAllDimensions.HerglotzDynamics.Cross
open EmporerAllDimensions.HerglotzDynamics.Cross.Next
open scoped Classical

variable {C : Set ℂ}

/-- One off-line mark fires every sufficiently large slope test. -/
theorem eventual_slope (bad : ¬ Line C) :
    ∃ m : ℕ, ∀ N : ℕ, m ≤ N → slopeHit C N := by
  have witness : ∃ z ∈ C, z.re ≠ 1/2 := by
    by_contra hn
    apply bad
    intro z hz
    by_contra hne
    exact hn ⟨z,hz,hne⟩
  obtain ⟨z,hz,hn⟩ := witness
  have hd : 0 < |z.re - 1/2| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨m,hm⟩ := exists_nat_gt (|z.im| / |z.re - 1/2|)
  refine ⟨m, fun N hN => ⟨z,hz,?_⟩⟩
  exact (div_lt_iff₀ hd).mp (hm.trans_le (by exact_mod_cast hN))

/-- Each frame contains all sufficiently late tests. -/
theorem line_iff_energy_zero (C : Set ℂ) (t : ℕ) :
    Line C ↔ URH.Herglotz.energy C t = 0 := by
  change Line C ↔ (sample (shift^[t] (origin (cuspRows C)))) ^ 2 = 0
  rw [sq_eq_zero_iff, shifted_frame, sample_binary, reading_eq_zero_iff]
  constructor
  · intro h n
    have none (N : ℕ) : ¬ slopeHit C N := by
      rintro ⟨z,hz,lt⟩
      rw [h z hz, sub_self, abs_zero, mul_zero] at lt
      exact (abs_nonneg z.im).not_gt lt
    simp [frame, cuspRows, none]
  · intro h
    by_contra hn
    obtain ⟨m,hm⟩ := eventual_slope hn
    have fire := hm (m + t + 1) (by omega)
    have blank := h (Nat.pair m 0)
    simp [frame, Nat.unpair_pair, cuspRows, fire] at blank

/-- All scales in this frame have an obstruction, so the matrix is
exactly the alarm point. -/
theorem alarm_of_hits (t : ℕ) (hit : ∀ k : ℕ, slopeHit C (k + t + 1)) :
    URH.Herglotz.model C t = alarm ∧ 1 ≤ URH.Herglotz.energy C t := by
  have he : URH.Herglotz.model C t = alarm := by
    have hb : frame (cuspRows C) t = frozen (singletonBit 0) := by
      funext n
      by_cases hj : (Nat.unpair n).2 = 0 <;>
        simp [frame, cuspRows, hit, frozen, singletonBit, hj]
    simp only [URH.Herglotz.model, shifted_frame, hb, alarm]
  refine ⟨he,?_⟩
  rw [URH.Herglotz.energy, URH.Herglotz.observation, he]
  nlinarith only [alarm_bound, sq_nonneg (sample alarm - 1)]

/-- Without twist closure an off-line mark can be far up the strip.
The whole orbit still reaches the alarm after finitely many shifts. -/
theorem eventual_alarm (bad : ¬ Line C) :
    ∃ m : ℕ, ∀ t : ℕ, m ≤ t →
      URH.Herglotz.model C t = alarm ∧ 1 ≤ URH.Herglotz.energy C t := by
  obtain ⟨m,hm⟩ := eventual_slope bad
  exact ⟨m, fun t ht => alarm_of_hits t (fun k => hm (k+t+1) (by omega))⟩

theorem line_iff_cofinal_gap (C : Set ℂ) :
    Line C ↔ ∀ m : ℕ, ∃ t : ℕ, m ≤ t ∧ URH.Herglotz.energy C t < 1 := by
  constructor
  · exact fun h m => ⟨m, le_rfl, ((line_iff_energy_zero C m).mp h).trans_lt zero_lt_one⟩
  · intro h
    by_contra hn
    obtain ⟨m,hm⟩ := eventual_alarm hn
    obtain ⟨t,ht,he⟩ := h m
    exact (hm t ht).2.not_gt he

/-- Real projection suffices at a single time. This does not require
reflection, a strip bound, or a zero on the critical line. -/
theorem line_iff_energy_gap (project : ∀ z ∈ C, (z.re : ℂ) ∈ C) (t : ℕ) :
    Line C ↔ URH.Herglotz.energy C t < 1 := by
  constructor
  · exact fun h => ((line_iff_energy_zero C t).mp h).trans_lt zero_lt_one
  · intro he z hz
    by_contra hn
    have hit (k : ℕ) : slopeHit C (k + t + 1) := by
      refine ⟨(z.re : ℂ),project z hz,?_⟩
      rw [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
      exact mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hn))
    exact (alarm_of_hits t hit).2.not_gt he

end CanonicalURH
end
