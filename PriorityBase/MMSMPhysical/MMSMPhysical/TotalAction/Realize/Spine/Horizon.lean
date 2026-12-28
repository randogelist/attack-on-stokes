import MMSMPhysical.TotalAction.Realize.Spine.Compact
import MMSMPhysical.TotalAction.Realize.Spine.Bands
import MMSMPhysical.TotalAction.Spine.Synthesis

/-!
BX31–32. Choose one integer index, then freeze the physical scale at each
time beyond it. The choice is valid at E = 0 without dividing by E.
-/
noncomputable section
open Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace MMSMPhysical.TotalAction.Realize

variable {d n : ℕ} {ν E t k K : ℝ} {e A R : ℝ → ℝ} {q : ℝ → ℝ≥0∞}

theorem scale_pos (d : ℕ) (hv : 0 < ν) : 0 < scale d ν := by
  unfold scale
  exact div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by positivity)

theorem epsilon_pos (d : ℕ) : 0 < epsilon d := by
  unfold epsilon
  positivity

theorem horizon_pos (n : ℕ) : 0 < horizon n := by
  unfold horizon
  positivity

def radius (d : ℕ) (ν t : ℝ) : ℝ := Real.sqrt (scale d ν / t)

theorem radius_pos (d : ℕ) (hv : 0 < ν) (ht : 0 < t) :
    0 < radius d ν t :=
  Real.sqrt_pos.mpr (div_pos (scale_pos d hv) ht)

theorem radius_eq (d : ℕ) (hv : 0 < ν) (ht : 0 < t) :
    radius d ν t ^ 2 * t = scale d ν := by
  unfold radius
  rw [Real.sq_sqrt (div_pos (scale_pos d hv) ht).le, div_mul_cancel₀ _ ht.ne']

def Eligible (d : ℕ) (ν E t : ℝ) : Prop :=
  radius d ν t ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν

/-- An explicit small radius and an Archimedean choice give (61).
The output index and the energy are fixed before t. -/
theorem one_horizon (hd : 3 ≤ d) (hv : 0 < ν) (E : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ t : ℝ, horizon N ≤ t → Eligible d ν E t := by
  let c : ℝ := ((d : ℝ) - 2) / 2
  have hc : 0 < c := by
    have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
    unfold c
    linarith
  let z := epsilon d * ν / (Real.sqrt E + 1)
  have he := epsilon_pos d
  have hz : 0 < z := by unfold z; positivity
  let b := z ^ c⁻¹
  have hb : 0 < b := Real.rpow_pos_of_pos hz _
  obtain ⟨m, hm⟩ := exists_nat_gt (scale d ν / b ^ 2)
  refine ⟨m + 1, Nat.succ_pos _, ?_⟩
  intro t ht
  have ht0 := (horizon_pos _).trans_le ht
  have ha : scale d ν / b ^ 2 ≤ t := by
    refine hm.le.trans (le_trans ?_ ht)
    unfold horizon
    exact Nat.cast_le.mpr (by omega)
  have hk : radius d ν t ≤ b := by
    unfold radius
    apply Real.sqrt_le_iff.mpr
    refine ⟨hb.le, (div_le_iff₀ ht0).mpr ?_⟩
    rw [mul_comm (b ^ 2) t]
    exact (div_le_iff₀ (pow_pos hb 2)).mp ha
  have hx : radius d ν t ^ c ≤ z := by
    refine (Real.rpow_le_rpow (radius_pos d hv ht0).le hk hc.le).trans_eq ?_
    exact Real.rpow_inv_rpow hz.le hc.ne'
  unfold Eligible
  calc
    _ ≤ z * Real.sqrt E := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg E)
    _ ≤ z * (Real.sqrt E + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hz.le
    _ = _ := div_mul_cancel₀ _ (show Real.sqrt E + 1 ≠ 0 by positivity)

/-- A raw classical strip for the one permitted scale. No bound on a
time tail, total action, lifetime, or probability occurs in this input. -/
def Strips (d : ℕ) (ν E : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Eligible d ν E t →
    Nonempty (Strip d ν E t (radius d ν t) (R t))

theorem bands_on_ray (hd : 3 ≤ d) (hv : 0 < ν)
    (w : OnRay ν e A R) (s : Strips d ν (e 0) R) :
    ∃ N : ℕ, 1 ≤ N ∧ 0 ≤ e 0 ∧ 0 ≤ scale d ν ∧
      ContinuousOn R (Ici (horizon N)) ∧
      ∀ t, horizon N ≤ t → ∃ k : ℝ, k ^ 2 * t ≤ scale d ν ∧
        Nonempty (Dyadic.Bands d (e 0) k (R t)) := by
  obtain ⟨N,hn,hs⟩ := one_horizon hd hv (e 0)
  refine ⟨N, hn, w.energy_nonneg, (scale_pos d hv).le,
    w.continuous.mono (Ici_subset_Ici.mpr (horizon_pos N).le), ?_⟩
  intro t ht
  have hpos := (horizon_pos _).trans_le ht
  obtain ⟨u⟩ := s t hpos (hs t ht)
  exact ⟨radius d ν t, (radius_eq d hv hpos).le,
    ⟨u.bands hd hv w.energy_nonneg hpos (radius_pos d hv hpos)
      (radius_eq d hv hpos) (hs t ht)⟩⟩

theorem spectral_on_ray (hd : 3 ≤ d) (hv : 0 < ν)
    (w : OnRay ν e A R) (s : Strips d ν (e 0) R)
    (hq : ∀ t : ℝ, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) :
    ∃ N : ℕ, Nonempty (Spectral d N (e 0) (scale d ν) q) := by
  obtain ⟨N,hn,he,hk,hc,hs⟩ := bands_on_ray hd hv w s
  exact ⟨N, spectral_of_bands hn he hk R hc
    (fun t ht => hq t ((horizon_pos N).le.trans ht)) hs⟩

/-- Conversion from the physical radius to a time power, for both
the abstract bound and the disjoint-shell improvement. -/
theorem scaled_square {r b : ℝ} (p : ℕ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : r ≤ k ^ p * b) (hs : k ^ 2 * t = K) :
    r ^ 2 * t ^ p ≤ K ^ p * b ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 2)
    (pow_nonneg ht p)).trans_eq ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm p 2, pow_mul, ← hs, mul_pow]
  ring

theorem strips_sharp (hd : 3 ≤ d) (hv : 0 < ν) (he : 0 ≤ E)
    (s : Strips d ν E R) (ht : 0 < t) (hs : Eligible d ν E t) :
    R t ^ 2 * t ^ (d - 1) ≤
      scale d ν ^ (d - 1) * (((2 : ℝ) ^ d - 1) * E) ^ 2 := by
  obtain ⟨u⟩ := s t ht hs
  have hk := radius_pos d hv ht
  have eq := radius_eq d hv ht
  exact scaled_square (d-1) (u.bands hd hv he ht hk eq hs).hR ht.le
    (u.sharp hd hv he ht hk eq hs) eq

end MMSMPhysical.TotalAction.Realize
end
