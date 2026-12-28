import MMSMPhysical.TotalAction.Realize.Spine.Horizon

/-!
BX32. Exact scalar content of Spectral after the charge is fixed.
The reverse implication constructs a comparison record only. It is
independent of the physical Strip construction and is never used to
infer decay from integrability.
-/
noncomputable section
open Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace MMSMPhysical.TotalAction.Realize

variable {d n : ℕ} {R : ℝ → ℝ} {q : ℝ → ℝ≥0∞}

def ScalarDecay (d : ℕ) (R : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 ≤ C ∧ ContinuousOn R (Ici (horizon N)) ∧
    ∀ t, horizon N ≤ t → R t ^ 2 * t ^ (d - 1) ≤ C

theorem scalar_of_spectral {E K : ℝ}
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ R t)
    (hq : ∀ t : ℝ, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (p : Spectral d n E K q) : ScalarDecay d R := by
  have heq (t : ℝ) (ht : horizon n ≤ t) : R t = p.R t := by
    have ht0 := (horizon_pos _).le.trans ht
    obtain ⟨_, _, ⟨u⟩⟩ := p.shells t ht
    have eq := congrArg ENNReal.toReal ((hq t ht0).symm.trans (p.charge t ht))
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at eq
    have hroot := congrArg Real.sqrt eq
    rw [Real.sqrt_sq (hn t ht0), Real.sqrt_sq u.hR] at hroot
    exact hroot
  refine ⟨n, K ^ (d-1) * Dyadic.peak d E ^ 2, p.start,
    mul_nonneg (pow_nonneg p.scale _) (sq_nonneg _),
    p.continuous.congr (fun t ht => heq t ht), ?_⟩
  intro t ht
  obtain ⟨k,hk,⟨u⟩⟩ := p.shells t ht
  have ht0 := (horizon_pos _).le.trans ht
  rw [heq t ht]
  exact (scaled_square (K := k ^ 2 * t) (d-1) u.hR ht0
    (Dyadic.critical_charge p.energy u) rfl).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg k) ht0) hk _) (sq_nonneg _))

/-- The constant sequence is a comparison witness for Terminal. -/
def comparison {E k r : ℝ} (he : 0 ≤ E) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (h : r ≤ k ^ (d-1) * E) : Dyadic.Terminal d E k r where
  hk := hk
  hR := hr
  high := fun _ _ => 0
  partialCharge := fun _ => r
  base := fun _ _ => he
  integrated := fun j _ _ _ _ => mul_nonneg
    (add_nonneg (Real.exp_pos _).le (half_pos (Dyadic.ratio_pos d)).le)
    (Dyadic.budget_nonneg d he j)
  annuli := by intro n; simpa using h
  limit := tendsto_const_nhds

theorem spectral_of_scalar
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ R t)
    (hq : ∀ t : ℝ, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (p : ScalarDecay d R) :
    ∃ (N : ℕ) (E K : ℝ), Nonempty (Spectral d N E K q) := by
  obtain ⟨N,C,hN,hC,hc,hs⟩ := p
  refine ⟨N,Real.sqrt C,1,⟨⟨hN,Real.sqrt_nonneg C,zero_le_one,R,hc,
    fun t ht => hq t ((horizon_pos N).le.trans ht),?_⟩⟩⟩
  intro t ht
  have ht0 := (horizon_pos _).trans_le ht
  let k := Real.sqrt (1 / t)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hx : k ^ 2 * t = 1 := by
    unfold k
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ht0.ne']
  refine ⟨k,hx.le,⟨comparison (Real.sqrt_nonneg C) hk (hn t ht0.le) ?_⟩⟩
  have eq : (k ^ (d-1) * Real.sqrt C) ^ 2 * t ^ (d-1) = C := by
    calc
      _ = (k ^ 2 * t) ^ (d-1) * (Real.sqrt C) ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (d-1) 2, pow_mul]
        ring
      _ = C := by rw [hx, one_pow, one_mul, Real.sq_sqrt hC]
  have hsq := le_of_mul_le_mul_right ((hs t ht).trans_eq eq.symm) (pow_pos ht0 (d-1))
  have hr := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (hn t ht0.le),
    Real.sqrt_sq (mul_nonneg (pow_nonneg hk (d-1)) (Real.sqrt_nonneg C))] at hr
  exact hr

theorem spectral_iff_scalar
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ R t)
    (hq : ∀ t : ℝ, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) :
    (∃ (N : ℕ) (E K : ℝ), Nonempty (Spectral d N E K q)) ↔ ScalarDecay d R := by
  constructor
  · rintro ⟨_,_,_,⟨s⟩⟩
    exact scalar_of_spectral hn hq s
  · exact spectral_of_scalar hn hq

end MMSMPhysical.TotalAction.Realize
end
