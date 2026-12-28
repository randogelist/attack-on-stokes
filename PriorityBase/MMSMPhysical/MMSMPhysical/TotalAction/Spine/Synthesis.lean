import MMSMPhysical.TotalAction.Spine.Damping
import MMSMPhysical.TotalAction.Spine.Dissipation
import MMSMPhysical.TotalAction.Spine.Consequences

/-!
Generic synthesis for one measured space, before specializing to PW.
Both the action and each deterministic input refer to the same q.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.TotalAction

/-- A constructor using only local-in-time data for the frequency route. -/
theorem spectral_of_bands {d N : ℕ} {E K : ℝ} {q : ℝ → ℝ≥0∞}
    (hn : 1 ≤ N) (he : 0 ≤ E) (hk : 0 ≤ K) (R : ℝ → ℝ)
    (hc : ContinuousOn R (Ici (horizon N)))
    (hq : ∀ t, horizon N ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (h : ∀ t, horizon N ≤ t →
      ∃ k : ℝ, k ^ 2 * t ≤ K ∧ Nonempty (Dyadic.Bands d E k (R t))) :
    Nonempty (Spectral d N E K q) := by
  refine ⟨⟨hn, he, hk, R, hc, hq, ?_⟩⟩
  intro t ht
  obtain ⟨k, hkt, ⟨u⟩⟩ := h t ht
  exact ⟨k, hkt, ⟨u.terminal he⟩⟩

namespace Weighted

/-- (49) in the normalization consumed by the fixed-law probability estimate. -/
theorem Path.normalized {ν K c E T : ℝ} {τ : ℝ≥0∞} {q : ℝ → ℝ≥0∞}
    (s : Path ν K c E τ q) (hv : 0 < ν) (hk : 0 < K) (hc : 1 < c)
    (ht : 0 < T) (hl : ENNReal.ofReal T < τ)
    (he : E ≤ (1 / (2 * K)) ^ 2 * Consequences.energyScale c (g c) T ν) :
    total (series ν τ q) ≤ cost ν τ q T +
      ENNReal.ofReal ((E / Consequences.energyScale c (g c) T ν) ^ 2 / 2) := by
  have hg : 0 < g c := Real.rpow_pos_of_pos (sub_pos.mpr hc) _
  have hx : 0 < (ν * T) ^ c := Real.rpow_pos_of_pos (mul_pos hv ht) _
  have hb : cutoff ν K c E ≤ T := by
    apply (cutoff_iff hv hk hc s.energy ht).mpr
    unfold majorant
    apply (div_le_iff₀ hx).mpr
    refine (mul_le_mul_of_nonneg_left he hg.le).trans_eq ?_
    unfold Consequences.energyScale
    field_simp <;> ring
  have eq : majorant ν c E T ^ 2 / (2 * ν ^ 4) =
      (E / Consequences.energyScale c (g c) T ν) ^ 2 / 2 := by
    unfold majorant Consequences.energyScale
    field_simp <;> ring
  rw [← eq]
  exact s.remaining hv hk hc ht hl hb

end Weighted

/-- A sufficient deterministic input at one path. For d ≥ 5 either branch
works. The first is also available for d = 3, 4. -/
def LocalInput (d : ℕ) (ν : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) : Prop :=
  (∃ (N : ℕ) (E K : ℝ), Nonempty (Spectral d N E K q)) ∨
  (5 ≤ d ∧ ∃ E, Nonempty
    (Weighted.Path ν ((2 : ℝ) ^ d) (((d : ℝ) - 2) / 2) E τ q))

theorem global_cost {d : ℕ} {ν : ℝ} {τ : ℝ≥0∞} {q : ℝ → ℝ≥0∞}
    (hd : 3 ≤ d) (hv : 0 < ν) (hcal : Cal τ (series ν τ q))
    (ht : τ = ⊤) (s : LocalInput d ν τ q) :
    total (series ν τ q) < ⊤ := by
  rcases s with ⟨N,E,K,⟨u⟩⟩ | ⟨h5,E,⟨u⟩⟩
  · exact spectral_total u hd hv
      (lt_top_iff_ne_top.mpr ((global_iff_all hcal).mp ht N))
  · have hh : (5 : ℝ) ≤ d := by exact_mod_cast h5
    apply u.enter hv (by positivity) (by linarith)
    rw [ht]
    exact ENNReal.ofReal_lt_top

/-- The standalone cell result. The probabilistic premise only asserts
nullity of the finite-window failures. -/
theorem cell {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d : ℕ} {ν : ℝ} (hd : 3 ≤ d) (hv : 0 < ν)
    (τ : X → ℝ≥0∞) (q : X → ℝ → ℝ≥0∞)
    (hc : ∀ a, Cal (τ a) (series ν (τ a) (q a)))
    (ha : ∀ a, τ a = ⊤ → LocalInput d ν (τ a) (q a)) :
    (∀ a, total (series ν (τ a) (q a)) < ⊤ ↔ τ a = ⊤) ∧
    ((∀ n, μ {a | series ν (τ a) (q a) n = ⊤} = 0) ↔
      μ {a | total (series ν (τ a) (q a)) = ⊤} = 0) := by
  have hf : ∀ a, τ a = ⊤ → total (series ν (τ a) (q a)) < ⊤ :=
    fun a ht => global_cost hd hv (hc a) ht (ha a ht)
  exact ⟨fun a => total_iff (hc a) (hf a),
    (null_iff_windows μ τ (fun n a => series ν (τ a) (q a) n) hc hf).symm⟩

end MMSMPhysical.TotalAction
end
