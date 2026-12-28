import MMSMPhysical.TotalAction.Spine.Windows
import MMSMPhysical.TotalAction.Spine.Dyadic

/-!
Comparison against a constant on the *new* part of a window. Only the
indicator majorant needs to be measurable. Time endpoints are those of
MMSMQuantumExclusion.Evolution.action.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.TotalAction

def density (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) (T : ℝ) (t : ℝ) : ℝ≥0∞ := by
  classical
  exact if 0 ≤ t ∧ t < T ∧ ENNReal.ofReal t < τ then q t else 0

def cost (ν : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ :=
  ((ENNReal.ofReal ν) ^ 3)⁻¹ * ∫⁻ t : ℝ, density τ q T t

def horizon (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)

def series (ν : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  cost ν τ q (horizon n)

variable {ν T S : ℝ} {τ : ℝ≥0∞} {q : ℝ → ℝ≥0∞}

theorem cost_mono (ν : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) :
    Monotone (cost ν τ q) := by
  intro s t hst
  unfold cost
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  apply lintegral_mono
  intro r
  unfold density
  by_cases hs : 0 ≤ r ∧ r < s ∧ ENNReal.ofReal r < τ
  · have ht : 0 ≤ r ∧ r < t ∧ ENNReal.ofReal r < τ := ⟨hs.1, hs.2.1.trans_le hst, hs.2.2⟩
    rw [if_pos hs, if_pos ht] <;> exact le_rfl
  · rw [if_neg hs]
    exact bot_le

theorem series_mono (ν : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) :
    Monotone (series ν τ q) := by
  intro n m h
  exact cost_mono ν τ q (show horizon n ≤ horizon m from
    Nat.cast_le.mpr (Nat.succ_le_succ h))

theorem cost_add (ν : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) (S T : ℝ) (b : ℝ≥0∞)
    (h : ∀ t ∈ Ico S T, q t ≤ b) :
    cost ν τ q T ≤ cost ν τ q S +
      ((ENNReal.ofReal ν) ^ 3)⁻¹ * (b * ENNReal.ofReal (T - S)) := by
  classical
  let f := (Ico S T).indicator (fun _ : ℝ => b)
  have hm : Measurable f := measurable_const.indicator measurableSet_Ico
  have hi : (∫⁻ t, f t) = b * ENNReal.ofReal (T - S) := by
    unfold f
    rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
  unfold cost
  rw [← hi, ← mul_add, ← lintegral_add_right _ hm]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  apply lintegral_mono
  intro t
  change density τ q T t ≤ density τ q S t + f t
  unfold density
  by_cases ht : 0 ≤ t ∧ t < T ∧ ENNReal.ofReal t < τ
  · rw [if_pos ht]
    by_cases hs : t < S
    · rw [if_pos (show 0 ≤ t ∧ t < S ∧ ENNReal.ofReal t < τ from ⟨ht.1, hs, ht.2.2⟩)]
      exact le_add_of_nonneg_right bot_le
    · have hmem : t ∈ Ico S T := ⟨not_lt.mp hs, ht.2.1⟩
      have hf : f t = b := Set.indicator_of_mem hmem _
      rw [hf]
      exact (h t hmem).trans (le_add_of_nonneg_left bot_le)
  · rw [if_neg ht]
    exact bot_le

theorem cost_finite (hv : 0 < ν) (T : ℝ) {b : ℝ≥0∞} (hb : b < ⊤)
    (h : ∀ t ∈ Ico 0 T, q t ≤ b) : cost ν τ q T < ⊤ := by
  have hz : cost ν τ q 0 = 0 := by
    have hh : density τ q 0 = fun _ => 0 := by
      funext t
      unfold density
      exact if_neg (fun h : 0 ≤ t ∧ t < 0 ∧ ENNReal.ofReal t < τ => h.2.1.not_ge h.1)
    rw [cost, hh, lintegral_zero, mul_zero]
  have hi := cost_add ν τ q 0 T b h
  rw [hz, zero_add] at hi
  refine hi.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ?_ ?_))
  · exact ENNReal.inv_ne_top.mpr (pow_ne_zero 3 (ENNReal.ofReal_ne_zero_iff.mpr hv))
  · exact ENNReal.mul_ne_top hb.ne ENNReal.ofReal_ne_top

/-- B in the time summation is exactly N times the viscosity factor. -/
def price (ν : ℝ) (N : ℕ) : ℝ := (ν ^ 3)⁻¹ * (N : ℝ)

theorem block_price (hv : 0 < ν) (N j : ℕ) (R : ℝ)
    (h : ∀ t ∈ Ico (horizon (N * 2 ^ j)) (horizon (N * 2 ^ (j+1))),
      q t ≤ ENNReal.ofReal (R ^ 2)) :
    series ν τ q (N * 2 ^ (j+1)) ≤ series ν τ q (N * 2 ^ j) +
      ENNReal.ofReal (price ν N * (2 : ℝ) ^ j * R ^ 2) := by
  have he : horizon (N * 2 ^ (j+1)) - horizon (N * 2 ^ j) =
      (N : ℝ) * 2 ^ j := by
    unfold horizon
    push_cast
    rw [pow_succ]
    ring
  refine (cost_add ν τ q _ _ _ h).trans ?_
  rw [he]
  have heq : price ν N * (2 : ℝ) ^ j * R ^ 2 =
      (ν ^ 3)⁻¹ * (R ^ 2 * ((N : ℝ) * 2 ^ j)) := by
    unfold price
    ring
  rw [heq, ENNReal.ofReal_mul (by positivity : 0 ≤ (ν ^ 3)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity : 0 < ν ^ 3), ENNReal.ofReal_pow hv.le,
    ENNReal.ofReal_mul (sq_nonneg R)]
    <;> exact le_rfl

/-- Only per-time spectral data are required. No integrated action bound
or choice of maximizers is part of this input. -/
structure Spectral (d N : ℕ) (E K : ℝ) (q : ℝ → ℝ≥0∞) where
  start : 1 ≤ N
  energy : 0 ≤ E
  scale : 0 ≤ K
  R : ℝ → ℝ
  continuous : ContinuousOn R (Ici (horizon N))
  charge : ∀ t, horizon N ≤ t → q t = ENNReal.ofReal (R t ^ 2)
  shells : ∀ t, horizon N ≤ t →
    ∃ k : ℝ, k ^ 2 * t ≤ K ∧ Nonempty (Dyadic.Terminal d E k (R t))

variable {d N : ℕ} {E K : ℝ}

theorem Spectral.toTail (s : Spectral d N E K q) (hd : 3 ≤ d)
    (hv : 0 < ν) (hf : series ν τ q N < ⊤) :
    Dyadic.TailData d N E K (price ν N) (series ν τ q) := by
  refine ⟨hd, s.start, s.energy, s.scale, (by unfold price; positivity),
    series_mono ν τ q, hf, ?_⟩
  intro j
  let L := horizon (N * 2 ^ j)
  let U := horizon (N * 2 ^ (j+1))
  have hl : horizon N ≤ L := by
    exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.le_mul_of_pos_right _ (by positivity)))
  have hlu : L ≤ U := by
    unfold L U horizon
    apply Nat.cast_le.mpr
    rw [pow_succ, ← mul_assoc]
    omega
  have hs : Icc L U ⊆ Ici (horizon N) := fun _ h => hl.trans h.1
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hlu) (s.continuous.mono hs)
  obtain ⟨k, hk, hu⟩ := s.shells t (hs ht)
  refine ⟨k, s.R t, hu, ?_, block_price hv N j (s.R t) ?_⟩
  · have hlt : (2 : ℝ) ^ j ≤ t := by
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast s.start
      have hL : (2 : ℝ) ^ j ≤ L := by
        unfold L horizon
        push_cast
        exact (le_mul_of_one_le_left (by positivity) hN).trans
          (le_add_of_nonneg_right zero_le_one)
      exact hL.trans ht.1
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)]
    exact (mul_le_mul_of_nonneg_left hlt (sq_nonneg k)).trans hk
  · intro r hr
    have hr' : r ∈ Icc L U := ⟨hr.1, hr.2.le⟩
    rw [s.charge r (hs hr')]
    obtain ⟨_, _, ⟨u⟩⟩ := s.shells r (hs hr')
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ u.hR (hm hr') 2)

theorem spectral_total (s : Spectral d N E K q) (hd : 3 ≤ d)
    (hv : 0 < ν) (hf : series ν τ q N < ⊤) :
    total (series ν τ q) < ⊤ :=
  Dyadic.total_lt_top (s.toTail hd hv hf)

end MMSMPhysical.TotalAction
end
