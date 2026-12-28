import MMSMPhysical.TotalAction.Realize.Spine.Scalar
import MMSMPhysical.TotalAction.Realize.Spine.Lift
import MMSMPhysical.TotalAction.Realize.Spine.Energy
import MMSMPhysical.TotalAction.Realize.Spine.Late

/-!
BX32 and BX34. Real action on compact windows and its supremum.
Calibration enters the converse at a finite lifetime.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace MMSMPhysical.TotalAction.Realize

variable {d : ℕ} {ν T : ℝ} {e A R : ℝ → ℝ} {q : ℝ → ℝ≥0∞}

/-- Compactness bounds the square of the observed charge. -/
theorem finite_window (hv : 0 < ν) (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) (T : ℝ) :
    cost ν ⊤ q T < ⊤ := by
  have h : ContinuousOn (fun t => R t ^ 2) (Icc 0 T) :=
    (hc.mono (show Icc 0 T ⊆ Ici 0 from fun _ hx => hx.1)).pow 2
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image h
  refine cost_finite hv T (b := ENNReal.ofReal B) ENNReal.ofReal_lt_top ?_
  intro r hr
  rw [hq r hr.1]
  exact ENNReal.ofReal_le_ofReal (hB ⟨r,⟨hr.1,hr.2.le⟩,rfl⟩)

/-- The d = 2 route uses R² ≤ e A, with e the squared kinetic norm. -/
theorem two_cost (hv : 0 < ν) (w : OnRay ν e A R)
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (hi : ∀ t, 0 < t → R t ^ 2 ≤ e t * A t) (ht : 0 < T) :
    cost ν ⊤ q T ≤ ENNReal.ofReal ((e 0 ^ 2 - e T ^ 2) / (4 * ν ^ 4)) := by
  let P := fun t => e t ^ 2 + 4 * ν ^ 4 * (cost ν ⊤ q t).toReal
  let dP := fun t => 2 * e t * (-(2 * ν * A t)) + 4 * ν ^ 4 * (R t ^ 2 / ν ^ 3)
  have hc : ContinuousOn P (Icc 0 T) :=
    ((w T ht).kinetic.pow 2).add (continuousOn_const.mul
      ((Late.cost_continuous hv w.continuous hq).mono (fun _ hx => hx.1)))
  have hp (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt P (dP t) t := by
    have hh := (((w T ht).balance t h).pow 2).add
      ((Late.cost_deriv hv w.continuous hq h.1).const_mul (4 * ν ^ 4))
    simpa [P, dP, mul_assoc] using! hh
  have hn (t : ℝ) (h : t ∈ Ioo 0 T) : dP t ≤ 0 := by
    have hh : 4 * ν ^ 4 * (R t ^ 2 / ν ^ 3) = 4 * ν * R t ^ 2 := by
      field_simp <;> ring
    unfold dP
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_left (hi t h.1) hv.le]
  have hb : P T ≤ P 0 :=
    Weighted.first_crossing ht.le hc hp (lt_add_one (P 0)) (fun t h _ => hn t h)
  unfold P at hb
  rw [Late.cost_zero hv w.continuous hq] at hb
  have hf := finite_window hv w.continuous hq T
  refine (ENNReal.ofReal_toReal hf.ne).ge.trans (ENNReal.ofReal_le_ofReal ?_)
  apply (le_div_iff₀ (by positivity : 0 < 4 * ν ^ 4)).mpr
  linarith only [hb]

theorem two_total (hv : 0 < ν) (w : OnRay ν e A R)
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (hi : ∀ t, 0 < t → R t ^ 2 ≤ e t * A t) :
    total (series ν ⊤ q) < ⊤ := by
  refine finite_total_of_bound (B := ENNReal.ofReal (e 0 ^ 2 / (4 * ν ^ 4)))
    ENNReal.ofReal_lt_top ?_
  intro n
  exact (two_cost hv w hq hi (horizon_pos n)).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)))

theorem strips_total (hd : 3 ≤ d) (hv : 0 < ν)
    (w : OnRay ν e A R) (s : Strips d ν (e 0) R)
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) :
    total (series ν ⊤ q) < ⊤ := by
  obtain ⟨n,⟨p⟩⟩ := spectral_on_ray hd hv w s hq
  exact spectral_total p hd hv (finite_window hv w.continuous hq (horizon n))

/-- The factor 2^d − 1 comes from the exact differences of successive
masked energies. Finiteness of the total is an intermediate conclusion. -/
theorem sharp_tail (hd : 3 ≤ d) (hv : 0 < ν)
    (w : OnRay ν e A R) (s : Strips d ν (e 0) R)
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ T, horizon N ≤ T →
      (total (series ν ⊤ q)).toReal - (cost ν ⊤ q T).toReal ≤
        (scale d ν ^ (d - 1) * (((2 : ℝ) ^ d - 1) * e 0) ^ 2) /
          (((d - 2 : ℕ) : ℝ) * ν ^ 3 * T ^ (d - 2)) := by
  obtain ⟨N,hn,hs⟩ := one_horizon hd hv (e 0)
  refine ⟨N,hn,?_⟩
  intro T hT
  have ht := (horizon_pos _).trans_le hT
  exact Late.tail_le hd hv w.continuous hq (strips_total hd hv w s hq) ht
    (fun t h => strips_sharp hd hv w.energy_nonneg s (ht.trans_le h) (hs t (hT.trans h)))

/-- Generic version of the all-dimension bridge. -/
def Observations (d : ℕ) (ν : ℝ) (q : ℝ → ℝ≥0∞) : Prop :=
  ∃ e A R : ℝ → ℝ, OnRay ν e A R ∧
    (∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) ∧
    ((d = 2 ∧ ∀ t, 0 < t → R t ^ 2 ≤ e t * A t) ∨ (3 ≤ d ∧ Strips d ν (e 0) R))

theorem observations_total (hv : 0 < ν) (h : Observations d ν q) :
    total (series ν ⊤ q) < ⊤ := by
  obtain ⟨e,A,R,w,hq,hcase⟩ := h
  rcases hcase with ⟨_,hi⟩ | ⟨hd,s⟩
  · exact two_total hv w hq hi
  · exact strips_total hd hv w s hq

theorem observed_cell {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hv : 0 < ν) (τ : X → ℝ≥0∞) (f : X → ℝ → ℝ≥0∞)
    (hc : ∀ a, Cal (τ a) (series ν (τ a) (f a)))
    (ha : ∀ a, τ a = ⊤ → Observations d ν (f a)) :
    (∀ a, total (series ν (τ a) (f a)) < ⊤ ↔ τ a = ⊤) ∧
    ((∀ n, μ {a | series ν (τ a) (f a) n = ⊤} = 0) ↔
      μ {a | total (series ν (τ a) (f a)) = ⊤} = 0) := by
  have hf (a : X) (ht : τ a = ⊤) : total (series ν (τ a) (f a)) < ⊤ := by
    rw [ht]
    exact observations_total hv (ha a ht)
  exact ⟨fun a => total_iff (hc a) (hf a),
    (null_iff_windows μ τ (fun n a => series ν (τ a) (f a) n) hc hf).symm⟩

end MMSMPhysical.TotalAction.Realize
end
