import BUGEAUD_DURAND.RemoteEndpoint
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
First exact mathematical attachment to the remote Bugeaud–Durand declaration:
rational witnesses, monotonicity and supremum endpoint transfer, and a
dimension inequality receiver. The two arithmetic WX estimates and their
energy/Hausdorff cover implications are intentionally still open in Lean.
-/

namespace BugeaudDurand

open Set Filter
open scoped Topology ENNReal
open OMA.S_bugeaud_durand_cantor_irrationality_exponents

/-- Literal rational witness predicate in the remote exponent. -/
def rationalWitnesses (x t : ℝ) : Set (ℤ × ℤ) :=
  {pq | 0 < pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
    |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-t)}

/-- Strict approximation exponent set, restricting to irrational Cantor points. -/
def approximationSet (t : ℝ) : Set ℝ :=
  {x | x ∈ cantorSet ∧ Irrational x ∧ (rationalWitnesses x t).Infinite}

/-- Exact closed exponent stratum used by the remote theorem. -/
def exponentStratum (t : ℝ) : Set ℝ :=
  {x | x ∈ cantorSet ∧ Irrational x ∧ (t : EReal) ≤ irrationalityExponent x}

noncomputable def predictedDim (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max (δ / t) (δ + 2 / t - 1))

theorem BD_witness_antitone (x : ℝ) : Antitone (rationalWitnesses x) := by
  intro s t hst pq hpq
  rcases hpq with ⟨hq, hgcd, herr⟩
  refine ⟨hq, hgcd, herr.trans_le ?_⟩
  have hqZ : (1 : ℤ) ≤ pq.2 := by omega
  have hqR : (1 : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hqZ
  exact Real.rpow_le_rpow_of_exponent_le hqR (neg_le_neg hst)

theorem BD_positive_exponent_le (x t : ℝ) (ht : 0 < t)
    (hinf : (rationalWitnesses x t).Infinite) :
    (t : EReal) ≤ irrationalityExponent x := by
  unfold irrationalityExponent
  exact le_sSup (Set.mem_image_of_mem _ ⟨ht, hinf⟩)

theorem BD_infinite_below_exponent (x s : ℝ)
    (hs : (s : EReal) < irrationalityExponent x) :
    (rationalWitnesses x s).Infinite := by
  unfold irrationalityExponent at hs
  obtain ⟨z, ⟨t, ht, rfl⟩, hst⟩ := lt_sSup_iff.mp hs
  have hst' : s < t := EReal.coe_lt_coe_iff.mp hst
  exact ht.2.mono (BD_witness_antitone x hst'.le)

theorem BD_approx_subset_stratum {t : ℝ} (ht : 0 < t) :
    approximationSet t ⊆ exponentStratum t := by
  intro x hx
  exact ⟨hx.1, hx.2.1, BD_positive_exponent_le x t ht hx.2.2⟩

theorem BD_stratum_subset_approx {s t : ℝ} (hst : s < t) :
    exponentStratum t ⊆ approximationSet s := by
  intro x hx
  have h : (s : EReal) < irrationalityExponent x :=
    (EReal.coe_lt_coe_iff.mpr hst).trans_le hx.2.2
  exact ⟨hx.1, hx.2.1, BD_infinite_below_exponent x s h⟩

theorem BD_dim_stratum_upper {s t : ℝ} (hst : s < t) :
    dimH (exponentStratum t) ≤ dimH (approximationSet s) :=
  dimH_mono (BD_stratum_subset_approx hst)

theorem BD_dim_stratum_lower {t : ℝ} (ht : 0 < t) :
    dimH (approximationSet t) ≤ dimH (exponentStratum t) :=
  dimH_mono (BD_approx_subset_stratum ht)

/-- Continuity of the conjectured dimension function away from zero. -/
theorem BD_predicted_continuousAt (t : ℝ) (ht : t ≠ 0) :
    ContinuousAt predictedDim t := by
  have h1 : ContinuousAt (fun s : ℝ => δ / s) t :=
    continuousAt_const.div continuousAt_id ht
  have h2a : ContinuousAt (fun s : ℝ => (2 : ℝ) / s) t :=
    continuousAt_const.div continuousAt_id ht
  have h2 : ContinuousAt (fun s : ℝ => δ + 2 / s - 1) t :=
    (continuousAt_const.add h2a).sub continuousAt_const
  exact ENNReal.continuous_ofReal.continuousAt.comp (h1.max h2)

/-- Passing from strictly smaller approximation exponents to the remote
non-strict exponent threshold uses continuity, not an arithmetic hypothesis. -/
theorem BD_upper_from_strict_exponents (t : ℝ) (ht : 2 < t)
    (hApprox : ∀ s : ℝ, 2 < s → dimH (approximationSet s) ≤ predictedDim s) :
    dimH (exponentStratum t) ≤ predictedDim t := by
  have ht0 : t ≠ 0 := by linarith
  letI : NeBot (𝓝[Set.Iio t] t) := nhdsWithin_Iio_neBot le_rfl
  have hlim : Tendsto predictedDim (𝓝[Set.Iio t] t) (𝓝 (predictedDim t)) :=
    (BD_predicted_continuousAt t ht0).continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hst hs
  exact (BD_dim_stratum_upper hst).trans (hApprox s hs)

/-- Exact receiver into the remote proposition. The three dimension
inequalities are explicit bridge obligations; this does not discharge
the arithmetic inputs or claim a full conditional proof from them. -/
theorem BD_remote_from_approximation_dimensions
    (hAtTwo : dimH (exponentStratum 2) = predictedDim 2)
    (hUpper : ∀ t : ℝ, 2 < t → dimH (approximationSet t) ≤ predictedDim t)
    (hLower : ∀ t : ℝ, 2 < t → predictedDim t ≤ dimH (approximationSet t)) :
    RemoteEndpoint := by
  intro t ht
  change dimH (exponentStratum t) = predictedDim t
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
    exact hAtTwo
  · apply le_antisymm
    · exact BD_upper_from_strict_exponents t h hUpper
    · exact (hLower t h).trans (BD_dim_stratum_lower (by linarith))

#print axioms BD_witness_antitone
#print axioms BD_positive_exponent_le
#print axioms BD_infinite_below_exponent
#print axioms BD_approx_subset_stratum
#print axioms BD_stratum_subset_approx
#print axioms BD_dim_stratum_upper
#print axioms BD_dim_stratum_lower
#print axioms BD_predicted_continuousAt
#print axioms BD_upper_from_strict_exponents
#print axioms BD_remote_from_approximation_dimensions

end BugeaudDurand
