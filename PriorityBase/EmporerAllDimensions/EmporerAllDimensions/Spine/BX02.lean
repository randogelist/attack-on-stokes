import EmporerAllDimensions.Spine.Core
import Spine.Bridges.EuclideanSobolev
import ModifiedNSE.LatticeMoments
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-!
BX02, scalar amplitudes with positive spectral weight W. In the discrete
case of (8), take the index type to be the nonzero lattice and the amplitude
to be the norm of the spectrum. Finite tests determine the best constant
even when the index type is infinite. The last two theorems handle the sufficient
integer loss on the lattice and the sufficient real loss on Euclidean space.
Solenoidal extremizers and sharp necessity remain separate arguments.
-/

namespace EmporerAllDimensions.BX02

noncomputable section

open scoped BigOperators

section Estimates
variable {ι : Type*}

def lossTerm (W : ι → ℝ) (q : ℝ) (i : ι) : ℝ := W i ^ (-2 * q)

def weightedTerm (W : ι → ℝ) (m : ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  W i ^ m * |u i|

def energyTerm (W : ι → ℝ) (m : ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  (weightedTerm W m u i) ^ 2

def extremizer (W : ι → ℝ) (m q : ℝ) (i : ι) : ℝ :=
  W i ^ (-m - 2 * q)

variable {W : ι → ℝ} (hW : ∀ i, 0 < W i)
include hW

theorem loss_nonneg (q : ℝ) : 0 ≤ lossTerm W q :=
  fun i => Real.rpow_nonneg (hW i).le _

theorem weight_factor (m q : ℝ) (u : ι → ℝ) (i : ι) :
    weightedTerm W m u i = W i ^ (-q) * weightedTerm W (m + q) u i := by
  unfold weightedTerm
  rw [← mul_assoc, ← Real.rpow_add (hW i), show -q + (m + q) = m by ring]

theorem loss_square (q : ℝ) (i : ι) :
    (W i ^ (-q)) ^ 2 = lossTerm W q i := by
  unfold lossTerm
  rw [pow_two, ← Real.rpow_add (hW i), show -q + -q = -2 * q by ring]

/-- Equality in Cauchy–Schwarz holds term by term for the indicated amplitude. -/
theorem extremizer_terms (m q : ℝ) (i : ι) :
    weightedTerm W m (extremizer W m q) i = lossTerm W q i ∧
    energyTerm W (m + q) (extremizer W m q) i = lossTerm W q i := by
  have hp : 0 ≤ extremizer W m q i := Real.rpow_nonneg (hW i).le _
  constructor
  · unfold weightedTerm
    rw [abs_of_nonneg hp]
    unfold extremizer lossTerm
    rw [← Real.rpow_add (hW i), show m + (-m - 2 * q) = -2 * q by ring]
  · unfold energyTerm weightedTerm
    rw [abs_of_nonneg hp]
    unfold extremizer
    rw [← Real.rpow_add (hW i), show m + q + (-m - 2 * q) = -q by ring]
    exact loss_square hW q i

theorem finite_weighted_bound (S : Finset ι) (m q : ℝ) (u : ι → ℝ) :
    (∑ i ∈ S, weightedTerm W m u i) ≤
      Real.sqrt (∑ i ∈ S, lossTerm W q i) *
      Real.sqrt (∑ i ∈ S, energyTerm W (m + q) u i) := by
  calc
    _ = ∑ i ∈ S, W i ^ (-q) * weightedTerm W (m + q) u i :=
      Finset.sum_congr rfl fun i _ => weight_factor hW m q u i
    _ ≤ Real.sqrt (∑ i ∈ S, (W i ^ (-q)) ^ 2) *
        Real.sqrt (∑ i ∈ S, (weightedTerm W (m + q) u i) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S (fun i => W i ^ (-q)) (weightedTerm W (m + q) u)
    _ = _ := by simp only [loss_square hW q, energyTerm]

theorem finite_saturation (S : Finset ι) (m q : ℝ) :
    (∑ i ∈ S, weightedTerm W m (extremizer W m q) i) = (∑ i ∈ S, lossTerm W q i) ∧
    (∑ i ∈ S, energyTerm W (m + q) (extremizer W m q) i) = (∑ i ∈ S, lossTerm W q i) :=
  ⟨Finset.sum_congr rfl fun i _ => (extremizer_terms hW m q i).1,
   Finset.sum_congr rfl fun i _ => (extremizer_terms hW m q i).2⟩

/-- An equivalence with the exact least nonnegative constant, including the empty set. -/
theorem finite_bound_iff (S : Finset ι) (m q C : ℝ) (hC : 0 ≤ C) :
    (∀ u : ι → ℝ, (∑ i ∈ S, weightedTerm W m u i) ≤
      C * Real.sqrt (∑ i ∈ S, energyTerm W (m + q) u i)) ↔
      Real.sqrt (∑ i ∈ S, lossTerm W q i) ≤ C := by
  constructor
  · intro h
    have hh := h (extremizer W m q)
    obtain ⟨h₁, h₂⟩ := finite_saturation hW S m q
    rw [h₁, h₂] at hh
    have hL : 0 ≤ ∑ i ∈ S, lossTerm W q i :=
      Finset.sum_nonneg fun i _ => loss_nonneg hW q i
    rcases (Real.sqrt_nonneg (∑ i ∈ S, lossTerm W q i)).eq_or_lt with hz | hp
    · exact hz.symm.le.trans hC
    · apply le_of_mul_le_mul_right _ hp
      rw [Real.mul_self_sqrt hL]
      exact hh
  · intro h u
    exact (finite_weighted_bound hW S m q u).trans
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

/-- Uniform finite tests detect divergence as well as the optimal square-root loss. -/
theorem uniform_bound_iff (m q C : ℝ) (hC : 0 ≤ C) :
    (∀ (S : Finset ι) (u : ι → ℝ), (∑ i ∈ S, weightedTerm W m u i) ≤
      C * Real.sqrt (∑ i ∈ S, energyTerm W (m + q) u i)) ↔
      Summable (lossTerm W q) ∧ Real.sqrt (∑' i, lossTerm W q i) ≤ C := by
  constructor
  · intro h
    have hb : ∀ S : Finset ι, (∑ i ∈ S, lossTerm W q i) ≤ C ^ 2 :=
      fun S => (Real.sqrt_le_iff.mp ((finite_bound_iff hW S m q C hC).mp (h S))).2
    exact ⟨summable_of_sum_le (loss_nonneg hW q) hb,
      Real.sqrt_le_iff.mpr ⟨hC, Real.tsum_le_of_sum_le (loss_nonneg hW q) hb⟩⟩
  · rintro ⟨hs, hc⟩ S
    apply (finite_bound_iff hW S m q C hC).mpr
    exact (Real.sqrt_le_sqrt (hs.sum_le_tsum S (fun i _ => loss_nonneg hW q i))).trans hc

/-- The embedding holds for every array with summable weighted energy. -/
theorem infinite_weighted_bound (m q : ℝ) (u : ι → ℝ)
    (hL : Summable (lossTerm W q)) (hE : Summable (energyTerm W (m + q) u)) :
    Summable (weightedTerm W m u) ∧
    (∑' i, weightedTerm W m u i) ≤
      Real.sqrt (∑' i, lossTerm W q i) * Real.sqrt (∑' i, energyTerm W (m + q) u i) := by
  have hn : 0 ≤ weightedTerm W m u :=
    fun i => mul_nonneg (Real.rpow_nonneg (hW i).le _) (abs_nonneg _)
  have hb : ∀ S : Finset ι, (∑ i ∈ S, weightedTerm W m u i) ≤
      Real.sqrt (∑' i, lossTerm W q i) * Real.sqrt (∑' i, energyTerm W (m + q) u i) := by
    intro S
    have h := (uniform_bound_iff hW m q _ (Real.sqrt_nonneg (∑' i, lossTerm W q i))).mpr
      ⟨hL, le_rfl⟩ S u
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hE.sum_le_tsum S (fun i _ => sq_nonneg (weightedTerm W (m + q) u i))))
      (Real.sqrt_nonneg _))
  exact ⟨summable_of_sum_le hn hb, Real.tsum_le_of_sum_le hn hb⟩

/-- On the single weighted Hilbert level the extremizer itself is admissible
whenever the loss series converges. Its finite restrictions were used above
to test the all-orders levels. -/
theorem infinite_saturation (m q : ℝ) (hL : Summable (lossTerm W q)) :
    Summable (energyTerm W (m + q) (extremizer W m q)) ∧
    Summable (weightedTerm W m (extremizer W m q)) ∧
    (∑' i, weightedTerm W m (extremizer W m q) i) =
      Real.sqrt (∑' i, lossTerm W q i) *
      Real.sqrt (∑' i, energyTerm W (m + q) (extremizer W m q) i) := by
  have he : energyTerm W (m + q) (extremizer W m q) = lossTerm W q :=
    funext fun i => (extremizer_terms hW m q i).2
  have hw : weightedTerm W m (extremizer W m q) = lossTerm W q :=
    funext fun i => (extremizer_terms hW m q i).1
  rw [he, hw]
  exact ⟨hL, hL, (Real.mul_self_sqrt (tsum_nonneg fun i => loss_nonneg hW q i)).symm⟩

end Estimates

open MeasureTheory AttackOnStokes.Bridges

def radial {d : ℕ} (k : Lattice d) : ℝ := Real.sqrt (weightSq k)

theorem weight_lower {d : ℕ} (k : Lattice d) :
    1 ≤ radial k ∧ ∀ j, |(k j : ℝ)| ≤ radial k := by
  let S := ∑ j : Fin d, (k j : ℝ) ^ 2
  have hn : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hs : S ≤ 4 * Real.pi ^ 2 * S :=
    le_mul_of_one_le_left hn FourierScale.one_le_four_pi_sq
  have hw : 1 + S ≤ weightSq k := add_le_add le_rfl hs
  have hg : 0 ≤ weightSq k := by linarith
  have he : radial k ^ 2 = weightSq k := Real.sq_sqrt hg
  have hp : 0 ≤ radial k := Real.sqrt_nonneg _
  constructor
  · apply (sq_le_sq₀ zero_le_one hp).mp
    linarith
  · intro j
    have hj : (k j : ℝ) ^ 2 ≤ S :=
      Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
    apply (sq_le_sq₀ (abs_nonneg _) hp).mp
    rw [sq_abs, he]
    linarith

theorem lattice_loss (d q : ℕ) (hq : d < 2 * q) :
    Summable (lossTerm (radial (d := d)) (q : ℝ)) := by
  let w := fun k : Lattice d => radial k ^ (2 * q)
  have hw (k : Lattice d) : 1 ≤ w k := one_le_pow₀ (weight_lower k).1
  let f := fun k : Lattice d => (((w k)⁻¹ : ℝ) : ℂ)
  have hn (k : Lattice d) : ‖f k‖ = (w k)⁻¹ := by
    change ‖(((w k)⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
      (zero_lt_one.trans_le (hw k)))]
  have hs := ModifiedNSE.LatticeMoments.moment_summable_of_power_bound f 0
      ((d : ℝ) + 1) (by
    intro k
    simp only [Nat.zero_add, hn]
    have hc (j : Fin d) : |(k j : ℝ)| ^ (d + 1) ≤ w k :=
      (pow_le_pow_left₀ (abs_nonneg _) ((weight_lower k).2 j) _).trans
        (pow_le_pow_right₀ (weight_lower k).1 (show d + 1 ≤ 2 * q from hq))
    have ht : (∑ j : Fin d, |(k j : ℝ)| ^ (d + 1)) ≤ (d : ℝ) * w k := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (zero_lt_one.trans_le (hw k))).mpr
    linarith [hw k])
  have he : lossTerm (radial (d := d)) (q : ℝ) = fun k => (w k)⁻¹ := by
    funext k
    unfold lossTerm
    rw [show -2 * (q : ℝ) = -((2 * q : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (zero_le_one.trans (weight_lower k).1), Real.rpow_natCast]
  rw [he]
  simpa only [hn, ModifiedNSE.LatticeMoments.wienerWeight, pow_zero, one_mul] using hs

theorem euclidean_loss (d : ℕ) (q : ℝ) (hq : (d : ℝ) < 2 * q) :
    Integrable (fun ξ : EuclideanSobolev.Space d => EuclideanSobolev.weight ξ ^ (-q)) := by
  have hg : (Module.finrank ℝ (EuclideanSobolev.Space d) : ℝ) < 2 * q := by
    simpa [EuclideanSobolev.Space] using hq
  have hi := integrable_rpow_neg_one_add_norm_sq hg (μ := volume)
  rw [show -(2 * q) / 2 = -q by ring] at hi
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold EuclideanSobolev.weight
    fun_prop
  · have hw : 1 + ‖ξ‖ ^ 2 ≤ EuclideanSobolev.weight ξ :=
      add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg ‖ξ‖) FourierScale.one_le_four_pi_sq)
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos.le.trans hw) _)]
    exact Real.rpow_le_rpow_of_nonpos hpos hw (by linarith [Nat.cast_nonneg (α := ℝ) d])

end
end EmporerAllDimensions.BX02
