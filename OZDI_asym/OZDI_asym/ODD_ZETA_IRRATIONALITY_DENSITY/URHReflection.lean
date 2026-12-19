import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reflection around 1/2 from the vanishing odd binomial rows. -/

noncomputable section

namespace Secondgen.Admission.OddURH

/-- The same finite binomial identity computes the complex row and its
real absolute majorant. Terms beyond the degree vanish identically. -/
private theorem reflection_binomial {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (n : ℕ) (v a w : R) :
    HasSum (fun l : ℕ => (n.choose l : R) * v ^ n * a * w ^ l)
      (a * (v * (w + 1)) ^ n) := by
  have he : a * (v * (w + 1)) ^ n =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * v ^ n * a * w ^ l := by
    rw [mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [one_pow, mul_one]
    ac_rfl
  rw [he]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1)) ?_
  intro l hl
  have hlt : n < l := Nat.lt_of_succ_le (not_lt.mp (fun h => hl (Finset.mem_range.mpr h)))
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_mul]

private def reflectionEntry (d : ℕ → ℂ) (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((2 * p.1 + 2).choose p.2 : ℂ) * (1 / 2 : ℂ) ^ (2 * p.1 + 2) *
    d p.1 * (2 * z) ^ p.2

private theorem reflection_row (d : ℕ → ℂ) (z : ℂ) (j : ℕ) :
    HasSum (fun l => reflectionEntry d z (j, l))
      (d j * ((1 / 2 : ℂ) + z) ^ (2 * j + 2)) := by
  have h := reflection_binomial (2 * j + 2) (1 / 2 : ℂ) (d j) (2 * z)
  rw [show (1 / 2 : ℂ) * (2 * z + 1) = 1 / 2 + z by ring] at h
  exact h

private theorem reflection_norm_row (d : ℕ → ℂ) (z : ℂ) (j : ℕ) :
    HasSum (fun l => ‖reflectionEntry d z (j, l)‖)
      (‖d j‖ * (1 / 2 + ‖z‖) ^ (2 * j + 2)) := by
  have h := reflection_binomial (2 * j + 2) (1 / 2 : ℝ) ‖d j‖ (2 * ‖z‖)
  rw [show (1 / 2 : ℝ) * (2 * ‖z‖ + 1) = 1 / 2 + ‖z‖ by ring] at h
  refine h.congr_fun ?_
  intro l
  simp only [reflectionEntry, norm_mul, norm_pow, Complex.norm_natCast, norm_div,
    norm_one, Complex.norm_two]

private theorem reflection_summable {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ < 1 / 10) : Summable (reflectionEntry d z) := by
  have hr : 0 ≤ 1 / 2 + ‖z‖ := by positivity
  have hr' : 1 / 2 + ‖z‖ < 1 := by linarith
  have hgeo : Summable (fun j : ℕ => B * (1 / 2 + ‖z‖) ^ j) :=
    (summable_geometric_of_lt_one hr hr').mul_left B
  apply summable_norm_iff.mp
  refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖reflectionEntry d z p‖)
    (fun _ => norm_nonneg _)).mpr ⟨fun j => (reflection_norm_row d z j).summable, ?_⟩
  refine Summable.of_nonneg_of_le ?_ ?_ hgeo
  · intro j
    exact tsum_nonneg fun l => norm_nonneg (reflectionEntry d z (j, l))
  · intro j
    rw [(reflection_norm_row d z j).tsum_eq]
    have he : j ≤ 2 * j + 2 := by omega
    exact mul_le_mul (hb j) (pow_le_pow_of_le_one hr hr'.le he)
      (pow_nonneg hr _) ((norm_nonneg _).trans (hb 0))

private theorem reflection_columns {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ < 1 / 10) :
    (∑' j : ℕ, d j * ((1 / 2 : ℂ) + z) ^ (2 * j + 2)) =
      ∑' l : ℕ, ∑' j : ℕ, reflectionEntry d z (j, l) := by
  have ht := reflection_summable hb hz
  have hrows : HasSum (fun j => d j * ((1 / 2 : ℂ) + z) ^ (2 * j + 2))
      (∑' p, reflectionEntry d z p) :=
    ht.hasSum.prod_fiberwise (reflection_row d z)
  have hs : HasSum (fun p : ℕ × ℕ => reflectionEntry d z p.swap)
      (∑' p, reflectionEntry d z p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ht.hasSum
  have hcols : HasSum (fun l : ℕ => ∑' j : ℕ, reflectionEntry d z (j, l))
      (∑' p, reflectionEntry d z p) :=
    hs.prod_fiberwise fun l => (hs.summable.prod_factor l).hasSum
  exact hrows.tsum_eq.trans hcols.tsum_eq.symm

private theorem reflection_odd_column {d : ℕ → ℂ}
    (ho : ∀ m : ℕ, HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * m + 1) : ℂ) * (1 / 2 : ℂ) ^ (2 * j + 2) * d j) 0)
    (z : ℂ) (m : ℕ) :
    (∑' j : ℕ, reflectionEntry d z (j, 2 * m + 1)) = 0 := by
  have h := (ho m).mul_right ((2 * z) ^ (2 * m + 1))
  rw [zero_mul] at h
  exact h.tsum_eq

/-- In the expansion around 1/2, every odd column sums to zero.
The even columns are invariant under replacement of z by −z. -/
theorem half_reflection {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    (ho : ∀ m : ℕ, HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * m + 1) : ℂ) * (1 / 2 : ℂ) ^ (2 * j + 2) * d j) 0)
    {z : ℂ} (hz : ‖z‖ < 1 / 10) :
    (∑' j : ℕ, d j * ((1 / 2 : ℂ) + z) ^ (2 * j + 2)) =
      ∑' j : ℕ, d j * ((1 / 2 : ℂ) - z) ^ (2 * j + 2) := by
  have hn : ‖-z‖ < 1 / 10 := by rwa [norm_neg]
  rw [sub_eq_add_neg, reflection_columns hb hz, reflection_columns hb hn]
  refine tsum_congr fun l => ?_
  rcases Nat.even_or_odd l with he | ⟨m, rfl⟩
  · refine tsum_congr fun j => ?_
    simp only [reflectionEntry, mul_neg, he.neg_pow]
  · rw [reflection_odd_column ho z m, reflection_odd_column ho (-z) m]

#print axioms half_reflection

end Secondgen.Admission.OddURH

end
