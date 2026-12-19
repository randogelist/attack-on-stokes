import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Euler transformation for the alternating binomial differences

Invert the finite transform before exchanging the two sums. A bound on
the differences controls the absolute row sums by a geometric series
with ratio 2‖t‖².
-/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem euler_pascal (g : ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℂ) * g j) =
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * g j) +
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * g (j + 1)) := by
  have he : (∑ j ∈ Finset.range (k + 1 + 1), (k.choose j : ℂ) * g j) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * g j := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
      Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ'] at he
  rw [Finset.sum_range_succ', ← he]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one]
  ring

private theorem euler_step (d : ℕ → ℂ) (k : ℕ) :
    delta d (k + 1) = delta d k - delta (fun j => d (j + 1)) k := by
  simpa only [delta, pow_succ, mul_one, neg_mul, mul_neg, ← mul_assoc,
    Finset.sum_neg_distrib, sub_eq_add_neg] using
    euler_pascal (fun j => (-1 : ℂ) ^ j * d j) k

private theorem euler_diff (d : ℕ → ℂ) (k : ℕ) :
    delta d (k + 1) = delta (fun j => d j - d (j + 1)) k := by
  rw [euler_step]
  simp only [delta, mul_sub, Finset.sum_sub_distrib]

theorem delta_involutive (d : ℕ → ℂ) (j : ℕ) : delta (delta d) j = d j := by
  induction j generalizing d with
  | zero => simp [delta]
  | succ j ih =>
    have he : (fun k => delta d k - delta d (k + 1)) = delta (fun k => d (k + 1)) := by
      funext k
      rw [euler_step d k, sub_sub_cancel]
    rw [euler_diff, he, ih]

private def eulerEntry (d : ℕ → ℂ) (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  (p.1.choose p.2 : ℂ) * (-1 : ℂ) ^ p.2 * delta d p.2 * z ^ (p.1 + 1)

private theorem euler_zero (d : ℕ → ℂ) (z : ℂ) (j k : ℕ)
    (hk : k ∉ Finset.range (j + 1)) : eulerEntry d z (j, k) = 0 := by
  have h : j < k := by
    rw [Finset.mem_range] at hk
    omega
  simp [eulerEntry, Nat.choose_eq_zero_of_lt h]

private theorem euler_row (d : ℕ → ℂ) (z : ℂ) (j : ℕ) :
    HasSum (fun k => eulerEntry d z (j, k)) (d j * z ^ (j + 1)) := by
  have he : (∑ k ∈ Finset.range (j + 1), eulerEntry d z (j, k)) =
      d j * z ^ (j + 1) := by
    simp only [eulerEntry, ← Finset.sum_mul]
    exact congrArg (fun w : ℂ => w * z ^ (j + 1)) (delta_involutive d j)
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero (euler_zero d z j)

private theorem euler_norm_row {d : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖delta d k‖ ≤ B)
    (z : ℂ) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), ‖eulerEntry d z (j, k)‖) ≤
      (2 * ‖z‖) ^ j * (B * ‖z‖) := by
  have hs : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * B * ‖z‖ ^ (j + 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [eulerEntry, norm_mul, norm_pow, Complex.norm_natCast, norm_neg, norm_one,
        one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb k) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hs, mul_pow, pow_succ]
      ring

private theorem euler_summable {d : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖delta d k‖ ≤ B)
    {z : ℂ} (hz : 2 * ‖z‖ < 1) : Summable (eulerEntry d z) := by
  have hrow (j : ℕ) : HasSum (fun k => ‖eulerEntry d z (j, k)‖)
      (∑ k ∈ Finset.range (j + 1), ‖eulerEntry d z (j, k)‖) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [euler_zero d z j k hk, norm_zero]
  apply summable_norm_iff.mp
  refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖eulerEntry d z p‖)
    (fun _ => norm_nonneg _)).mpr ⟨fun j => (hrow j).summable, ?_⟩
  have hs := (summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖z‖) hz).mul_right
    (B * ‖z‖)
  refine hs.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
  intro j
  rw [(hrow j).tsum_eq]
  exact euler_norm_row hb z j

private theorem euler_column_value (v z : ℂ) (k : ℕ) :
    z / (1 - z) * (v * (-(z / (1 - z))) ^ k) =
      ((-1 : ℂ) ^ k * v * z ^ (k + 1)) * (1 / (1 - z) ^ (k + 1)) := by
  rw [neg_pow, div_pow, pow_succ z, pow_succ (1 - z)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem euler_column (d : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun j => eulerEntry d z (j, k))
      (z / (1 - z) * (delta d k * (-(z / (1 - z))) ^ k)) := by
  have hzero : (∑ j ∈ Finset.range k, eulerEntry d z (j, k)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply euler_zero
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← hasSum_nat_add_iff' k, hzero, sub_zero, euler_column_value]
  refine ((hasSum_choose_mul_geometric_of_norm_lt_one k hz).mul_left
    ((-1 : ℂ) ^ k * delta d k * z ^ (k + 1))).congr_fun ?_
  intro j
  dsimp only [eulerEntry]
  rw [Nat.add_assoc, pow_add]
  ring

theorem euler_series_sq {d : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖delta d k‖ ≤ B)
    {z : ℂ} (hz : 2 * ‖z‖ < 1) :
    (∑' j : ℕ, d j * z ^ (j + 1)) =
      (z / (1 - z)) * ∑' k : ℕ, delta d k * (-(z / (1 - z))) ^ k := by
  have hs := (euler_summable hb hz).hasSum
  have hr := hs.prod_fiberwise (g := fun j => d j * z ^ (j + 1)) (euler_row d z)
  have hswap : HasSum (fun p : ℕ × ℕ => eulerEntry d z p.swap)
      (∑' p, eulerEntry d z p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs
  have hc := hswap.prod_fiberwise
    (g := fun k => z / (1 - z) * (delta d k * (-(z / (1 - z))) ^ k))
    (euler_column d (by linarith : ‖z‖ < 1))
  rw [← tsum_mul_left]
  exact hr.tsum_eq.trans hc.tsum_eq.symm

theorem euler_series {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖delta d j‖ ≤ B)
    {t : ℂ} (ht : ‖t‖ < 3 / 5) :
    (∑' j : ℕ, d j * t ^ (2 * j + 2)) =
      (t ^ 2 / (1 - t ^ 2)) * ∑' k : ℕ, delta d k * (-(t ^ 2 / (1 - t ^ 2))) ^ k := by
  have hz : 2 * ‖t ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith only [ht, norm_nonneg t]
  refine Eq.trans ?_ (euler_series_sq hb hz)
  refine tsum_congr fun j => ?_
  rw [← pow_mul, Nat.mul_add, Nat.mul_one]

#print axioms delta_involutive
#print axioms euler_series_sq
#print axioms euler_series

end Secondgen.Admission.OddURH

end
