import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaces
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEuler
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# WX-01. Constructing the logarithm from local factors

Sum over (place, positive exponent) absolutely before regrouping. Grouping
by the integer index produces the L-series. Grouping by place and applying
the exponential recovers the Euler product.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.PlaceLog

open NumberField WX02 Filter
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {a : Place K → ℂ} {s : ℂ}

private def atom (a : Place K → ℂ) (s : ℂ) (x : Place K × ℕ) : ℂ :=
  weight a x * (index x : ℂ) ^ (-s)

private theorem absolute (ha : ∀ v, ‖a v‖ ≤ 1) (hs : 1 < s.re) :
    Summable (fun x => ‖atom a s x‖) := by
  refine (summable_partition (s := fun n => {x : Place K × ℕ | index x = n})
    (fun x => norm_nonneg (atom a s x)) (by simp)).mpr ⟨?_, ?_⟩
  · intro n
    exact (finite_fiber K n).summable (fun x => ‖atom a s x‖)
  · have hr : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (hr.mul_left (Module.finrank ℚ K : ℝ))
    change (∑' x : {x : Place K × ℕ // index x = n}, ‖atom a s x.val‖) ≤
      (Module.finrank ℚ K : ℝ) * (n : ℝ) ^ (-s.re)
    rw [tsum_fiber n (fun x => ‖atom a s x‖)]
    calc
      _ ≤ ∑ _x ∈ powers K n, (n : ℝ) ^ (-s.re) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hpos := zero_lt_one.trans (index_primePower x).one_lt
        rw [atom, norm_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re,
          mem_powers.mp hx]
        exact mul_le_of_le_one_left (by positivity) (weight_le ha x)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_powers K n) (by positivity)

private theorem regroup (ha : ∀ v, ‖a v‖ ≤ 1) (hs : 1 < s.re) :
    LSeriesHasSum (coeff a) s (∑' x, atom a s x) := by
  refine ((absolute ha hs).of_norm.hasSum.tsum_fiberwise index).congr_fun fun n => ?_
  change LSeries.term (coeff a) s n = ∑' x : {x : Place K × ℕ // index x = n}, atom a s x.val
  rw [tsum_fiber n (atom a s), LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs),
    div_eq_mul_inv, ← Complex.cpow_neg, coeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [atom, mem_powers.mp hx]

theorem summable (ha : ∀ v, ‖a v‖ ≤ 1) (hs : 1 < s.re) :
    LSeriesSummable (coeff a) s :=
  (regroup ha hs).LSeriesSummable

private theorem local_sum (ha : ∀ v, ‖a v‖ ≤ 1) (hs : 1 < s.re) (v : Place K) :
    HasSum (fun j => atom a s (v, j)) (-Complex.log (1 - a v * idealTerm s v.asIdeal)) := by
  have hn : ‖a v * idealTerm s v.asIdeal‖ < 1 := by
    have hv := norm_gt_one v
    rw [norm_mul, idealTerm, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hv),
      Complex.neg_re]
    refine (mul_le_of_le_one_left (by positivity) (ha v)).trans_lt ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hv) (by linarith)
  refine (Complex.hasSum_taylorSeries_neg_log' hn).congr_fun fun j => ?_
  simp only [atom, weight, index, idealTerm, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul, mul_pow]
  ring

/-- No branch of the logarithm of the continued standard is needed. -/
theorem hasProd (ha : ∀ v, ‖a v‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (fun v => (1 - a v * idealTerm s v.asIdeal)⁻¹)
      (Complex.exp (LSeries (coeff a) s)) := by
  have h : HasSum (fun v => -Complex.log (1 - a v * idealTerm s v.asIdeal))
      (∑' x, atom a s x) :=
    (absolute ha hs).of_norm.hasSum.prod_fiberwise (local_sum ha hs)
  rw [(regroup ha hs).LSeries_eq]
  refine h.cexp.congr_fun fun v => ?_
  rw [Function.comp_apply, Complex.exp_neg, Complex.exp_log]
  exact local_ne_zero (norm_gt_one v) (ha v) (zero_lt_one.trans hs)

/-- Deleting a place is equivalent to giving its local parameter value zero.
This convention does not merge places that have the same norm. -/
def retain (Q : Finset (Place K)) (a : Place K → ℂ) (v : Place K) : ℂ :=
  if v ∈ Q then 0 else a v

variable {Q : Finset (Place K)}

theorem retain_le (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1) (v : Place K) : ‖retain Q a v‖ ≤ 1 := by
  by_cases hv : v ∈ Q
  · simp [retain, hv]
  · simpa only [retain, if_neg hv] using ha v hv

theorem hasProd_outside (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (twistedFactor Q a s) (Complex.exp (LSeries (coeff (retain Q a)) s)) := by
  refine (hasProd (retain_le ha) hs).congr_fun fun v => ?_
  by_cases hv : v ∈ Q <;> simp [twistedFactor, retain, hv]

theorem expansion {V : ℂ → ℂ} (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1)
    (hp : ∀ z : ℂ, 1 < z.re → HasProd (twistedFactor Q a z) (V z)) :
    WX03.EulerLog (coeff (retain Q a)) V :=
  ⟨coeff_vanish _ not_isPrimePow_one, fun z hz =>
    ⟨summable (retain_le ha) hz, (hp z hz).unique (hasProd_outside ha hz)⟩⟩

#print axioms summable
#print axioms hasProd
#print axioms hasProd_outside
#print axioms expansion

end Secondgen.Admission.OddURH.WX01.PlaceLog

end
