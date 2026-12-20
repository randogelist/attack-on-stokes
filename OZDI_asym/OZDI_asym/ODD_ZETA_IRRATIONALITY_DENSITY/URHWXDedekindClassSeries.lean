import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindMinkowski
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindEuler
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# WX-02. Class series, ordinary coefficients and the complete value at two

All infinite series comparisons are made in the half-plane of absolute
convergence. The class gap holds for the full series as well as for the
finite Dirichlet polynomial. Neither test uses a tail approximation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter NumberField
open scoped nonZeroDivisors Topology Classical

variable {K : Type} [Field K] [NumberField K] {s : ℂ}

private theorem nonzero_sum (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    HasSum (fun I : IntegralIdeal K => idealTerm s (I : Ideal (𝓞 K))) (dedekindZeta K s) := by
  have h : Function.support (idealTerm (K := K) s) ⊆
      ((Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K))) := by
    intro I hI
    change idealTerm s I ≠ 0 at hI
    apply Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    intro he
    apply hI
    rw [idealTerm, he, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr
      (Complex.ne_zero_of_one_lt_re hs))]
  exact (hasSum_subtype_iff_of_support_subset h).mpr (ideal_sum K hs)

def term (χ : ClassCharacter K) (s : ℂ) (I : IntegralIdeal K) : ℂ :=
  χ (ClassGroup.mk0 I) * idealTerm s (I : Ideal (𝓞 K))

def series (χ : ClassCharacter K) (s : ℂ) : ℂ := ∑' I, term χ s I

theorem series_sum (χ : ClassCharacter K) (hs : 1 < s.re) :
    HasSum (term χ s) (series χ s) := by
  have h : Summable (fun I => ‖term χ s I‖) := by
    refine (nonzero_sum K hs).summable.norm.congr fun I => ?_
    rw [term, norm_mul, norm_character, one_mul]
  exact h.of_norm.hasSum

theorem series_one (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    series (1 : ClassCharacter K) s = dedekindZeta K s := by
  simpa only [series, term, MonoidHom.one_apply, one_mul] using (nonzero_sum K hs).tsum_eq

def fiber (K : Type) [Field K] [NumberField K] (n : ℕ) : Finset (IntegralIdeal K) :=
  (small K n).filter fun I => idealNorm I = n

@[simp] theorem mem_fiber {n : ℕ} {I : IntegralIdeal K} :
    I ∈ fiber K n ↔ idealNorm I = n := by
  rw [fiber, Finset.mem_filter, mem_small]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

def coefficient (χ : ClassCharacter K) (n : ℕ) : ℂ :=
  ∑ I ∈ fiber K n, χ (ClassGroup.mk0 I)

theorem expansion (χ : ClassCharacter K) (hs : 1 < s.re) :
    LSeriesHasSum (coefficient χ) s (series χ s) := by
  refine ((series_sum χ hs).tsum_fiberwise idealNorm).congr_fun fun n => ?_
  have hset : {I : IntegralIdeal K | idealNorm I = n} = (fiber K n : Set (IntegralIdeal K)) :=
    Set.ext fun _ => mem_fiber.symm
  change LSeries.term (coefficient χ) s n =
    ∑' I : {I : IntegralIdeal K | idealNorm I = n}, term χ s I.val
  rw [hset, Finset.tsum_subtype' (fiber K n) (term χ s),
    LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs), div_eq_mul_inv,
    coefficient, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hnorm : Ideal.absNorm (I : Ideal (𝓞 K)) = n := mem_fiber.mp hI
  rw [term, idealTerm, hnorm, Complex.cpow_neg]

/-- Supply ordinary Dirichlet coefficients in any presentation of this
series. Only the positive indices are determined. -/
theorem coefficient_unique (χ : ClassCharacter K) {a : ℕ → ℂ}
    (ha : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (series χ s))
    {n : ℕ} (hn : n ≠ 0) : a n = coefficient χ n := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have h := (ha 2 h2).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have h' := (expansion χ h2).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  refine LSeries.eq_of_LSeries_eventually_eq h h' ?_ hn
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hr : 1 < (x : ℂ).re := hx
  exact (ha _ hr).LSeries_eq.trans (expansion χ hr).LSeries_eq.symm

def sample (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ 2

theorem sample_eq (χ : ClassCharacter K) (N : ℕ) :
    sample (coefficient χ) N = partialValue (small K N) χ := by
  have hmap : ∀ I ∈ small K N, idealNorm I ∈ Finset.Icc 1 N :=
    fun I hI => Finset.mem_Icc.mpr ⟨idealNorm_pos I, mem_small.mp hI⟩
  unfold sample partialValue
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hf : (small K N).filter (fun I => idealNorm I = n) = fiber K n := by
    ext I
    rw [Finset.mem_filter, mem_small, mem_fiber]
    exact ⟨And.right, fun h => ⟨h.le.trans (Finset.mem_Icc.mp hn).2, h⟩⟩
  rw [hf, coefficient, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [weight, mem_fiber.mp hI, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_comm]

theorem sample_iff {N : ℕ} (hN : cutoff K ≤ N) (χ : ClassCharacter K) :
    ‖sample (coefficient (1 : ClassCharacter K)) N‖ <
      ‖sample (coefficient χ) N‖ + margin K ↔ χ = 1 := by
  rw [sample_eq, sample_eq, trivial_norm]
  exact finite_iff hN χ

theorem partial_tendsto (χ : ClassCharacter K) :
    Tendsto (fun F => partialValue F χ) atTop (𝓝 (series χ 2)) := by
  have h : HasSum (fun I : IntegralIdeal K => (weight I : ℂ) * χ (ClassGroup.mk0 I))
      (series χ 2) := by
    refine (series_sum χ (show 1 < (2 : ℂ).re by norm_num)).congr_fun fun I => ?_
    rw [term, idealTerm, Complex.cpow_neg, Complex.cpow_two, weight, idealNorm,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, mul_comm]
  exact h

theorem full_gap {χ : ClassCharacter K} (hχ : χ ≠ 1) :
    ‖series χ 2‖ + margin K ≤ ‖dedekindZeta K 2‖ := by
  rw [← series_one K (show 1 < (2 : ℂ).re by norm_num)]
  refine le_of_tendsto_of_tendsto ((partial_tendsto χ).norm.add_const (margin K))
    (partial_tendsto (1 : ClassCharacter K)).norm ?_
  filter_upwards [eventually_ge_atTop (small K (cutoff K))] with F hF
  rw [trivial_norm]
  exact partial_gap hF hχ

theorem full_iff (χ : ClassCharacter K) :
    ‖dedekindZeta K 2‖ < ‖series χ 2‖ + margin K ↔ χ = 1 := by
  constructor
  · intro h
    by_contra hn
    exact h.not_ge (full_gap hn)
  · rintro rfl
    rw [series_one K (show 1 < (2 : ℂ).re by norm_num)]
    exact lt_add_of_pos_right _ (margin_pos K)

#print axioms series_sum
#print axioms expansion
#print axioms coefficient_unique
#print axioms sample_iff
#print axioms full_gap
#print axioms full_iff

end Secondgen.Admission.OddURH.WX02.ClassTest

end
