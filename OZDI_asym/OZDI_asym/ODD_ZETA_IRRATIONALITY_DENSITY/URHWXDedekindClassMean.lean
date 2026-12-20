import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassFits
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Algebra.BigOperators.Field

/-!
# WX-02. The ordinary coefficient mean and the right limit at one

Each ideal class supplies the same main term. Group the ordinary
coefficients first by ideal norm and then by class. Abel summation
gives the identical main term for the right-hand pole test.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter NumberField NumberField.InfinitePlace NumberField.Units
open scoped Real Topology Classical

variable {K : Type} [Field K] [NumberField K] {a b : ℕ → ℂ}

def countIn (C : ClassGroup (𝓞 K)) (N : ℕ) : ℕ :=
  ((small K N).filter fun I => ClassGroup.mk0 I = C).card

def classDensity (K : Type) [Field K] [NumberField K] : ℝ :=
  (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
    (torsionOrder K * Real.sqrt |discr K|)

theorem countIn_eq (C : ClassGroup (𝓞 K)) (N : ℕ) :
    countIn C N = Nat.card {I : IntegralIdeal K //
      (idealNorm I : ℝ) ≤ (N : ℝ) ∧ ClassGroup.mk0 I = C} := by
  unfold countIn
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivProp ?_)
  funext I
  exact propext (by simp only [Finset.mem_filter, mem_small, Nat.cast_le])

theorem countIn_tendsto (C : ClassGroup (𝓞 K)) :
    Tendsto (fun N : ℕ => (countIn C N : ℂ) / (N : ℂ)) atTop (𝓝 (classDensity K : ℂ)) := by
  have ht : Tendsto (fun N : ℕ => (countIn C N : ℝ) / (N : ℝ)) atTop (𝓝 (classDensity K)) := by
    simp_rw [countIn_eq]
    exact (NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C).comp
      tendsto_natCast_atTop_atTop
  exact ht.ofReal.congr fun N => by simp

theorem sum_by_norm (χ : ClassCharacter K) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, coefficient χ n = ∑ I ∈ small K N, χ (ClassGroup.mk0 I) := by
  have hmap : ∀ I ∈ small K N, idealNorm I ∈ Finset.Icc 1 N :=
    fun I hI => Finset.mem_Icc.mpr ⟨idealNorm_pos I, mem_small.mp hI⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hf : (small K N).filter (fun I => idealNorm I = n) = fiber K n := by
    ext I
    rw [Finset.mem_filter, mem_small, mem_fiber]
    exact ⟨And.right, fun h => ⟨h.le.trans (Finset.mem_Icc.mp hn).2, h⟩⟩
  rw [hf, coefficient]

theorem sum_by_class (χ : ClassCharacter K) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, coefficient χ n = ∑ C, (countIn C N : ℂ) * χ C := by
  rw [sum_by_norm, ← Finset.sum_fiberwise (small K N) (fun I : IntegralIdeal K => ClassGroup.mk0 I)]
  refine Finset.sum_congr rfl fun C _ => ?_
  calc
    _ = ∑ I ∈ small K N with ClassGroup.mk0 I = C, χ C := by
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [(Finset.mem_filter.mp hI).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, countIn]

def mean (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℂ)

theorem Same.mean_eq (h : Same a b) (N : ℕ) : mean a N = mean b N := by
  unfold mean
  exact congrArg (fun z : ℂ => z / (N : ℂ))
    (Finset.sum_congr rfl fun n hn => h n (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1))

def mainTerm (χ : ClassCharacter K) : ℂ := (classDensity K : ℂ) * ∑ C, χ C

theorem mean_tendsto (χ : ClassCharacter K) :
    Tendsto (mean (coefficient χ)) atTop (𝓝 (mainTerm χ)) := by
  rw [mainTerm, Finset.mul_sum]
  refine (tendsto_finsetSum Finset.univ
    (fun C _ => (countIn_tendsto C).mul_const (χ C))).congr fun N => ?_
  simp only [mean, sum_by_class, Finset.sum_div, div_mul_eq_mul_div]

def scaled (V : ℂ → ℂ) (x : ℝ) : ℂ := ((x : ℂ) - 1) * V x

theorem scaled_tendsto (χ : ClassCharacter K) :
    Tendsto (scaled (series χ)) (𝓝[>] 1) (𝓝 (mainTerm χ)) := by
  have hs : ∀ x : ℝ, 1 < x → LSeriesSummable (coefficient χ) x :=
    fun x hx => (expansion χ (show 1 < (x : ℂ).re from hx)).LSeriesSummable
  have hl : Tendsto (scaled (LSeries (coefficient χ))) (𝓝[>] 1) (𝓝 (mainTerm χ)) := by
    change Tendsto (fun x : ℝ => ((x : ℂ) - 1) * LSeries (coefficient χ) x) _ _
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div
        (f := coefficient χ) (mean_tendsto χ) hs
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact congrArg (fun z : ℂ => ((x : ℂ) - 1) * z)
    (expansion χ (show 1 < (x : ℂ).re from hx)).LSeries_eq

theorem mainTerm_one (K : Type) [Field K] [NumberField K] :
    mainTerm (1 : ClassCharacter K) = (dedekindZeta_residue K : ℂ) := by
  have hl : Tendsto (scaled (dedekindZeta K)) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    change Tendsto (fun x : ℝ => ((x : ℂ) - 1) * dedekindZeta K x) _ _
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  refine tendsto_nhds_unique (scaled_tendsto (1 : ClassCharacter K)) (hl.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact congrArg (fun z : ℂ => ((x : ℂ) - 1) * z)
    (series_one K (show 1 < (x : ℂ).re from hx)).symm

theorem mainTerm_zero {χ : ClassCharacter K} (hχ : χ ≠ 1) : mainTerm χ = 0 := by
  rw [mainTerm, character_sum hχ, mul_zero]

theorem mainTerm_ne_zero_iff (χ : ClassCharacter K) : mainTerm χ ≠ 0 ↔ χ = 1 := by
  constructor
  · intro h
    by_contra hn
    exact h (mainTerm_zero hn)
  · rintro rfl
    rw [mainTerm_one]
    exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)

theorem Row.scaled_eq {H : TheEndOfRH.StripLFamily} (r : Row H)
    {χ : ClassCharacter K} (hc : Same r.coeff (coefficient χ)) {x : ℝ} (hx : 1 < x) :
    scaled r.standard x = scaled (series χ) x := by
  have hs : 1 < (x : ℂ).re := hx
  exact congrArg (fun z : ℂ => ((x : ℂ) - 1) * z)
    ((r.expansion _ hs).LSeries_eq.symm.trans (hc.expansion hs).LSeries_eq)

theorem Row.scaled_tendsto {H : TheEndOfRH.StripLFamily} (r : Row H)
    {χ : ClassCharacter K} (hc : Same r.coeff (coefficient χ)) :
    Tendsto (scaled r.standard) (𝓝[>] 1) (𝓝 (mainTerm χ)) := by
  refine (ClassTest.scaled_tendsto χ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (r.scaled_eq hc hx).symm

#print axioms countIn_tendsto
#print axioms sum_by_class
#print axioms mean_tendsto
#print axioms scaled_tendsto
#print axioms mainTerm_one
#print axioms mainTerm_ne_zero_iff
#print axioms Row.scaled_tendsto

end Secondgen.Admission.OddURH.WX02.ClassTest

end
