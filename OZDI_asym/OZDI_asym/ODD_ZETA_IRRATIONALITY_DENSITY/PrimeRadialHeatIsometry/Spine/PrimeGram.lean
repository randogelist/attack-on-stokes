import Mathlib.Analysis.Complex.Basic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.PrimeHeat
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.ShellGram

/-!
# BX-03. The complex Gram identity

First pair two individual prime shells, then sum twice. The series is
unconditionally summable as a complex series, also off the diagonal.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open Secondgen.Admission.OddURH.RadialHeat MeasureTheory
open scoped ComplexConjugate

variable {d : ℕ}

private def GramSum (F : ℝ → ℂ) (G : ℕ → ℂ) : Prop :=
  IntegrableOn F (Set.Ioi 0) ∧ HasSum G (4 * ∫ t : ℝ in Set.Ioi 0, F t)

private theorem gramSum_add {ι : Type} [Fintype ι] (F : ι → ℝ → ℂ) (G : ι → ℕ → ℂ)
    (h : ∀ i, GramSum (F i) (G i)) :
    GramSum (fun t => ∑ i, F i t) (fun n => ∑ i, G i n) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (F i) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun i _ => (h i).1
  refine ⟨integrable_finsetSum Finset.univ hi, ?_⟩
  change HasSum (fun n => ∑ i, G i n) (4 * ∫ t : ℝ in Set.Ioi 0, ∑ i, F i t)
  rw [integral_finsetSum Finset.univ hi, Finset.mul_sum]
  exact hasSum_sum (f := G) (s := Finset.univ)
    (a := fun i => 4 * ∫ t : ℝ in Set.Ioi 0, F i t) fun i _ => (h i).2

private theorem nodes_pair (p r : Nat.Primes) (n : ℕ) :
    (node p : ℂ) ^ n * (node r : ℂ) ^ n / (denom n : ℂ) =
      (pairSeries (radius p / 2) (radius r / 2) n : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← mul_pow]
  unfold node denom pairSeries
  rw [neg_mul_neg]

private theorem gram_term (p r : Nat.Primes) (z v : ℂ) :
    GramSum (fun t => heatTerm p z t * conj (heatTerm r v t) / (t : ℂ))
      (fun n => momentTerm p z n * conj (momentTerm r v n) / (denom n : ℂ)) := by
  let f : ℝ → ℝ := fun t => kernel t (radius p) * kernel t (radius r) / t
  let b := (z * (amplitude p : ℂ)) * (conj v * (amplitude r : ℂ))
  let S := pairSeries (radius p / 2) (radius r / 2)
  let a := Real.exp (-(radius p / 2)) * Real.exp (-(radius r / 2))
  have hp := radius_nonneg p
  have hr := radius_nonneg r
  have hs : Summable S :=
    pairSeries_summable (div_nonneg hp (by norm_num)) (div_nonneg hr (by norm_num))
  have he : (fun t : ℝ => heatTerm p z t * conj (heatTerm r v t) / (t : ℂ)) =
      fun t => b * (f t : ℂ) := by
    funext t
    simp only [heatTerm, b, f, map_mul, Complex.conj_ofReal, Complex.ofReal_div,
      Complex.ofReal_mul]
    ring
  have hscalar : 4 * ((∫ t : ℝ in Set.Ioi 0, f t) : ℂ) =
      (a : ℂ) * ((∑' n, S n : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    have h := congrArg Complex.ofReal (shell_gram hp hr).2
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, a, f, S] using h
  obtain ⟨hi, hv⟩ := lift_integral (shell_gram hp hr).1 b
  rw [he]
  refine ⟨hi, ?_⟩
  change HasSum _ (4 * ∫ t : ℝ in Set.Ioi 0, b * (f t : ℂ))
  have hv' : (∫ t : ℝ in Set.Ioi 0, b * (f t : ℂ)) =
      b * ((∫ t : ℝ in Set.Ioi 0, f t) : ℂ) := hv
  rw [hv', mul_left_comm (4 : ℂ) b, hscalar]
  have hc : HasSum (fun n => (S n : ℂ)) ((∑' n, S n : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr hs.hasSum
  refine ((hc.mul_left (a : ℂ)).mul_left b).congr_fun fun n => ?_
  dsimp only [momentTerm, b, a, S]
  rw [← nodes_pair]
  simp only [map_mul, map_pow, Complex.conj_ofReal, ← amplitude_decay,
    Complex.ofReal_mul]
  ring

/-- The order on the two arguments is linear, then conjugate-linear. -/
theorem prime_gram_hasSum (p : Fin d → Nat.Primes) (c h : Fin d → ℂ) :
    IntegrableOn (fun t => primeHeat p c t * conj (primeHeat p h t) / (t : ℂ))
        (Set.Ioi 0) ∧
    HasSum (fun n => primeMoment p c n * conj (primeMoment p h n) / (denom n : ℂ))
      (4 * ∫ t : ℝ in Set.Ioi 0, primeHeat p c t * conj (primeHeat p h t) / (t : ℂ)) := by
  let F : Fin d → Fin d → ℝ → ℂ := fun i j t =>
    heatTerm (p i) (c i) t * conj (heatTerm (p j) (h j) t) / (t : ℂ)
  let G : Fin d → Fin d → ℕ → ℂ := fun i j n =>
    momentTerm (p i) (c i) n * conj (momentTerm (p j) (h j) n) / (denom n : ℂ)
  have he (i : Fin d) : GramSum (fun t => ∑ j, F i j t) (fun n => ∑ j, G i j n) :=
    gramSum_add (F i) (G i) fun j => gram_term (p i) (p j) (c i) (h j)
  have hf : (fun t : ℝ => primeHeat p c t * conj (primeHeat p h t) / (t : ℂ)) =
      fun t => ∑ i, ∑ j, F i j t := by
    funext t
    unfold primeHeat
    rw [map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_div, F]
  have hg : (fun n => primeMoment p c n * conj (primeMoment p h n) / (denom n : ℂ)) =
      fun n => ∑ i, ∑ j, G i j n := by
    funext n
    rw [primeMoment_expand p c, primeMoment_expand p h, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_div, G]
  rw [hf, hg]
  exact gramSum_add (fun i t => ∑ j, F i j t) (fun i n => ∑ j, G i j n) he

/-- On the diagonal this gives the actual real energy with the same factor 4. -/
theorem heat_energy (p : Fin d → Nat.Primes) (c : Fin d → ℂ) :
    IntegrableOn (fun t => ‖primeHeat p c t‖ ^ 2 / t) (Set.Ioi 0) ∧
    HasSum (fun n => ‖primeMoment p c n‖ ^ 2 / denom n)
      (4 * ∫ t : ℝ in Set.Ioi 0, ‖primeHeat p c t‖ ^ 2 / t) := by
  obtain ⟨hi, hs⟩ := prime_gram_hasSum p c c
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div] at hi hs
  constructor
  · have hre := Integrable.re hi
    change Integrable (fun t => Complex.re ((‖primeHeat p c t‖ ^ 2 / t : ℝ) : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) at hre
    simpa only [IntegrableOn, Complex.ofReal_re] using hre
  · rw [integral_complex_ofReal] at hs
    apply Complex.hasSum_ofReal.mp
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact hs

end PrimeRadialHeatIsometry

end
