import MasterPackage.HardyLittlewood.RoughFourth.Spine.Benchmark
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Cut
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Native

/-!
# Constructing the original AnalyticInputs from explicit estimates

The single model bound concerns U − V on one selection. Its scale is
independent of the gap. SieveRows keeps the unanchored and anchored
arithmetic estimates separate from the squarefree exceptional set.
-/
set_option autoImplicit false
noncomputable section
open Filter
namespace MasterPackage.HardyLittlewood.RoughFourth

open MasterPackage.ArithmeticSpecialisations MasterPackage.AffineSingularSeriesPositivityV33

theorem pairSeries_pos {h : ℕ} (hh : 0 < h) (he : 2 ∣ h) : 0 < pairSeries h :=
  ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE (pairPattern h).toAffineSystem
    (pair_admissible he) (pair_converges hh he)

def modelTotal (j X : ℕ) : ℝ :=
  Real.log (X:ℝ) * smallProduct j X * expect (modelPrimes j X)
    (fun s => U j X s - V X s)

theorem modelTotal_eq (j X : ℕ) : modelTotal j X = w j X + e j X := by
  unfold modelTotal w e expect
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

def ModelBound : Prop := ∃ D : ℝ, ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
  modelTotal j X ≤ D

structure SieveRows (h j X : ℕ) (S δ : ℝ) : Prop where
  uu : |corr h X (RU j X) (RU j X) - S * (w j X + 1)^2| ≤ δ
  pu : |corr h X primeInd (RU j X) - S * (w j X + 1)| ≤ δ
  up : |corr h X (RU j X) primeInd - S * (w j X + 1)| ≤ δ
  kk : |mean2 X (total h j X) - S * (modelTotal j X)^2| ≤ δ
  exc : exceptionalMass h j X ≤ δ

def SieveEstimates (h : ℕ) (S : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    SieveRows h j X S (C / (j:ℝ))

theorem SieveRows.toRows {h j X : ℕ} {S δ D : ℝ} (r : SieveRows h j X S δ)
    (hs : 0 < S) (hj : 6 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X)
    (P : PrimeWindows X) (hmodel : modelTotal j X ≤ D)
    (hsq : sqLoss h j X ≤ δ) : RowBounds h j X S (S * D^2) (2 * δ) := by
  have hx : 1 < X := by omega
  obtain ⟨ha, hb⟩ := P.positive hj hx hs
  obtain ⟨hw, he⟩ := P.lower_bounds hj hx
  have hsum : benchA S j X + benchB S j X ≤ S * D^2 := by
    rw [bench_total, ← modelTotal_eq]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hm : 0 ≤ modelTotal j X := by
      rw [modelTotal_eq]
      linarith
    rw [pow_two, pow_two]
    exact mul_le_mul hmodel hmodel hm (hm.trans hmodel)
  have hd : δ ≤ 2 * δ := by linarith only [(abs_nonneg _).trans r.uu]
  refine ⟨ha, hb, by linarith only [hsum, hb], by linarith only [hsum, ha],
    r.uu.trans hd, r.pu.trans hd, r.up.trans hd, ?_, ?_⟩
  · rw [← modelTotal_eq]
    exact r.kk.trans hd
  · exact (lost_le_exceptional (by omega) hX hh).trans (by linarith only [hsq, r.exc])

theorem inputs_of_sieve {h : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (P : ∀ᶠ X : ℕ in atTop, PrimeWindows X) (B : ModelBound)
    (R : SieveEstimates h (pairSeries h)) : AnalyticInputs h (pairSeries h) := by
  have hs := pairSeries_pos hh he
  obtain ⟨D, hm⟩ := B
  obtain ⟨C, hc, hr⟩ := R
  refine ⟨pairSeries h * D^2, 2*C, by positivity, by positivity, ?_⟩
  filter_upwards [hm, hr, eventually_ge_atTop (6 : ℕ)] with j hmj hrj hj
  have hj₁ : 1 ≤ j := by omega
  have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  filter_upwards [hmj, hrj, P, eventually_ge_atTop (4 : ℕ), eventually_ge_atTop h,
    sqLoss_small h j hj₁ (div_pos hc hj₀)] with X hmX hrX hP hX hhX hsq
  rw [mul_div_assoc]
  exact hrX.toRows hs hj hX hhX hP hmX hsq

end MasterPackage.HardyLittlewood.RoughFourth
