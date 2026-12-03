import PriorityIdentities.H1SectorPartition
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Fourier sectors of the solenoidal H¹ graph on the unit torus

Velocity and first derivatives are actual functions in Haar L² on the torus.
The graph is specified by the unit-period Fourier symbol of each distributional
derivative. Its norm counts every velocity and derivative component once.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PriorityIdentities.PeriodicH1Sectors

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Frequency (d : ℕ) := Fin d → ℤ
abbrev ScalarL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))
abbrev Coefficients (d : ℕ) := lp (fun _ : Frequency d => ℂ) 2
abbrev GraphComponents (d : ℕ) := PiLp 2 (fun _ : Fin (d + 1) × Fin d => ScalarL2 d)

variable {d : ℕ}

def coeff (f : ScalarL2 d) (k : Frequency d) : ℂ := UnitAddTorus.mFourierBasis.repr f k

theorem coeff_eq_fourierCoeff (f : ScalarL2 d) (k : Frequency d) :
    coeff f k = UnitAddTorus.mFourierCoeff f k := UnitAddTorus.mFourierBasis_repr f k

/-- Hermitian Fourier coefficients represent a real velocity. Rows indexed by
`j.succ` are its distributional derivatives, and the velocity is divergence-free. -/
structure IsH1Sigma (u : GraphComponents d) : Prop where
  reality : ∀ i k, coeff (u (0, i)) (-k) = star (coeff (u (0, i)) k)
  derivative : ∀ j i k, coeff (u (j.succ, i)) k =
    (2 * Real.pi * Complex.I * (k j : ℂ)) * coeff (u (0, i)) k
  divergence : ∀ k, ∑ i, (k i : ℂ) * coeff (u (0, i)) k = 0

abbrev H1Sigma (d : ℕ) := {u : GraphComponents d // IsH1Sigma u}

private theorem coeff_star (f : ScalarL2 d) (k : Frequency d) :
    coeff (star f) k = star (coeff f (-k)) := by
  rw [coeff_eq_fourierCoeff, coeff_eq_fourierCoeff]
  simp only [UnitAddTorus.mFourierCoeff, neg_neg, smul_eq_mul]
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f] with x hx
  simp [UnitAddTorus.mFourier_neg, hx]

/-- Every velocity component equals its complex conjugate in physical Haar L². -/
theorem velocity_real (u : H1Sigma d) (i : Fin d) : star (u.val (0, i)) = u.val (0, i) := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  apply lp.ext
  funext k
  change coeff (star (u.val (0, i))) k = coeff (u.val (0, i)) k
  rw [coeff_star, u.property.reality, star_star]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mask (label : Frequency d → ι) (s : ι) (a : Coefficients d) : Coefficients d :=
  ⟨fun k => if label k = s then a k else 0,
    (lp.memℓp a).mono' (by intro k; split <;> simp_all)⟩

/-- Project the actual torus function by masking its Fourier coefficients. -/
def projectL2 (label : Frequency d → ι) (s : ι) (f : ScalarL2 d) : ScalarL2 d :=
  UnitAddTorus.mFourierBasis.repr.symm (mask label s (UnitAddTorus.mFourierBasis.repr f))

omit [Fintype ι] in
@[simp] theorem coeff_project (label : Frequency d → ι) (s : ι) (f : ScalarL2 d) (k) :
    coeff (projectL2 label s f) k = if label k = s then coeff f k else 0 := by
  simp only [coeff, projectL2, LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem sequence_norm_sq (a : Coefficients d) : ‖a‖ ^ 2 = ∑' k, ‖a k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) a)

private theorem sum_projectL2_sq (label : Frequency d → ι) (f : ScalarL2 d) :
    ∑ s, ‖projectL2 label s f‖ ^ 2 = ‖f‖ ^ 2 := by
  let a := UnitAddTorus.mFourierBasis.repr f
  have hs (s : ι) : Summable (fun k => ‖mask label s a k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (mask label s a)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  calc
    _ = ∑ s, ∑' k, ‖mask label s a k‖ ^ 2 := by
      simp only [projectL2, LinearIsometryEquiv.norm_map, sequence_norm_sq, a]
    _ = ∑' k, ∑ s, ‖mask label s a k‖ ^ 2 := (Summable.tsum_finsetSum (fun s _ => hs s)).symm
    _ = ∑' k, ‖a k‖ ^ 2 := by
      apply tsum_congr
      intro k
      simp [mask, apply_ite, eq_comm]
    _ = ‖f‖ ^ 2 := by rw [← sequence_norm_sq, LinearIsometryEquiv.norm_map]

/-- Every even frequency partition preserves the real solenoidal H¹ graph. -/
def project (label : Frequency d → ι) (even : ∀ k, label (-k) = label k)
    (s : ι) (u : H1Sigma d) : H1Sigma d := by
  let v : GraphComponents d := WithLp.toLp 2 (fun p => projectL2 label s (u.val p))
  refine ⟨v, ?_⟩
  constructor
  · intro i k
    change coeff (projectL2 label s _) (-k) = star (coeff (projectL2 label s _) k)
    by_cases h : label k = s <;> simp [even, h, u.property.reality]
  · intro j i k
    change coeff (projectL2 label s _) k = _ * coeff (projectL2 label s _) k
    by_cases h : label k = s <;> simp [h, u.property.derivative]
  · intro k
    change ∑ i, (k i : ℂ) * coeff (projectL2 label s _) k = 0
    by_cases h : label k = s <;> simp [h, u.property.divergence]

theorem sum_norm_project_sq (label : Frequency d → ι) (even : ∀ k, label (-k) = label k)
    (u : H1Sigma d) : ∑ s, ‖(project label even s u).val‖ ^ 2 = ‖u.val‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => sum_projectL2_sq label (u.val p)

/-- The canonical label on the integer lattice uses the same coordinate
ordering and the same boundary convention as the Euclidean Fourier partition. -/
def latticeLabel (k : Frequency d) : Equiv.Perm (Fin d) :=
  H1SectorPartition.sectorIndex (fun j => (k j : ℝ))

theorem latticeLabel_even (k : Frequency d) : latticeLabel (-k) = latticeLabel k := by
  unfold latticeLabel
  have h : (fun j => ((-k) j : ℝ)) = -(fun j => (k j : ℝ)) := by
    funext j
    simp
  rw [h, H1SectorPartition.sectorIndex_neg]

/-- The permutation-indexed projection on a real solenoidal periodic H¹ field. -/
def sector (π : Equiv.Perm (Fin d)) (u : H1Sigma d) : H1Sigma d :=
  project latticeLabel latticeLabel_even π u

/-- Exact inhomogeneous H¹ energy splitting on the unit torus in every dimension. -/
theorem sum_norm_sector_sq (u : H1Sigma d) :
    (∑ π : Equiv.Perm (Fin d), ‖(sector π u).val‖ ^ 2) = ‖u.val‖ ^ 2 :=
  sum_norm_project_sq latticeLabel latticeLabel_even u

end PriorityIdentities.PeriodicH1Sectors

#print axioms PriorityIdentities.PeriodicH1Sectors.sum_norm_sector_sq
