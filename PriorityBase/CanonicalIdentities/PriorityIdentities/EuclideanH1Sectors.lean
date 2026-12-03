import PriorityIdentities.H1SectorPartition
import Spine.Bridges.EuclideanSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Real divergence-free H¹ fields on ℝᵈ, with the inhomogeneous norm defined by
the inverse Fourier transform of the order-one Bessel potential. -/
namespace PriorityIdentities.EuclideanH1Sectors

open AttackOnStokes.Bridges.EuclideanSobolev
open MeasureTheory Set FourierTransform
open scoped FourierTransform ComplexConjugate BigOperators Real

noncomputable section
variable {d : ℕ}

abbrev OrderOne (b : Field d) : Prop := ∀ j, MemLp (level 1 (b j)) 2 volume

private theorem coordinate_mem_of_orderOne {b : Field d} (h : OrderOne b) (j : Fin d) :
    MemLp (fun k : Space d => (k j : ℂ) * b j k) 2 volume := by
  apply (h j).norm.mono' ((Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).aestronglyMeasurable.mul (Lp.memLp (b j)).1)
  filter_upwards with k
  have hc : ‖k j‖ ^ 2 ≤ ‖k‖ ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le k j) _
  have hw : ‖k j‖ ^ 2 ≤ weight k := by
    unfold weight
    have hπ := AttackOnStokes.Bridges.FourierScale.one_le_four_pi_sq
    linarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg ‖k‖)]
  have he := level_norm 1 (b j) k
  simp only [Nat.cast_one, pow_one] at he
  change ‖(k j : ℂ) * b j k‖ ≤ ‖level 1 (b j) k‖
  rw [norm_mul, Complex.norm_real]
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, he]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

/-- Physical L² velocity with one Bessel derivative in L², real components,
and zero distributional divergence. -/
@[ext] structure PhysicalH1Sigma (d : ℕ) where
  velocity : Field d
  orderOne : OrderOne (fourierField velocity)
  realField : RealField velocity
  divergence_free : divergence velocity = 0

def potential (u : PhysicalH1Sigma d) (j : Fin d) : Scalar d :=
  𝓕⁻ ((u.orderOne j).toLp _)

def normSq (u : PhysicalH1Sigma d) : ℝ := ∑ j, ‖potential u j‖ ^ 2

instance : Norm (PhysicalH1Sigma d) :=
  ⟨fun u => ‖WithLp.toLp 2 (potential u)‖⟩

theorem norm_sq_eq (u : PhysicalH1Sigma d) : ‖u‖ ^ 2 = normSq u :=
  PiLp.norm_sq_eq_of_L2 _ _

private def cut (s : Set (Space d)) (hs : MeasurableSet s) (b : Scalar d) : Scalar d :=
  ((Lp.memLp b).indicator hs).toLp _

private theorem cut_ae {s : Set (Space d)} (hs : MeasurableSet s) (b : Scalar d) :
    (cut s hs b : Space d → ℂ) =ᵐ[volume] s.indicator b :=
  MemLp.coeFn_toLp _

private theorem level_cut_ae {s : Set (Space d)} (hs : MeasurableSet s) (b : Scalar d) :
    level 1 (cut s hs b) =ᵐ[volume] s.indicator (level 1 b) := by
  filter_upwards [cut_ae hs b] with k hk
  by_cases hk' : k ∈ s <;> simp [level, hk, hk']

private theorem cut_orderOne {s : Set (Space d)} (hs : MeasurableSet s)
    {b : Field d} (h : OrderOne b) : OrderOne (fun j => cut s hs (b j)) :=
  fun j => ((h j).indicator hs).ae_eq (level_cut_ae hs (b j)).symm

private theorem cut_hermitian {s : Set (Space d)} (hs : MeasurableSet s)
    (even : ∀ k, -k ∈ s ↔ k ∈ s) {b : Field d} (h : Hermitian b) :
    Hermitian (fun j => cut s hs (b j)) := by
  intro j
  have hneg := (Measure.measurePreserving_neg (volume : Measure (Space d))).quasiMeasurePreserving.ae
    (cut_ae hs (b j))
  filter_upwards [cut_ae hs (b j), hneg, h j] with k hk hnk hconj
  change cut s hs (b j) (-k) = s.indicator (b j) (-k) at hnk
  by_cases hm : k ∈ s <;> simp [hk, hnk, Set.indicator_apply, even, hm, hconj]

private theorem cut_transverse {s : Set (Space d)} (hs : MeasurableSet s)
    {b : Field d} (h : Transverse b) : Transverse (fun j => cut s hs (b j)) := by
  have hall := ae_all_iff.mpr (fun j => cut_ae hs (b j))
  filter_upwards [hall, h] with k hk hz
  by_cases hm : k ∈ s <;> simp [hk, hm, hz]

/-- Restrict the true L² Fourier transform to an even measurable set, then return
to physical space. Parity preserves reality and the scalar cut preserves divergence. -/
def project (u : PhysicalH1Sigma d) (s : Set (Space d)) (hs : MeasurableSet s)
    (even : ∀ k, -k ∈ s ↔ k ∈ s) : PhysicalH1Sigma d := by
  let b : Field d := fun j => cut s hs (fourierField u.velocity j)
  have he : fourierField (inverseField b) = b := by funext j; exact fourier_fourierInv_eq _
  have hm : OrderOne (fourierField (inverseField b)) := by
    rw [he]
    exact cut_orderOne hs u.orderOne
  refine ⟨inverseField b, hm, (real_fourier_iff _).mpr ?_,
    (divergence_fourier_iff_of_coordinate_mem _ (coordinate_mem_of_orderOne hm)).mpr ?_⟩
  · rw [he]
    exact cut_hermitian hs even ((real_fourier_iff _).mp u.realField)
  · rw [he]
    exact cut_transverse hs ((divergence_fourier_iff_of_coordinate_mem _
      (coordinate_mem_of_orderOne u.orderOne)).mp u.divergence_free)

private theorem fourier_project (u : PhysicalH1Sigma d) {s : Set (Space d)} (hs : MeasurableSet s)
    (even : ∀ k, -k ∈ s ↔ k ∈ s) (j : Fin d) :
    fourierField (project u s hs even).velocity j = cut s hs (fourierField u.velocity j) :=
  fourier_fourierInv_eq _

private theorem potential_normSq (u : PhysicalH1Sigma d) (j : Fin d) :
    ‖potential u j‖ ^ 2 = ∫ k, ‖level 1 (fourierField u.velocity j) k‖ ^ 2 := by
  let f : Scalar d := (u.orderOne j).toLp _
  change ‖𝓕⁻ f‖ ^ 2 = _
  rw [show ‖𝓕⁻ f‖ = ‖f‖ from (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.norm_map _]
  rw [← real_inner_self_eq_norm_sq (x := f), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(u.orderOne j).coeFn_toLp] with k hk
  change inner ℝ (f k) (f k) = _
  rw [real_inner_self_eq_norm_sq, show f k = level 1 (fourierField u.velocity j) k from hk]

theorem sum_normSq_project {ι : Type*} [Fintype ι] (u : PhysicalH1Sigma d)
    (index : Space d → ι) (hs : ∀ i, MeasurableSet {k | index k = i})
    (even : ∀ k, index (-k) = index k) :
    (∑ i, normSq (project u {k | index k = i} (hs i) (fun k => by simp [even]))) = normSq u := by
  classical
  unfold normSq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [potential_normSq, fourier_project]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    have all := ae_all_iff.mpr (fun i => level_cut_ae (hs i) (fourierField u.velocity j))
    filter_upwards [all] with k hk
    rw [Finset.sum_eq_single (index k)]
    · simp [hk]
    · intro i _ h
      simp [hk, Ne.symm h]
    · simp
  · intro i _
    have hm := cut_orderOne (hs i) u.orderOne j
    exact (memLp_two_iff_integrable_sq_norm hm.1).mp hm

/-- Include an existing all-order solenoidal field in the order-one space. -/
def ofPhysical {u : Physical d} (h : Solenoidal u) : PhysicalH1Sigma d :=
  ⟨u.val, fun j => by simpa only [Nat.cast_one] using u.orders 1 j, h.1, h.2⟩

theorem normSq_ofPhysical {u : Physical d} (h : Solenoidal u) :
    normSq (ofPhysical h) = physicalEnergy 1 u := by
  simp only [normSq, physicalEnergy, potential, potentials, weighted,
    transform, ofPhysical, Nat.cast_one]

private def axisOrder (k : Space d) : Equiv.Perm (Fin d) :=
  H1SectorPartition.sectorIndex k.ofLp

private theorem measurable_fiber (p : Equiv.Perm (Fin d)) :
    MeasurableSet {k : Space d | axisOrder k = p} :=
  H1SectorPartition.measurableSet_sector
    (coords := fun k : Space d => k.ofLp) (fun j => (EuclideanSpace.proj j).continuous.measurable) p

private theorem axisOrder_neg (k : Space d) : axisOrder (-k) = axisOrder k :=
  H1SectorPartition.sectorIndex_neg k.ofLp

/-- The order-p sector in physical space. Every tie belongs to one permutation. -/
def sector (p : Equiv.Perm (Fin d)) (u : PhysicalH1Sigma d) : PhysicalH1Sigma d :=
  project u {k | axisOrder k = p} (measurable_fiber p) (fun k => by simp [axisOrder_neg])

theorem fourier_sector_ae (p : Equiv.Perm (Fin d)) (u : PhysicalH1Sigma d) (j : Fin d) :
    (fourierField (sector p u).velocity j : Space d → ℂ) =ᵐ[volume]
      {k : Space d | H1SectorPartition.sectorIndex k.ofLp = p}.indicator
        (fourierField u.velocity j) := by
  unfold sector
  rw [fourier_project]
  exact cut_ae _ _

/-- The d! coordinate-order sectors exactly split the squared physical H¹ norm on ℝᵈ. -/
theorem sum_sector_normSq (u : PhysicalH1Sigma d) :
    (∑ p : Equiv.Perm (Fin d), normSq (sector p u)) = normSq u :=
  sum_normSq_project u axisOrder measurable_fiber axisOrder_neg

theorem sum_norm_sector_sq (u : PhysicalH1Sigma d) :
    (∑ p : Equiv.Perm (Fin d), ‖sector p u‖ ^ 2) = ‖u‖ ^ 2 := by
  simpa only [norm_sq_eq] using sum_sector_normSq u

#print axioms sum_norm_sector_sq

end
end PriorityIdentities.EuclideanH1Sectors
