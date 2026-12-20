import AHVRPNTChecks.GPExceedance.Spine.Base

/-!
# Geometry on the line Re s = 2

Each right-half zero cuts out an open interval of heights. Its endpoints
and the ties between distinct zeros form a null set. All zero sets below
are sets of locations, so none of these statements assumes simplicity.
-/

set_option autoImplicit false
noncomputable section
open Complex Filter MeasureTheory

namespace AHVR.PrimeReconstruction.GPExceedance

private theorem zero_re_lt_one {z : ℂ} (hz : z ∈ riemannZetaZeros) : z.re < 1 :=
  lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h (mem_riemannZetaZeros.mp hz)

private theorem center_distance_sq (t : ℝ) (z : ℂ) :
    ‖center t - z‖ ^ 2 = (2 - z.re)^2 + (t - z.im)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [center, sq]

/-- Half-length of the height interval from a disk of radius 3/2. -/
def intervalRadius (z : ℂ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ)^2 - (2 - z.re)^2)

theorem shadow_as_intervals :
    shadow = ⋃ z ∈ rightZeros, Set.Ioo (z.im - intervalRadius z) (z.im + intervalRadius z) := by
  ext t
  have he (z : ℂ) : ‖center t - z‖ < 3/2 ↔
      t ∈ Set.Ioo (z.im - intervalRadius z) (z.im + intervalRadius z) := by
    have h : ‖center t - z‖ < 3/2 ↔ |t - z.im| < intervalRadius z := by
      rw [intervalRadius, Real.lt_sqrt (abs_nonneg _), sq_abs,
        ← sq_lt_sq₀ (norm_nonneg (center t - z)) (show (0 : ℝ) ≤ 3/2 by norm_num),
        center_distance_sq]
      constructor <;> intro hx <;> linarith
    rw [h, abs_lt, Set.mem_Ioo]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨z,hz,hd⟩
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, (he z).mp hd⟩⟩
  · intro ht
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hr,hd⟩ := Set.mem_iUnion.mp hz
    exact ⟨z,hr,(he z).mpr hd⟩

theorem shadow_open : IsOpen shadow := by
  rw [shadow_as_intervals]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo

/-- Reflection for mathlib's literal RH, including the trivial-zero exclusion. -/
private theorem right_zero_of_not_RH (hf : ¬ _root_.RiemannHypothesis) :
    rightZeros.Nonempty := by
  by_contra he
  have hp (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 :=
    fun hz => he ⟨s, hs, hs1, hz⟩
  apply hf
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => hp s hright hsOne hz
  · apply le_of_not_gt
    intro hleft
    exact hp (1 - s) (by rw [Complex.sub_re, Complex.one_re]; linarith)
      (by intro eq; apply hs0; exact sub_eq_self.mp eq) hreflect

theorem shadow_empty_iff : shadow = ∅ ↔ _root_.RiemannHypothesis := by
  constructor
  · intro he
    by_contra hf
    obtain ⟨z,hz⟩ := right_zero_of_not_RH hf
    have hr := zero_re_lt_one (mem_riemannZetaZeros.mpr hz.2.2)
    have hc : center z.im - z = ((2 - z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [center]
    have hm : z.im ∈ shadow := by
      refine ⟨z,hz,?_⟩
      rw [hc, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ 2 - z.re by linarith only [hr])]
      linarith only [hz.1]
    rw [he] at hm
    exact hm
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨z,hz,_⟩
    have hnt : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n,hn⟩
      have he : z.re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
      linarith only [he, hz.1, Nat.cast_nonneg (α := ℝ) n]
    exact (ne_of_gt hz.1) (h z hz.2.2 hnt hz.2.1)

private theorem zeros_countable : riemannZetaZeros.Countable := by
  have hc : (⋃ n : ℕ, Metric.closedBall (0 : ℂ) (n : ℝ) ∩ riemannZetaZeros).Countable :=
    Set.countable_iUnion fun n =>
      (isCompact_closedBall (0 : ℂ) (n : ℝ)).inter_riemannZetaZeros_finite.countable
  apply hc.mono
  intro z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  exact Set.mem_iUnion.mpr ⟨n, Metric.mem_closedBall.mpr (by simpa using hn.le), hz⟩

private theorem boundary_ne (z : ℂ) :
    ∀ᵐ t : ℝ ∂volume, ‖center t - z‖ ≠ 3/2 := by
  filter_upwards [Measure.ae_ne volume (z.im + intervalRadius z),
    Measure.ae_ne volume (z.im - intervalRadius z)] with t h₁ h₂
  intro he
  have hd : (3/2 : ℝ)^2 - (2 - z.re)^2 = (t - z.im)^2 := by
    have hs := center_distance_sq t z
    rw [he] at hs
    linarith only [hs]
  rw [intervalRadius, hd, Real.sqrt_sq_eq_abs] at h₁ h₂
  rcases le_total z.im t with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h₁
    exact h₁ (by ring)
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at h₂
    exact h₂ (by ring)

/-- Off the shadow, exclude boundary coincidences as well. -/
theorem regular_ae :
    ∀ᵐ t : ℝ ∂volume, t ∉ shadow → ∀ w ∈ riemannZetaZeros, 3/2 < ‖center t - w‖ := by
  have hall : ∀ᵐ t : ℝ ∂volume, ∀ w ∈ riemannZetaZeros, ‖center t - w‖ ≠ 3/2 :=
    (ae_ball_iff zeros_countable).mpr fun w _ => boundary_ne w
  filter_upwards [hall] with t ht
  intro h w hw
  refine lt_of_le_of_ne (le_of_not_gt ?_) (ht w hw).symm
  intro hd
  have hh := (Complex.re_le_norm (center t - w)).trans_lt hd
  have hr : 1/2 < w.re := by
    have hc : (center t - w).re = 2 - w.re := by simp [center]
    rw [hc] at hh
    linarith only [hh]
  have hw1 : w ≠ 1 := by
    intro he
    have hlt := zero_re_lt_one hw
    rw [he, Complex.one_re] at hlt
    exact lt_irrefl _ hlt
  exact h ⟨w,⟨hr,hw1,mem_riemannZetaZeros.mp hw⟩,hd⟩

private theorem tie_subsingleton {z w : ℂ}
    (hz : z ∈ riemannZetaZeros) (hw : w ∈ riemannZetaZeros) (hne : w ≠ z) :
    {t : ℝ | ‖center t - z‖ = ‖center t - w‖}.Subsingleton := by
  have eqn (t : ℝ) (h : ‖center t - z‖ = ‖center t - w‖) :
      (2 - z.re)^2 + (t - z.im)^2 = (2 - w.re)^2 + (t - w.im)^2 := by
    rw [← center_distance_sq, ← center_distance_sq, h]
  intro t ht u hu
  have h₁ := eqn t ht
  have h₂ := eqn u hu
  have hp : (t - u) * (z.im - w.im) = 0 := by
    linear_combination (h₂ - h₁) / 2
  rcases mul_eq_zero.mp hp with he | he
  · exact sub_eq_zero.mp he
  have hi := sub_eq_zero.mp he
  rw [hi] at h₁
  have hs : (2 - w.re)^2 = (2 - z.re)^2 := by linarith only [h₁]
  have hr := (sq_eq_sq₀ (show 0 ≤ 2 - w.re by linarith [zero_re_lt_one hw])
    (show 0 ≤ 2 - z.re by linarith [zero_re_lt_one hz])).mp hs
  exact (hne (Complex.ext (by linarith only [hr]) hi.symm)).elim

private theorem no_ties_ae :
    ∀ᵐ t : ℝ ∂volume, ∀ z ∈ riemannZetaZeros, ∀ w ∈ riemannZetaZeros, w ≠ z →
      ‖center t - z‖ ≠ ‖center t - w‖ := by
  apply (ae_ball_iff zeros_countable).mpr
  intro z hz
  apply (ae_ball_iff zeros_countable).mpr
  intro w hw
  by_cases he : w = z
  · exact Eventually.of_forall fun _ h => (h he).elim
  filter_upwards [(tie_subsingleton hz hw he).finite.countable.ae_notMem volume] with t ht
  exact fun _ => ht

/-- Inside the shadow the nearest distinct zero exists and is unique a.e. -/
theorem nearest_ae :
    ∀ᵐ t : ℝ ∂volume, t ∈ shadow → ∃ z ∈ riemannZetaZeros,
      ‖center t - z‖ < 3/2 ∧ ∀ w ∈ riemannZetaZeros, w ≠ z →
        ‖center t - z‖ < ‖center t - w‖ := by
  classical
  filter_upwards [no_ties_ae] with t ht
  rintro ⟨v,hv,hd⟩
  have hf : {z : ℂ | z ∈ riemannZetaZeros ∧ ‖center t - z‖ < 3/2}.Finite := by
    apply (isCompact_closedBall (center t) (3/2 : ℝ)).inter_riemannZetaZeros_finite.subset
    rintro z ⟨hz,hr⟩
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_comm, dist_eq_norm]; exact hr.le),hz⟩
  have hs (z : ℂ) : z ∈ hf.toFinset ↔ z ∈ riemannZetaZeros ∧ ‖center t - z‖ < 3/2 := by
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hne : hf.toFinset.Nonempty :=
    ⟨v,(hs v).mpr ⟨mem_riemannZetaZeros.mpr hv.2.2, hd⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image hf.toFinset (fun w => ‖center t - w‖) hne
  obtain ⟨hzZ,hzd⟩ := (hs z).mp hz
  refine ⟨z,hzZ,hzd,?_⟩
  intro w hw hne'
  rcases lt_or_ge ‖center t - w‖ (3/2) with h | h
  · exact lt_of_le_of_ne (hmin w ((hs w).mpr ⟨hw,h⟩)) (ht z hzZ w hw hne')
  · exact hzd.trans_le h

end AHVR.PrimeReconstruction.GPExceedance
