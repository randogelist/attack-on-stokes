import Spine.PCDPhysical.ConditionalAdmission
import Mathlib.Topology.Order.MonotoneConvergence

/-! Actual analytic convergence to the independent physical critical cut.
The fixed j volume limit and then the level limit are separate. A selected
cofinal volume at each j gives one sequence of genuine finite polynomial roots,
without asserting the stronger prescribed diagonal n=j or an effective rate. -/
namespace IsingMatching.PC31Physical
open Set Filter Topology MeasureTheory

noncomputable def pc31VolumeLimit (j : ℕ) : ℝ :=
  ⨆ n : ℕ, pcdBoxRoot pcdBondBoxes n j

theorem PC31_BOX_W_ANTITONE (p : ℝ) (hp : p ∈ Icc 0 1) :
    Antitone (fun n : ℕ => pcdBondBoxes n p) := by
  let q : Icc (0 : ℝ) 1 := ⟨p,hp⟩
  have hm (n : ℕ) : (bondLaw q).real (oneArm (n+1)) = pcdBondBoxes n p :=
    PCD_BOUNDARY_CYLINDER_SUM (n+1) q
      (PCD_LOCAL_RESTRICTION_MEASURABLE (n+1))
      (PC31_LOCAL_RESTRICTION (n+1) q) (PC31_LOCAL_EVENT_TRANSPORT (n+1))
  intro a b hab
  change pcdBondBoxes b p ≤ pcdBondBoxes a p
  rw [← hm b, ← hm a]
  exact measureReal_mono (PCD_BOUNDARY_EVENTS_ANTITONE (Nat.succ_le_succ hab))

theorem PC31_ROOT_BDDABOVE (j : ℕ) :
    BddAbove (range (fun n => pcdBoxRoot pcdBondBoxes n j)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (PCD_BOND_ALL_LEVELS n j).1.2

theorem PC31_ROOT_MONOTONE_VOLUME (j : ℕ) :
    Monotone (fun n => pcdBoxRoot pcdBondBoxes n j) := by
  intro a b hab
  have hb := PCD_BOND_ALL_LEVELS b j
  apply ((PCD_BOND_ALL_LEVELS a j).2.2 _ hb.1).mpr
  rw [← hb.2.1]
  exact PC31_BOX_W_ANTITONE _ hb.1 hab

theorem PC31_ORDERED_LEVEL_ANTITONE : Antitone orderedLevel := by
  intro a b hab
  unfold orderedLevel
  apply one_div_le_one_div_of_le (by positivity)
  have he : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  linarith

theorem PC31_ROOT_ANTITONE_LEVEL (n : ℕ) :
    Antitone (fun j => pcdBoxRoot pcdBondBoxes n j) := by
  intro a b hab
  have ha := PCD_BOND_ALL_LEVELS n a
  apply ((PCD_BOND_ALL_LEVELS n b).2.2 _ ha.1).mpr
  rw [ha.2.1]
  exact PC31_ORDERED_LEVEL_ANTITONE hab

theorem PC31_VOLUME_LIMIT_MEM (j : ℕ) : pc31VolumeLimit j ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact (PCD_BOND_ALL_LEVELS 0 j).1.1.trans (le_ciSup (PC31_ROOT_BDDABOVE j) 0)
  · exact ciSup_le (fun n => (PCD_BOND_ALL_LEVELS n j).1.2)

theorem PC31_VOLUME_LIMIT_ANTITONE : Antitone pc31VolumeLimit := by
  intro a b hab
  unfold pc31VolumeLimit
  apply ciSup_le
  intro n
  exact (PC31_ROOT_ANTITONE_LEVEL n hab).trans (le_ciSup (PC31_ROOT_BDDABOVE a) n)

/-- First actual filter convergence: volume increases at fixed crossing level. -/
theorem PC31_VOLUME_TENDSTO (j : ℕ) :
    Tendsto (fun n => pcdBoxRoot pcdBondBoxes n j) atTop (𝓝 (pc31VolumeLimit j)) :=
  tendsto_atTop_ciSup (PC31_ROOT_MONOTONE_VOLUME j) (PC31_ROOT_BDDABOVE j)

/-- Second actual filter convergence: decrease the reciprocal crossing level. -/
theorem PC31_ORDERED_TENDSTO_PHYSICAL :
    Tendsto pc31VolumeLimit atTop (𝓝 physicalPC31) := by
  have hb : BddBelow (range pc31VolumeLimit) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact (PC31_VOLUME_LIMIT_MEM j).1
  have h := tendsto_atTop_ciInf PC31_VOLUME_LIMIT_ANTITONE hb
  have he : (⨅ j, pc31VolumeLimit j) = pcdOrderedValue pcdBondBoxes := rfl
  rw [he, PC31_ORDERED_PHYSICAL] at h
  exact h

theorem PC31_LEVEL_TENDSTO_ZERO : Tendsto orderedLevel atTop (𝓝 (0 : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans (by unfold orderedLevel; positivity))
  · intro b hb
    obtain ⟨j,hj⟩ := orderedLevel_below_positive (b/2) (by linarith)
    filter_upwards [eventually_ge_atTop j] with n hn
    have hh := PC31_ORDERED_LEVEL_ANTITONE hn
    linarith

/-- Some cofinal volume approximates each fixed-level limit within its
own decreasing reciprocal tolerance, by the already proved volume limit. -/
theorem PC31_NEAR_VOLUME_EXISTS (j : ℕ) :
    ∃ n : ℕ, j ≤ n ∧ pc31VolumeLimit j - orderedLevel j <
      pcdBoxRoot pcdBondBoxes n j := by
  have hl : 0 < orderedLevel j := by unfold orderedLevel; positivity
  have hlt : pc31VolumeLimit j - orderedLevel j < pc31VolumeLimit j := by linarith
  have hev := (tendsto_order.mp (PC31_VOLUME_TENDSTO j)).1 _ hlt
  exact ((eventually_ge_atTop j).and hev).exists

noncomputable def pc31AdaptiveVolume (j : ℕ) : ℕ := by
  classical
  exact Nat.find (PC31_NEAR_VOLUME_EXISTS j)

theorem PC31_ADAPTIVE_VOLUME_SPEC (j : ℕ) :
    j ≤ pc31AdaptiveVolume j ∧ pc31VolumeLimit j - orderedLevel j <
      pcdBoxRoot pcdBondBoxes (pc31AdaptiveVolume j) j := by
  classical
  unfold pc31AdaptiveVolume
  exact Nat.find_spec (PC31_NEAR_VOLUME_EXISTS j)

noncomputable def pc31AnalyticRoot (j : ℕ) : ℝ :=
  pcdBoxRoot pcdBondBoxes (pc31AdaptiveVolume j) j

theorem PC31_ANALYTIC_ROOT_BRACKET (j : ℕ) :
    pc31VolumeLimit j - orderedLevel j < pc31AnalyticRoot j ∧
      pc31AnalyticRoot j ≤ pc31VolumeLimit j :=
  ⟨(PC31_ADAPTIVE_VOLUME_SPEC j).2,
    le_ciSup (PC31_ROOT_BDDABOVE j) (pc31AdaptiveVolume j)⟩

/-- A single actual sequence of algebraic crossing roots tends to the physical
PC31 endpoint. Volume selection is noncomputable, approaching the ordered
limit; it is not the fixed diagonal selectedBondRoot. -/
theorem PC31_ADAPTIVE_ANALYTIC_TENDSTO :
    Tendsto pc31AnalyticRoot atTop (𝓝 physicalPC31) := by
  have hlow : Tendsto (fun j => pc31VolumeLimit j - orderedLevel j)
      atTop (𝓝 physicalPC31) := by
    simpa only [sub_zero] using PC31_ORDERED_TENDSTO_PHYSICAL.sub PC31_LEVEL_TENDSTO_ZERO
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow PC31_ORDERED_TENDSTO_PHYSICAL
    (fun j => (PC31_ANALYTIC_ROOT_BRACKET j).1.le)
    (fun j => (PC31_ANALYTIC_ROOT_BRACKET j).2)

/-- The selected sequence really is the probability coordinate of the
already constructed finite positive rational-polynomial roots. -/
theorem PC31_ADAPTIVE_ANALYTIC_POLYNOMIAL_ROOT (j : ℕ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ)
      (pcdBondOrderedActivity (pc31AdaptiveVolume j) j)
      (pcdBondOrderedPolynomial (pc31AdaptiveVolume j) j) = 0 ∧
    IsingCriticality.probabilityOfActivity
      (pcdBondOrderedActivity (pc31AdaptiveVolume j) j) = pc31AnalyticRoot j :=
  ⟨PCD_BOND_ORDERED_RATIONAL_ROOT (pc31AdaptiveVolume j) j,
    PCD_BOND_ORDERED_ACTIVITY_INVERSE (pc31AdaptiveVolume j) j⟩

end IsingMatching.PC31Physical
