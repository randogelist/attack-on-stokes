import ModifiedNSE.ViscosityUnion
import ModifiedNSE.SingleWindow
import ModifiedNSE.CofinalAdmission

/-! The union over viscosity of the single-window Fourier classes, and its
physical counterpart when the maximal-front and comparison inputs are supplied
at the explicit viscosity of each smooth periodic datum. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open scoped ENNReal NNReal ContDiff

namespace Monster

variable {d : ℕ}

/-- A positive viscosity determined by the original initial field. -/
def viscosity (a : Physical.Field d) : ℝ := ViscosityUnion.viscosityThreshold a + 1

theorem viscosity_pos (a : Physical.Field d) : 0 < viscosity a := by
  have h : 0 ≤ ViscosityUnion.viscosityThreshold a :=
    mul_nonneg (Wiener.C_pos d).le (ViscosityUnion.initialMoment_nonneg a)
  exact lt_of_le_of_lt h (lt_add_of_pos_right _ zero_lt_one)

theorem threshold_le_viscosity (a : Physical.Field d) :
    ViscosityUnion.viscosityThreshold a ≤ viscosity a :=
  (lt_add_of_pos_right _ zero_lt_one).le

/-- The datum is smooth and its Galerkin evolution passes the specified window. -/
def fourierClass (Q : ℝ → Physical.Field d → ℝ≥0) (ν : ℝ) : Set (Physical.Field d) :=
  {a | Periodic.Admissible a ∧ ∃ g : PeriodicGalerkinTower ν (Physical.coeff a),
    WindowComparison.peakLimit (Periodic.cutoffCharge g) (Q ν a : ℝ) < ⊤}

/-- All three conditions hold for one datum at the same viscosity. The
observed tower belongs to the physical comparison for the displayed front. -/
def jointClass (Q : ℝ → Physical.Field d → ℝ≥0) (ν : ℝ) : Set (Physical.Field d) :=
  {a | ∃ (ha : Periodic.Admissible a) (p : AllDimensions.PeriodicInputs ν ⟨a, ha⟩),
    Periodic.Regular ν a ∧ ENNReal.ofReal (Q ν a : ℝ) < p.lifetime ∧
    WindowComparison.peakLimit (Periodic.cutoffCharge p.tower) (Q ν a : ℝ) < ⊤}

private theorem cofinal_of_large (a : AllDimensions.PeriodicDatum d)
    {ν : ℝ} (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a.val ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a.val)) (H : ℝ) :
    CofinalPeakBound (unitModes d) g.coeff H :=
  cofinalPeakBound_of_peakBound
    ⟨(2 * Real.pi) ^ (d - 1) * ViscosityUnion.initialMoment a.val ^ 2,
     fun N t ht _ => ViscosityUnion.all_cutoffs_bound a.val a.property ν hν hlarge g N t ht⟩

theorem peak_of_large (a : AllDimensions.PeriodicDatum d)
    {ν : ℝ} (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a.val ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a.val)) (H : ℝ) :
    WindowComparison.peakLimit (Periodic.cutoffCharge g) H < ⊤ :=
  (cofinalPeakBound_iff_liminf_lt_top (modes := unitModes d) (c := g.coeff) H).mp
    (cofinal_of_large a hν hlarge g H)

/-- At large viscosity the all-time bound on the tower in the supplied
comparison yields regularity, strict survival and finiteness on each window. -/
theorem regular_and_peak_of_large (a : AllDimensions.PeriodicDatum d)
    {ν : ℝ} (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a.val ≤ ν)
    (p : AllDimensions.PeriodicInputs ν a) (H : ℝ≥0) :
    Periodic.Regular ν a.val ∧ ENNReal.ofReal (H : ℝ) < p.lifetime ∧
    WindowComparison.peakLimit (Periodic.cutoffCharge p.tower) (H : ℝ) < ⊤ := by
  have hreg : Periodic.Regular ν a.val := by
    apply (CoefficientCriterion.regular_iff_bounded_coefficients p).mpr
    intro n
    exact (CoefficientCriterion.boundedOn_iff _ _ _).mpr
      (cofinal_of_large a hν hlarge p.tower ((n : ℝ) + 1))
  have htop := (Periodic.regular_iff_lifetime_top p.front).mp hreg
  refine ⟨hreg, ?_, peak_of_large a hν hlarge p.tower (H : ℝ)⟩
  rw [htop]
  exact ENNReal.ofReal_lt_top

/-- The regular velocity's time-zero slice is physically admissible. -/
theorem admissible_of_regular {a : Physical.Field d} {ν : ℝ}
    (h : Periodic.Regular ν a) : Periodic.Admissible a := by
  obtain ⟨u, p, hglobal⟩ := h
  have c := hglobal 1 zero_lt_one
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hs : ContDiff ℝ ∞ (fun x : Periodic.Space d => ((0 : ℝ), x)) :=
    contDiff_const.prodMk contDiff_id
  have hm : Set.MapsTo (fun x : Periodic.Space d => ((0 : ℝ), x)) Set.univ
      (Set.Ico (0 : ℝ) 1 ×ˢ (Set.univ : Set (Periodic.Space d))) :=
    fun x _ => ⟨h0, Set.mem_univ x⟩
  have hslice : ContDiffOn ℝ ∞ (fun x : Periodic.Space d => u 0 (Periodic.quotientPoint x))
      Set.univ := c.smooth_velocity.comp hs.contDiffOn hm
  rw [← c.initial]
  exact ⟨contDiffOn_univ.mp hslice, c.solenoidal 0 h0, c.mean_zero 0 h0⟩

end Monster

/-- At any fixed viscosity, a restart budget on this same front identifies
regularity, strict survival beyond B/r, and the peak of the matched tower. -/
theorem monster_theorem_iff {d : ℕ} {ν : ℝ} {a : AllDimensions.PeriodicDatum d}
    (p : AllDimensions.PeriodicInputs ν a) {cost : ℝ → ℝ} {eligible : ℝ → Prop} {B r : ℝ}
    (b : SingleWindow.RestartBudget p.lifetime cost eligible B r) :
    (Periodic.Regular ν a.val ↔ ENNReal.ofReal (B / r) < p.lifetime) ∧
    (ENNReal.ofReal (B / r) < p.lifetime ↔
      WindowComparison.peakLimit (Periodic.cutoffCharge p.tower) (B / r) < ⊤) := by
  have h := (Periodic.regular_iff_lifetime_top p.front).trans
    (SingleWindow.lifetime_top_iff_budget_cutoff b)
  exact ⟨h, h.symm.trans (SingleWindow.periodic_regular_iff_peak p b le_rfl)⟩

/-- The viscosity union of the single-window Fourier test equals all smooth,
solenoidal, mean-zero periodic data in each finite dimension. The window
may be selected from the datum and the viscosity. -/
theorem monster_theorem_fourier (d : ℕ) (Q : ℝ → Physical.Field d → ℝ≥0) :
    (⋃ v : {ν : ℝ // 0 < ν}, Monster.fourierClass Q v.val) = ViscosityUnion.smoothData d := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v a ha
    exact ha.1
  · intro a ha
    let b : AllDimensions.PeriodicDatum d := ⟨a, ha⟩
    let ν := Monster.viscosity a
    have hν : 0 < ν := Monster.viscosity_pos a
    obtain ⟨g⟩ := periodicGalerkinTower_nonempty hν.le (Physical.coeff a)
      (ViscosityUnion.physical_reality a) (DimensionInitial.physical_coeff_solenoidal a ha)
    exact Set.mem_iUnion.mpr ⟨⟨ν, hν⟩, ha, g,
      Monster.peak_of_large b hν.le (Monster.threshold_le_viscosity a) g (Q ν a : ℝ)⟩

/-- Viscosity-union form of regularity, strict survival and the single-window
Fourier test. For each datum, the physical inputs are needed only at its
explicit witness viscosity. -/
theorem monster_theorem (d : ℕ) (Q : ℝ → Physical.Field d → ℝ≥0)
    (fronts : ∀ a : AllDimensions.PeriodicDatum d,
      Nonempty (AllDimensions.PeriodicInputs (Monster.viscosity a.val) a)) :
    (⋃ v : {ν : ℝ // 0 < ν}, Monster.jointClass Q v.val) = ViscosityUnion.smoothData d := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v a ha
    obtain ⟨hadm, _, _⟩ := ha
    exact hadm
  · intro a ha
    let b : AllDimensions.PeriodicDatum d := ⟨a, ha⟩
    obtain ⟨p⟩ := fronts b
    let ν := Monster.viscosity a
    have hν : 0 < ν := Monster.viscosity_pos a
    exact Set.mem_iUnion.mpr ⟨⟨ν, hν⟩, ha, p,
      Monster.regular_and_peak_of_large b hν.le (Monster.threshold_le_viscosity a) p (Q ν a)⟩

/-- The corresponding union of the physical regularity predicates on all
periodic fields; admissibility in the forward inclusion follows from the
time-zero trace of a global classical solution. -/
theorem monster_theorem_regular (d : ℕ)
    (fronts : ∀ a : AllDimensions.PeriodicDatum d,
      Nonempty (AllDimensions.PeriodicInputs (Monster.viscosity a.val) a)) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v a ha
    exact Monster.admissible_of_regular ha
  · intro a ha
    let b : AllDimensions.PeriodicDatum d := ⟨a, ha⟩
    obtain ⟨p⟩ := fronts b
    have hν := Monster.viscosity_pos a
    exact Set.mem_iUnion.mpr ⟨⟨Monster.viscosity a, hν⟩,
      (Monster.regular_and_peak_of_large b hν.le (Monster.threshold_le_viscosity a) p 0).1⟩

end
end ModifiedNSE

namespace ModifiedNSE

open SingularClosure MethbokeAddon.WeakFouriermanB
open scoped ENNReal ContDiff

/-- The native three-dimensional class uses the canonical coefficient bound
on the QFB window and an actual maximal classical solution surviving that cutoff. -/
noncomputable def nativeMonsterClass (ν : ℝ) (hν : 0 < ν) : Set SingularClosure.Field :=
  {a | a ∈ NativeCoverage.fourierClass ν hν ∧ Native.Regular3 ν a ∧
    ∃ (τ : ℝ≥0∞) (u : SingularClosure.Velocity) (p : SingularClosure.Pressure),
      MaximalClassicalFront ν a u p τ ∧
        ENNReal.ofReal (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) < τ}

/-- Every smooth periodic solenoidal mean-zero native datum admits a positive viscosity
for which the canonical QFB bound, global regularity, and strict survival hold together. -/
theorem monster_theorem_three :
    (⋃ v : {ν : ℝ // 0 < ν}, nativeMonsterClass v.val v.property) =
      NativeCoverage.smoothData := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v a ha
    exact NativeCoverage.fourierClass_subset_smoothData v.val v.property ha.1
  · intro a ha
    have hcovered : a ∈ ⋃ v : {ν : ℝ // 0 < ν},
        NativeCoverage.fourierClass v.val v.property := by
      rw [NativeCoverage.iUnion_fourierClass_eq_smoothData]
      exact ha
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hcovered
    have hreg := NativeCoverage.regular3_of_mem_fourierClass v.val v.property a hv
    obtain ⟨τ, u, p, hf⟩ := smooth_datum_maximal_classical_front_exists v.val v.property a ha
    have htop := (Native.regular3_iff_lifetime_top v.val v.property a u p τ hf).mp hreg
    refine Set.mem_iUnion.mpr ⟨v, hv, hreg, τ, u, p, hf, ?_⟩
    rw [htop]
    exact ENNReal.ofReal_lt_top

/-- On native three-dimensional fields the union of the physical regularity
sets itself is exactly the smooth solenoidal mean-zero class. -/
theorem monster_theorem_three_regular :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : SingularClosure.Field | Native.Regular3 v.val a}) =
      NativeCoverage.smoothData := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v a ha
    change Native.Regular3 v.val a at ha
    obtain ⟨u, p, sol⟩ := ha
    have hs : ContDiff ℝ ∞ (fun x : Vec => ((0 : ℝ), x)) :=
      contDiff_const.prodMk contDiff_id
    have hm : Set.MapsTo (fun x : Vec => ((0 : ℝ), x)) Set.univ forwardSpacetime := by
      intro x _
      unfold SingularClosure.forwardSpacetime
      change (0 : ℝ) ≤ 0
      exact le_rfl
    have hslice : ContDiffOn ℝ ∞ (u 0) Set.univ :=
      sol.velocity_smooth.comp hs.contDiffOn hm
    change SmoothSigmaZero a
    rw [← sol.initial]
    exact ⟨contDiffOn_univ.mp hslice, sol.velocity_periodic 0 le_rfl,
      sol.divergence_free 0 le_rfl, sol.velocity_mean_zero 0 le_rfl⟩
  · intro a ha
    have hm : a ∈ ⋃ v : {ν : ℝ // 0 < ν}, nativeMonsterClass v.val v.property := by
      rw [monster_theorem_three]
      exact ha
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨v, hv.2.1⟩

end ModifiedNSE
