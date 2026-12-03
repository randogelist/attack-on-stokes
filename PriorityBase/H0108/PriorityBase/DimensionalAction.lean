import PriorityBase.LowModeAction
import ModifiedNSE.TwoDimensionalBudget

/-! The squared critical dissipation on the unit torus in dimension d uses
the multiplier |2πk|^d. The low band therefore costs at most K^(d−2) times
the ordinary kinetic dissipation, also in odd dimensions. -/

namespace PriorityBase.DimensionalAction
open ModifiedNSE MeasureTheory Set
open LowModeAction (eigenvalue)

noncomputable section

/-- Angular wavenumber on the unit torus. -/
def angularFrequency {d : ℕ} (k : Mode d) : ℝ := Real.sqrt (eigenvalue k)

private theorem angularFrequency_sq {d : ℕ} (k : Mode d) :
    angularFrequency k ^ 2 = eigenvalue k := by
  apply Real.sq_sqrt
  have h : 0 ≤ latticeSq k := Finset.sum_nonneg fun i _ => sq_nonneg (k i)
  exact mul_nonneg (sq_nonneg _) (by exact_mod_cast h)

/-- The finite Fourier sum with squared critical weight and band predicate p. -/
def criticalSq {d : ℕ} (p : Mode d → Prop) [DecidablePred p]
    (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, ∑ i : Fin d,
    (if p k then angularFrequency k ^ d else 0) * Complex.normSq (v k i)

private theorem continuousOn_criticalSq {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (p : Mode d → Prop) [DecidablePred p] (N : ℕ) :
    ContinuousOn (fun t => criticalSq p N (g.coeff N t)) (Ici 0) := by
  unfold criticalSq
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_finsetSum
  intro i hi
  have h : ContinuousOn (fun t => g.coeff N t k i) (Ici 0) :=
    fun t ht => (g.equation N t ht k hk i).continuousWithinAt
  exact continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn h)

/-- The dimension-four total coincides with the existing Laplacian action. -/
theorem criticalSq_four (N : ℕ) (v : Coeff 4) :
    criticalSq (fun _ => True) N v = LowModeAction.laplacianSq N v := by
  simp only [criticalSq, if_true, LowModeAction.laplacianSq,
    show (4 : ℕ) = 2 * 2 from rfl, pow_mul, angularFrequency_sq]

theorem low_criticalSq_le {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (v : Coeff d) :
    criticalSq (fun k => angularFrequency k ≤ K) N v ≤ K ^ (d - 2) * kineticDissipation N v := by
  unfold criticalSq kineticDissipation
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro i hi
  change _ ≤ K ^ (d - 2) * (eigenvalue k * Complex.normSq (v k i))
  rw [← mul_assoc, ← angularFrequency_sq]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  split_ifs with h
  · have eq : d - 2 + 2 = d := Nat.sub_add_cancel hd
    calc
      angularFrequency k ^ d = angularFrequency k ^ (d-2) * angularFrequency k ^ 2 := by
        rw [← pow_add, eq]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) h _) (sq_nonneg _)
  · exact mul_nonneg (pow_nonneg hK _) (sq_nonneg _)

/-- Low critical action paid for by the exact energy lost by the native orbit. -/
theorem low_action_le_energy_drop {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, criticalSq (fun k => angularFrequency k ≤ K) N (g.coeff N t)) / ν ≤
      K ^ (d-2) * (kineticEnergy N a - kineticEnergy N (g.coeff N T)) / (2 * ν ^ 2) := by
  let E := fun t => kineticEnergy N (g.coeff N t)
  let D := fun t => kineticDissipation N (g.coeff N t)
  have hc : ContinuousOn E (Icc 0 T) := fun t ht =>
    (g.kineticEnergy_hasDerivWithinAt N ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hD : IntervalIntegrable D volume 0 T :=
    ((g.kineticDissipation_continuousOn N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : HasDerivAt E ((-2 * ν) * D t) t :=
    (g.kineticEnergy_hasDerivWithinAt N ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have drop := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc deriv (hD.const_mul (-2 * ν))
  rw [intervalIntegral.integral_const_mul] at drop
  have hE : E 0 = kineticEnergy N a := g.kineticEnergy_initial_eq N
  rw [hE] at drop
  have low := intervalIntegral.integral_mono_on hT
    (((continuousOn_criticalSq g (fun k => angularFrequency k ≤ K) N).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
    (hD.const_mul (K ^ (d-2))) (fun t _ => low_criticalSq_le hd hK N (g.coeff N t))
  rw [intervalIntegral.integral_const_mul] at low
  change _ ≤ K ^ (d-2) * (kineticEnergy N a - E T) / (2 * ν ^ 2)
  have eq : kineticEnergy N a - E T = (2 * ν) * ∫ t in (0 : ℝ)..T, D t := by linarith
  rw [eq]
  calc
    _ ≤ (K ^ (d-2) * ∫ t in (0 : ℝ)..T, D t) / ν := div_le_div_of_nonneg_right low hν.le
    _ = _ := by field_simp

theorem low_action_le {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, criticalSq (fun k => angularFrequency k ≤ K) N (g.coeff N t)) / ν ≤
      K ^ (d-2) * (∫ x, ‖a x‖ ^ 2) / (2 * ν ^ 2) := by
  apply (low_action_le_energy_drop hd g hν hK N hT).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK _)
  exact (sub_le_self _ (kineticEnergy_nonneg N _)).trans (InitialEnergy.kineticEnergy_coeff_le ha N)

theorem low_add_high {d : ℕ} (K : ℝ) (N : ℕ) (v : Coeff d) :
    criticalSq (fun k => angularFrequency k ≤ K) N v +
      criticalSq (fun k => K < angularFrequency k) N v = criticalSq (fun _ => True) N v := by
  unfold criticalSq
  simp only [if_true, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : angularFrequency k ≤ K
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- At every cutoff, excess critical action lives strictly above the chosen angular band. -/
theorem total_action_sub_bound_le_high {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Physical.Field d}
    (ha : Periodic.Admissible a) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, criticalSq (fun _ => True) N (g.coeff N t)) / ν -
      K ^ (d-2) * (∫ x, ‖a x‖ ^ 2) / (2 * ν ^ 2) ≤
      (∫ t in (0 : ℝ)..T, criticalSq (fun k => K < angularFrequency k) N (g.coeff N t)) / ν := by
  have hi (p : Mode d → Prop) [DecidablePred p] :
      IntervalIntegrable (fun t => criticalSq p N (g.coeff N t)) volume 0 T :=
    ((continuousOn_criticalSq g p N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  simp_rw [← low_add_high K N]
  rw [intervalIntegral.integral_add (hi _) (hi _), add_div]
  linarith only [low_action_le hd ha g hν hK N hT]

private theorem frequencyWeight_eq {d : ℕ} (k : Mode d) :
    frequencyWeight k = angularFrequency k ^ (d - 1) := by
  unfold angularFrequency frequencyWeight eigenvalue
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi)]

/-- Native spectral charge restricted to low angular frequencies before squaring
for the (4,2d) Serrin action. -/
def lowCharge {d : ℕ} (K : ℝ) (N : ℕ) (v : Coeff d) : ℝ :=
  spectralSquare ((unitModes d N).filter (fun k => angularFrequency k ≤ K)) v

theorem lowCharge_sq_le {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (v : Coeff d) :
    lowCharge K N v ^ 2 ≤ (K ^ (d - 2)) ^ 2 * (kineticEnergy N v * kineticDissipation N v) := by
  let mass (k : Mode d) := ∑ i, Complex.normSq (v k i)
  have hm (k : Mode d) : 0 ≤ mass k := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  let M := unitModes d N
  let W := fun k : Mode d => angularFrequency k
  have hw (k : Mode d) : 0 ≤ W k := Real.sqrt_nonneg _
  have low : lowCharge K N v ≤ K ^ (d-2) * ∑ k ∈ M, W k * mass k := by
    change spectralSquare (M.filter _) v ≤ _
    unfold spectralSquare
    simp only [← Finset.mul_sum, frequencyWeight_eq, Finset.sum_filter]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    split_ifs with h
    · have heq : d - 2 + 1 = d - 1 := by omega
      change W k ^ (d - 1) * mass k ≤ K ^ (d - 2) * (W k * mass k)
      rw [← heq, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw k) h _) (hw k)) (hm k)
    · exact mul_nonneg (pow_nonneg hK _) (mul_nonneg (hw k) (hm k))
  have cs : (∑ k ∈ M, W k * mass k) ^ 2 ≤
      (∑ k ∈ M, mass k) * ∑ k ∈ M, W k ^ 2 * mass k :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul M (fun k _ => hm k)
      (fun k _ => mul_nonneg (sq_nonneg _) (hm k)) (fun k _ => le_of_eq (by ring))
  have diss : (∑ k ∈ M, W k ^ 2 * mass k) = kineticDissipation N v := by
    simp only [W, angularFrequency_sq, mass, Finset.mul_sum, eigenvalue, kineticDissipation, M]
  rw [diss] at cs
  have hpos : 0 ≤ lowCharge K N v := spectralSquare_nonneg _ _
  calc
    _ ≤ (K ^ (d-2) * ∑ k ∈ M, W k * mass k) ^ 2 := pow_le_pow_left₀ hpos low _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left cs (sq_nonneg _)

private theorem charge_continuousOn {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (p : Mode d → Prop) [DecidablePred p]
    (N : ℕ) {T : ℝ} (_hT : 0 ≤ T) :
    ContinuousOn (fun t => spectralSquare ((unitModes d N).filter p) (g.coeff N t)) (Icc 0 T) := by
  unfold spectralSquare
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_finsetSum
  intro i hi
  have hc : ContinuousOn (fun t => g.coeff N t k i) (Ici 0) :=
    fun t ht => (g.equation N t ht k (Finset.mem_filter.mp hk).1 i).continuousWithinAt
  exact continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn (hc.mono Icc_subset_Ici_self))

/-- The native low-band squared charge is paid for by a decrease in squared
kinetic energy. This is uniform in both cutoff and time horizon. -/
theorem lowCharge_action_le_energy_drop {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, lowCharge K N (g.coeff N t) ^ 2) ≤
      (K ^ (d-2)) ^ 2 * ((kineticEnergy N a ^ 2 - kineticEnergy N (g.coeff N T) ^ 2) / (4 * ν)) := by
  let E := fun t => kineticEnergy N (g.coeff N t)
  let D := fun t => kineticDissipation N (g.coeff N t)
  have he : ContinuousOn E (Icc 0 T) := fun t ht =>
    (g.kineticEnergy_hasDerivWithinAt N ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hD : ContinuousOn D (Icc 0 T) := (g.kineticDissipation_continuousOn N).mono Icc_subset_Ici_self
  have hq := charge_continuousOn g (fun k => angularFrequency k ≤ K) N hT
  have integral := intervalIntegral.integral_mono_on (μ := volume) hT ((hq.pow 2).intervalIntegrable_of_Icc hT)
    (((he.fun_mul hD).intervalIntegrable_of_Icc hT).const_mul ((K ^ (d-2)) ^ 2))
    (fun t _ => lowCharge_sq_le hd hK N (g.coeff N t))
  rw [intervalIntegral.integral_const_mul] at integral
  have paid := ModifiedNSE.TwoDimensional.energyDissipation_integral_eq hν hT
    (fun t ht => g.kineticEnergy_hasDerivWithinAt N ht) (g.kineticDissipation_continuousOn N)
  have eq : (∫ t in (0 : ℝ)..T, E t * D t) =
      (kineticEnergy N a ^ 2 - E T ^ 2) / (4 * ν) := by
    rw [← g.kineticEnergy_initial_eq N]
    exact paid
  change _ ≤ _ * (∫ t in (0 : ℝ)..T, E t * D t) at integral
  rwa [eq] at integral

theorem lowCharge_action_le {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, lowCharge K N (g.coeff N t) ^ 2) ≤
      (K ^ (d-2)) ^ 2 * ((∫ x, ‖a x‖ ^ 2) ^ 2 / (4 * ν)) := by
  apply (lowCharge_action_le_energy_drop hd g hν hK N hT).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (kineticEnergy_nonneg _ _) (InitialEnergy.kineticEnergy_coeff_le ha N) 2)

/-- The squared high-band charge accounts for at least half the total native
Serrin action minus the fixed low-band budget. -/
theorem half_charge_action_sub_bound_le_high {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Physical.Field d}
    (ha : Periodic.Admissible a) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, spectralSquare (unitModes d N) (g.coeff N t) ^ 2) / 2 -
      (K ^ (d-2)) ^ 2 * ((∫ x, ‖a x‖ ^ 2) ^ 2 / (4 * ν)) ≤
      ∫ t in (0 : ℝ)..T, spectralSquare ((unitModes d N).filter
        (fun k => K < angularFrequency k)) (g.coeff N t) ^ 2 := by
  let L := fun t => lowCharge K N (g.coeff N t)
  let H := fun t => spectralSquare ((unitModes d N).filter (fun k => K < angularFrequency k)) (g.coeff N t)
  let Q := fun t => spectralSquare (unitModes d N) (g.coeff N t)
  have split (t : ℝ) : L t + H t = Q t := by
    simpa only [L, H, Q, lowCharge, spectralSquare, not_le] using
      Finset.sum_filter_add_sum_filter_not (unitModes d N) (fun k => angularFrequency k ≤ K)
        (fun k => ∑ i, frequencyWeight k * Complex.normSq (g.coeff N t k i))
  have lc : ContinuousOn L (Icc 0 T) := charge_continuousOn g _ N hT
  have hc : ContinuousOn H (Icc 0 T) := charge_continuousOn g _ N hT
  have qc : ContinuousOn Q (Icc 0 T) := (g.spectralSquare_continuousOn N).mono Icc_subset_Ici_self
  have li : IntervalIntegrable (fun t => L t ^ 2) volume 0 T := (lc.pow 2).intervalIntegrable_of_Icc (μ := volume) hT
  have hi : IntervalIntegrable (fun t => H t ^ 2) volume 0 T := (hc.pow 2).intervalIntegrable_of_Icc (μ := volume) hT
  have bound : (∫ t in (0 : ℝ)..T, Q t ^ 2) ≤
      ∫ t in (0 : ℝ)..T, 2 * (L t ^ 2 + H t ^ 2) := by
    apply intervalIntegral.integral_mono_on hT ((qc.pow 2).intervalIntegrable_of_Icc hT)
      ((li.add hi).const_mul 2)
    intro t ht
    change Q t ^ 2 ≤ 2 * (L t ^ 2 + H t ^ 2)
    rw [← split]
    nlinarith only [sq_nonneg (L t - H t)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add li hi] at bound
  have low := lowCharge_action_le hd ha g hν hK N hT
  change (∫ t in (0 : ℝ)..T, L t ^ 2) ≤ _ at low
  change (∫ t in (0 : ℝ)..T, Q t ^ 2) / 2 - _ ≤ ∫ t in (0 : ℝ)..T, H t ^ 2
  linarith

open Filter
open scoped ENNReal

/-- Only the modes strictly above a fixed angular wavenumber enter this charge. -/
def highCharge {d : ℕ} (K : ℝ) (N : ℕ) (v : Coeff d) : ℝ :=
  spectralSquare ((unitModes d N).filter (fun k => K < angularFrequency k)) v

private theorem budgetLimit_lt_top_iff {q : ℕ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ N, ContinuousOn (q N) (Icc 0 T)) (hq : ∀ N t, 0 ≤ q N t) :
    Integrated.budgetLimit (fun N t => ENNReal.ofReal (q N t)) T < ⊤ ↔
      ∃ M : ℝ, ∃ᶠ N : ℕ in atTop, (∫ t in (0 : ℝ)..T, q N t ^ 2) ≤ M := by
  have eq (N : ℕ) : Integrated.budget (fun n t => ENNReal.ofReal (q n t)) T N =
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, q N t ^ 2) := by
    have hint : IntegrableOn (fun t => q N t ^ 2) (Icc 0 T) := ((hc N).pow 2).integrableOn_Icc
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun t => sq_nonneg (q N t)))]
    unfold Integrated.budget
    simp only [← ENNReal.ofReal_pow (hq _ _)]
  constructor
  · intro finite
    obtain ⟨B,hB,hfinite⟩ := exists_between finite
    have often : ∃ᶠ N : ℕ in atTop, Integrated.budget (fun n t => ENNReal.ofReal (q n t)) T N < B :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hB
    refine ⟨B.toReal, often.mono (fun N hN => ?_)⟩
    rw [eq] at hN
    exact (ENNReal.ofReal_le_iff_le_toReal hfinite.ne).mp hN.le
  · rintro ⟨M, often⟩
    apply lt_of_le_of_lt (b := ENNReal.ofReal M) _ ENNReal.ofReal_lt_top
    apply liminf_le_of_frequently_le'
    exact often.mono (fun N hN => (eq N).le.trans (ENNReal.ofReal_le_ofReal hN))

/-- The native full charge and the charge strictly above a single fixed
wavenumber give the same finite-liminf test on each horizon. -/
theorem finite_budget_iff_high {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Physical.Field d}
    (ha : Periodic.Admissible a) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) {T : ℝ} (hT : 0 ≤ T) :
    Integrated.budgetLimit (Periodic.cutoffCharge g) T < ⊤ ↔
      Integrated.budgetLimit (fun N t => ENNReal.ofReal (highCharge K N (g.coeff N t))) T < ⊤ := by
  let Q := fun N t => spectralSquare (unitModes d N) (g.coeff N t)
  let H := fun N t => highCharge K N (g.coeff N t)
  have hc (N : ℕ) : ContinuousOn (H N) (Icc 0 T) := charge_continuousOn g _ N hT
  have qc (N : ℕ) : ContinuousOn (Q N) (Icc 0 T) := (g.spectralSquare_continuousOn N).mono Icc_subset_Ici_self
  change Integrated.budgetLimit (fun N t => ENNReal.ofReal (Q N t)) T < ⊤ ↔
    Integrated.budgetLimit (fun N t => ENNReal.ofReal (H N t)) T < ⊤
  rw [budgetLimit_lt_top_iff hT qc (fun _ _ => spectralSquare_nonneg _ _),
    budgetLimit_lt_top_iff hT hc (fun _ _ => spectralSquare_nonneg _ _)]
  constructor
  · rintro ⟨M, often⟩
    refine ⟨M, often.mono (fun N hN => le_trans ?_ hN)⟩
    apply intervalIntegral.integral_mono_on hT ((hc N).pow 2 |>.intervalIntegrable_of_Icc hT)
      ((qc N).pow 2 |>.intervalIntegrable_of_Icc hT)
    intro t ht
    apply pow_le_pow_left₀ (spectralSquare_nonneg _ _)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro k hk hk'
    exact Finset.sum_nonneg fun i _ => mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg _)
  · rintro ⟨M, often⟩
    let cap := (K ^ (d-2)) ^ 2 * ((∫ x, ‖a x‖ ^ 2) ^ 2 / (4 * ν))
    refine ⟨2 * (M + cap), often.mono (fun N hN => ?_)⟩
    have h := half_charge_action_sub_bound_le_high hd ha g hν hK N hT
    change (∫ t in (0 : ℝ)..T, Q N t ^ 2) / 2 - cap ≤ (∫ t in (0 : ℝ)..T, H N t ^ 2) at h
    linarith

/-- Under the native maximal-front, preterminal estimates and approximation
contracts, regularity is equivalent to finite high-frequency action on every
positive integer horizon. The same chosen K works throughout. -/
theorem regular_iff_finite_high_action {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Periodic.Pressure d} {τ : ℝ≥0∞}
    (ha : Periodic.Admissible a) (f : Periodic.MaximalFront ν a u p τ)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (e : Periodic.Estimates u τ)
    (approx : Periodic.Approximation g u τ) (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) :
    Periodic.Regular ν a ↔ ∀ n : ℕ,
      Integrated.budgetLimit (fun N t => ENNReal.ofReal (highCharge K N (g.coeff N t))) ((n : ℝ)+1) < ⊤ := by
  rw [Periodic.regular_iff_finiteAction f g e approx]
  exact forall_congr' fun n => finite_budget_iff_high hd ha g hν hK (show 0 ≤ (n : ℝ)+1 by positivity)

end
end PriorityBase.DimensionalAction
