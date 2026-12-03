import PriorityBase.ReferenceBudget
import PriorityBase.TransverseContinuation
import PriorityBase.TransverseStability
import PriorityBase.CylinderTower
import PriorityBase.GalerkinDuhamel

/-! A finite-horizon stability radius around a lower-dimensional reference
in the full higher-dimensional datum space. -/
namespace PriorityBase.CylinderNeighborhood
open ModifiedNSE ModifiedNSE.Wiener ModifiedNSE.AllDimensions Measureman MeasureTheory Set
noncomputable section
variable {d k : ℕ}

private theorem freq_nonneg (q : Mode d) : 0 ≤ torusAngularFrequency q := by
  unfold torusAngularFrequency
  positivity

private theorem gradient_triangle (N : ℕ) (u v : Coeff d) :
    periodicDissipation N u ≤ periodicDissipation N v + periodicDissipation N (u-v) := by
  unfold periodicDissipation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (freq_nonneg q)
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using norm_add_le (v q i) (u q i-v q i)

private theorem grad_cont {u : ℝ → Coeff d} {H : ℝ}
    (hu : ∀ q i, ContinuousOn (fun s => u s q i) (Icc 0 H)) (N : ℕ) :
    ContinuousOn (fun s => periodicDissipation N (u s)) (Icc 0 H) :=
  continuousOn_finsetSum _ fun q _ => continuousOn_const.mul
    (continuousOn_finsetSum _ (fun i _ => (hu q i).norm))

/-- The extra integrated gradient caused by the perturbation is at most 2/C
whenever the explicit inverse-frequency smallness inequality holds. -/
theorem gradient_comparison {ν : ℝ} (hν : 0 < ν) {a b : Coeff d}
    (g : PeriodicGalerkinTower ν a) (f : PeriodicGalerkinTower ν b)
    (N : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (small : periodicInverseMass N (a-b) *
      Real.exp (∫ t in (0:ℝ)..H, (4*(C d)^2/ν) * (periodicMass N (f.coeff N t))^2) < ν/(2*C d)) :
    (∫ t in (0:ℝ)..H, periodicDissipation N (g.coeff N t)) ≤
      (∫ t in (0:ℝ)..H, periodicDissipation N (f.coeff N t)) + 2/C d := by
  let W := fun s => g.coeff N s - f.coeff N s
  have init : periodicInverseMass N (W 0) = periodicInverseMass N (a-b) := by
    apply Finset.sum_congr rfl
    intro q hq
    simp [W,mass,g.initial,f.initial,hq]
  have est := TransverseStability.paired_tower_stability hν g f N hH (by rwa [← init] at small)
    H ⟨hH,le_rfl⟩
  have pos := C_pos d
  have gx : 0 ≤ periodicInverseMass N (W H) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (inv_nonneg.mpr (freq_nonneg q)) (mass_nonneg _ _)
  have cut : (ν/4) * ∫ t in (0:ℝ)..H, periodicDissipation N (W t) ≤ ν/(2*C d) := by
    change periodicInverseMass N (W H) + _ ≤ periodicInverseMass N (W 0) * _ at est
    rw [init] at est
    linarith [est.trans small.le]
  have gain : (∫ t in (0:ℝ)..H, periodicDissipation N (W t)) ≤ 2/C d := by
    apply le_of_mul_le_mul_left (a := ν/4) _ (by positivity)
    exact cut.trans_eq (by field_simp; norm_num)
  have gc := fun q i => (GalerkinDuhamel.coeff_continuousOn g N q i).mono (show Icc (0:ℝ) H ⊆ Ici 0 from Icc_subset_Ici_self)
  have fc := fun q i => (GalerkinDuhamel.coeff_continuousOn f N q i).mono (show Icc (0:ℝ) H ⊆ Ici 0 from Icc_subset_Ici_self)
  have gi := (grad_cont gc N).intervalIntegrable_of_Icc (μ := volume) hH
  have fi := (grad_cont fc N).intervalIntegrable_of_Icc (μ := volume) hH
  have wi := (grad_cont (u := W) (fun q i => (gc q i).sub (fc q i)) N).intervalIntegrable_of_Icc (μ := volume) hH
  have h := intervalIntegral.integral_mono_on hH gi (fi.add wi)
    (fun s _ => gradient_triangle N (g.coeff N s) (f.coeff N s))
  rw [intervalIntegral.integral_add fi wi] at h
  linarith

def extendCoeff {k : ℕ} : (r : ℕ) → Coeff k → Coeff (k+r)
  | 0, v => v
  | r+1, v => CylinderTower.liftCoeff (extendCoeff r v)

def extendTower {k : ℕ} {ν : ℝ} {a : Coeff k} (g : PeriodicGalerkinTower ν a) :
    (r : ℕ) → PeriodicGalerkinTower ν (extendCoeff r a)
  | 0 => g
  | r+1 => CylinderTower.liftTower (extendTower g r)

@[simp] theorem mass_extend {ν : ℝ} {a : Coeff k} (f : PeriodicGalerkinTower ν a)
    (r N : ℕ) (t : ℝ) :
    periodicMass N ((extendTower f r).coeff N t) = periodicMass N (f.coeff N t) := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [extendTower] using ih

@[simp] theorem dissipation_extend {ν : ℝ} {a : Coeff k} (f : PeriodicGalerkinTower ν a)
    (r N : ℕ) (t : ℝ) :
    periodicDissipation N ((extendTower f r).coeff N t) = periodicDissipation N (f.coeff N t) := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [extendTower] using ih

/-- A common reference action bound allows a single data radius, for all
coupled target data and a fixed horizon. -/
theorem neighborhood_of_budget {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H)
    {b : Coeff k} (f : PeriodicGalerkinTower ν b) (r : ℕ) (G J : ℝ)
    (budget : ∀ n : ℕ, ∃ N ≥ n,
      (∫ t in (0:ℝ)..H, periodicDissipation N (f.coeff N t)) ≤ G ∧
      (∫ t in (0:ℝ)..H, (periodicMass N (f.coeff N t))^2) ≤ J) :
    let δ := (ν/(2*C (k+r))) / Real.exp ((4*(C (k+r))^2/ν)*J)
    0 < δ ∧ ∀ (a : PeriodicDatum (k+r)) (p : PeriodicInputs ν a),
      (∀ N, periodicInverseMass N (Physical.coeff a.val - extendCoeff r b) < δ) →
      ENNReal.ofReal H < p.lifetime := by
  intro δ
  have cp := C_pos (k+r)
  refine ⟨by dsimp [δ]; positivity, fun a p close => ?_⟩
  apply TransverseContinuation.before_of_cofinal_gradient p hν hH (G+2/C (k+r))
  intro n
  obtain ⟨N,hn,grad,action⟩ := budget n
  refine ⟨N,hn,?_⟩
  have small := (lt_div_iff₀ (Real.exp_pos _)).mp (close N)
  have nonneg : 0 ≤ periodicInverseMass N (Physical.coeff a.val - extendCoeff r b) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (inv_nonneg.mpr (freq_nonneg q)) (mass_nonneg _ _)
  have comp := gradient_comparison hν p.tower (extendTower f r) N hH.le (by
    simp only [mass_extend, intervalIntegral.integral_const_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left action (by positivity))) nonneg) small)
  simp only [dissipation_extend] at comp
  linarith

/-- Each regular lower-dimensional datum admits a positive full-dimensional
inverse-frequency radius on each fixed horizon, in every higher dimension.
The reference trajectory alone determines the radius. -/
theorem neighborhood_of_regular (hk : 1 ≤ k) {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H)
    {b : PeriodicDatum k} (f : PeriodicInputs ν b) (hb : Periodic.Regular ν b.val) (r : ℕ) :
    ∃ δ > 0, ∀ (a : PeriodicDatum (k+r)) (p : PeriodicInputs ν a),
      (∀ N, periodicInverseMass N (Physical.coeff a.val - extendCoeff r (Physical.coeff b.val)) < δ) →
      ENNReal.ofReal H < p.lifetime := by
  obtain ⟨K,bound⟩ := ReferenceBudget.budgets_of_regular hk hν f hb hH.le
  exact ⟨_, neighborhood_of_budget hν hH f.tower r K K (fun n => ⟨n,le_rfl,bound n⟩)⟩

end
end PriorityBase.CylinderNeighborhood
