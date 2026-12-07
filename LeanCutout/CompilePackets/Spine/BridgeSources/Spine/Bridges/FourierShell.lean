import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace AttackOnStokes.Bridges.FourierShell

open Set MeasureTheory Metric
open scoped ENNReal Classical
noncomputable section
variable {G : Type*} [NormedAddCommGroup G]
private theorem exists_shell (x : G) : ∃ j : ℕ, ‖x‖ ≤ (2 : ℝ)^j := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1:ℝ)<2)
  exact ⟨j,h.le⟩

def shell (x : G) := Nat.find (exists_shell x)
def radius (j : ℕ) := (2 : ℝ)^j
theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity
theorem radius_mono : Monotone radius := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
theorem shell_le_iff (x : G) (j : ℕ) : shell x ≤ j ↔ ‖x‖ ≤ radius j :=
  ⟨fun h => (Nat.find_spec (exists_shell x)).trans (radius_mono h),fun h => Nat.find_min' _ h⟩
theorem shell_neg (x : G) : shell (-x) = shell x := by
  apply le_antisymm <;> apply (shell_le_iff _ _).mpr
  · rw [norm_neg]; exact (shell_le_iff _ _).mp le_rfl
  · rw [← norm_neg x]; exact (shell_le_iff _ _).mp le_rfl
theorem shell_add_le (x y : G) : shell (x+y) ≤ max (shell x) (shell y)+1 := by
  apply (shell_le_iff _ _).mpr
  have hx := (shell_le_iff x _).mp (le_max_left (shell x) (shell y))
  have hy := (shell_le_iff y _).mp (le_max_right (shell x) (shell y))
  change ‖x+y‖ ≤ (2:ℝ)^(_+1)
  rw [pow_succ]
  dsimp [radius] at hx hy; linarith only [norm_add_le x y,hx,hy]
theorem radius_le (x : G) : radius (shell x) ≤ 2 * max 1 ‖x‖ := by
  generalize he : shell x = j
  cases j with
  | zero => change (2:ℝ)^0 ≤ _; rw [pow_zero]; linarith [le_max_left (1:ℝ) ‖x‖]
  | succ j =>
    have h : ¬shell x ≤ j := by omega
    rw [shell_le_iff] at h
    change (2:ℝ)^(j+1) ≤ _; rw [pow_succ]
    have := (lt_of_not_ge h).le.trans (le_max_right 1 ‖x‖)
    dsimp [radius] at this; linarith

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

theorem measurable_shell : Measurable (shell : G → ℕ) := by
  apply measurable_to_countable'
  intro j
  have ball (i : ℕ) : MeasurableSet {x : G | shell x ≤ i} := by
    simp only [shell_le_iff]
    exact measurableSet_le continuous_norm.measurable measurable_const
  cases j with
  | zero => change MeasurableSet {x : G | shell x = 0}; simpa only [Nat.le_zero] using ball 0
  | succ j =>
    have eq : shell ⁻¹' {j+1} = {x : G | shell x ≤ j+1} \ {x : G | shell x ≤ j} := by ext x; simp; omega
    rw [eq]; exact (ball _).diff (ball _)

def shellEnergy (d : ℕ) (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((radius j)^d)
omit [BorelSpace G] in
private theorem shell_mass {d : ℕ} (C : ℝ≥0∞) (growth : ∀ j, μ {x | shell x ≤ j} ≤ C * shellEnergy (d+2) j)
    (j : ℕ) : μ {x | shell x = j} ≤ C * shellEnergy (d+2) j :=
  (measure_mono (fun x (h : shell x = j) => h.le)).trans (growth j)

/-- In dimension d+2 the integral of the inverse weight of order d+1
over any physical frequency ball grows at most linearly in its radius. -/
theorem inverseWeightBall (d : ℕ) (C : ℝ≥0∞)
    (growth : ∀ j, μ {x | shell x ≤ j} ≤ C * shellEnergy (d+2) j) (j : ℕ) :
    (∫⁻ x in {x | shell x ≤ j}, (shellEnergy (d+1) (shell x))⁻¹ ∂μ) ≤
      C * ENNReal.ofReal (2*radius j) := by
  have factor (i : ℕ) : (shellEnergy (d+1) i)⁻¹ * (C * shellEnergy (d+2) i) = C * ENNReal.ofReal (radius i) := by
    rw [mul_left_comm]
    congr 1
    unfold shellEnergy
    have hh := radius_pos i
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos hh _),← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hh.le _))]
    congr 1
    field_simp; ring
  have geom (i : ℕ) : ∑ l ∈ Finset.range (i+1), radius l ≤ 2*radius i := by
    induction i with
    | zero => norm_num [radius]
    | succ i ih =>
      rw [Finset.sum_range_succ]; change _ ≤ 2*(2:ℝ)^(i+1)
      change _ ≤ 2*(2:ℝ)^i at ih
      change _ + (2:ℝ)^(i+1) ≤ _
      rw [pow_succ]; linarith
  have cover : {x : G | shell x ≤ j} = ⋃ i ∈ Finset.range (j+1), {x | shell x = i} := by ext x; simp
  rw [cover]
  classical
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), ∫⁻ x in {x | shell x = i}, (shellEnergy (d+1) (shell x))⁻¹ ∂μ :=
      (lintegral_biUnion_finset (fun i _ l _ ne => Set.disjoint_left.mpr fun x hx hx' => ne (hx.symm.trans hx'))
        (fun i _ => measurable_shell (measurableSet_singleton i)) _).le
    _ ≤ ∑ i ∈ Finset.range (j+1), C * ENNReal.ofReal (radius i) := by
      gcongr with i hi
      have hh : MeasurableSet {x : G | shell x = i} := measurable_shell (measurableSet_singleton i)
      calc
        _ = (shellEnergy (d+1) i)⁻¹ * μ {x | shell x = i} := by
          rw [← setLIntegral_const]
          apply setLIntegral_congr_fun hh; intro x hx; exact congrArg (fun l => (shellEnergy (d+1) l)⁻¹) hx
        _ ≤ _ := (mul_le_mul_right (shell_mass C growth i) _).trans_eq (factor i)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun i _ => (radius_pos i).le)]
      gcongr; exact geom j

/-- The Euclidean shell estimate uses the actual Lebesgue volume scaling
in every dimension at least two, including the low ball. -/
theorem euclidean_growth (d : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, volume {x : EuclideanSpace ℝ (Fin (d+2)) | shell x ≤ j} ≤ C * shellEnergy (d+2) j := by
  let c := Real.sqrt Real.pi^(d+2) / Real.Gamma ((d+2 : ℕ)/2 + 1)
  refine ⟨ENNReal.ofReal c,ENNReal.ofReal_ne_top,?_⟩
  intro j
  have eq : {x : EuclideanSpace ℝ (Fin (d+2)) | shell x ≤ j} = closedBall 0 (radius j) := by
    ext x; simp only [mem_ofPred_eq,shell_le_iff,mem_closedBall,dist_zero_right]
  rw [eq,EuclideanSpace.volume_closedBall,Fintype.card_fin,shellEnergy,ENNReal.ofReal_pow (radius_pos _).le]
  exact (mul_comm _ _).le

/-- At a lattice frequency all coordinates are integers in a box of
side 2r+1. Counting every coordinate gives the dimensional polynomial
bound independently of any spectral truncation. -/
theorem lattice_growth (d : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j,
    Measure.count {x : Fin (d+2) → ℤ | shell x ≤ j} ≤ C * shellEnergy (d+2) j := by
  refine ⟨(3:ℝ≥0∞)^(d+2),by finiteness,?_⟩
  intro j
  let R : ℕ := 2^j
  let box := Fintype.piFinset (fun _ : Fin (d+2) => Finset.Icc (-(R:ℤ)) R)
  have size : (Finset.Icc (-(R:ℤ)) R).card = 2*R+1 := by rw [Int.card_Icc]; omega
  have sub : {x : Fin (d+2) → ℤ | shell x ≤ j} ⊆ (box : Set (Fin (d+2) → ℤ)) := by
    intro x hx; apply Fintype.mem_piFinset.mpr; intro i
    have hi := (norm_le_pi_norm x i).trans ((shell_le_iff _ _).mp hx)
    change ‖x i‖ ≤ (2:ℝ)^j at hi
    rw [Int.norm_eq_abs,abs_le] at hi
    apply Finset.mem_Icc.mpr
    exact_mod_cast hi
  apply (measure_mono sub).trans
  rw [Measure.count_apply_finset]
  simp only [box,Fintype.card_piFinset,size,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hr : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have step : 2*R+1 ≤ 3*R := by omega
  have upper := Nat.pow_le_pow_left step (d+2)
  calc
    _ ≤ (((3*R : ℕ)^(d+2) : ℕ) : ℝ≥0∞) := by exact_mod_cast upper
    _ = _ := by
      simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,shellEnergy,radius,ENNReal.ofReal_pow (pow_pos (by norm_num : (0:ℝ)<2) _).le,
        ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
      simp [R,mul_pow]

end
end AttackOnStokes.Bridges.FourierShell
