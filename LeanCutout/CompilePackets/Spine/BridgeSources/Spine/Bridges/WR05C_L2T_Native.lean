import Spine.Bridges.StokesMode
import Spine.Bridges.WR05C_L2T
import ModifiedNSE.WienerConvolution

namespace AttackOnStokes.Bridges.WR05C_L2T

open MeasureTheory Set Filter ModifiedNSE
open scoped Interval BigOperators

noncomputable section

/-- Each complex Fourier coefficient is represented by its two real components. -/
abbrev Slot (d : ℕ) := Mode d × (Fin d × Fin 2)
abbrev Path (d : ℕ) := Slot d → ℝ → ℝ

def eigen {d : ℕ} (j : Slot d) := Wiener.eigenvalue j.1

def gapFactor := 1 + (4 * Real.pi ^ 2)⁻¹

private theorem torus_gap {d : ℕ} (j : Slot d) (hj : j.1 ≠ 0) : 4*Real.pi^2 ≤ eigen j := by
  obtain ⟨i,hi⟩ : ∃ i, j.1 i ≠ 0 := by
    by_contra! h
    exact hj (funext h)
  have ik : (j.1 i)^2 ≤ latticeSq j.1 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (j.1 k)) (Finset.mem_univ _)
  have hz : (0 : ℤ) < (j.1 i)^2 := sq_pos_of_ne_zero hi
  have h1 : (1:ℝ) ≤ (latticeSq j.1 : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ latticeSq j.1 by omega)
  unfold eigen Wiener.eigenvalue
  nlinarith only [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr h1)]

/-- A family of symmetric finite cutoffs of nonzero modes. The estimates hold
for every such cutoff and for every real Sobolev order. -/
structure Input (d : ℕ) where
  ν : ℝ
  T : ℝ
  order : ℝ
  δ : ℝ
  data : Slot d → ℝ
  force : Path d
  modes : ℕ → Finset (Mode d)
  nonzero : ∀ N k, k ∈ modes N → k ≠ 0
  symmetric : ∀ N k, k ∈ modes N ↔ -k ∈ modes N
  forceLp : ∀ j, MemLp (force j) 2 (volume.restrict (Icc 0 T))

variable {d : ℕ} (P : Input d)

namespace Input

def slots (N : ℕ) : Finset (Slot d) := (P.modes N) ×ˢ Finset.univ

def m (j : Slot d) := P.δ + eigen j
def w (j : Slot d) := P.m j ^ (P.order-1)
def y (j : Slot d) := StokesMode.solution (P.ν * eigen j) (P.data j) (P.force j)

def Fint (t : ℝ) (j : Slot d) := ∫ r in 0..t, (P.force j r)^2
def Dint (t : ℝ) (j : Slot d) := ∫ r in 0..t, (P.force j r - P.ν * eigen j * P.y j r)^2
def Yint (t : ℝ) (j : Slot d) := ∫ r in 0..t, (P.y j r)^2

end Input

open Input

def truncation (N : ℕ) : Path d := by
  classical
  exact fun j => if j.1 ∈ P.modes N then P.y j else 0

def realTransverse (v : Slot d → ℝ) : Prop :=
  (∀ k i b, v (-k,i,b) = (if b = 0 then 1 else -1) * v (k,i,b)) ∧
  ∀ k b, ∑ i : Fin d, (k i : ℝ) * v (k,i,b) = 0

theorem truncation_realTransverse (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 P.T)
    (ha : realTransverse P.data)
    (hf : ∀ᵐ r ∂volume.restrict (Icc 0 P.T), realTransverse (fun j => P.force j r)) :
    realTransverse (fun j => truncation P N j t) := by
  classical
  constructor
  · intro k i b
    by_cases hk : k ∈ P.modes N
    · have hrate : eigen (d := d) (-k,i,b) = eigen (k,i,b) := by
        simp [eigen, Wiener.eigenvalue, latticeSq]
      simp only [truncation, if_pos hk, if_pos ((P.symmetric N k).mp hk), y, hrate]
      apply StokesMode.solution_eq_const_mul _ _ _ _ _ _ ht (ha.1 k i b)
      filter_upwards [hf] with r hr; exact hr.1 k i b
    · have hn := mt (P.symmetric N k).mpr hk
      simp [truncation,hk,hn]
  · intro k b
    by_cases hk : k ∈ P.modes N
    · simp only [truncation, if_pos hk, y]
      apply StokesMode.sum_solution_zero _ _ _ _ (P.ν * Wiener.eigenvalue k) ht
      · intro i _; exact P.forceLp (k,i,b)
      · exact ha.2 k b
      · filter_upwards [hf] with r hr; exact hr.2 k b
    · simp [truncation, hk]

def physicalContext (N : ℕ) : Context (Path d) where
  nu := P.ν
  horizon := P.T
  metricShift := P.δ
  bandODE n z := (∀ j, j.1 ∉ P.modes n → z j = 0) ∧ ∀ j, j.1 ∈ P.modes n →
    z j 0 = P.data j ∧ AbsolutelyContinuousOnInterval (z j) 0 P.T ∧
    ∀ᵐ t, t ∈ uIcc (0:ℝ) P.T → HasDerivAt (z j) (P.force j t - P.ν*eigen j*z j t) t
  budget t := ∑ j ∈ P.slots N, P.w j * (P.m j * (P.data j)^2 + P.Fint t j/P.ν)
  energy t := ∑ j ∈ P.slots N, P.w j * P.m j * (P.y j t)^2
  lowerEnergy t := ∑ j ∈ P.slots N, P.w j * (P.y j t)^2
  derivativeSq t := ∑ j ∈ P.slots N, P.w j * P.Dint t j
  laplaceSq t := ∑ j ∈ P.slots N, P.w j * (eigen j)^2 * P.Yint t j
  dissipation t := ∑ j ∈ P.slots N, P.w j * (P.m j)^2 * P.Yint t j

private theorem forceLp_prefix (j : Slot d) {t : ℝ} (ht : t ≤ P.T) :
    MemLp (P.force j) 2 (volume.restrict (Icc 0 t)) :=
  (P.forceLp j).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht) le_rfl)

private theorem component_balance {t : ℝ} (ht : t ∈ Icc 0 P.T) (hν : 0 < P.ν) (j : Slot d) :
    P.w j*P.m j*(P.y j t)^2 - P.δ*(P.w j*(P.y j t)^2) + P.w j*P.Dint t j/P.ν +
      P.ν*(P.w j*(eigen j)^2*P.Yint t j) =
    P.w j*(P.m j*(P.data j)^2+P.Fint t j/P.ν) - P.δ*(P.w j*(P.y j 0)^2) := by
  have eq := StokesMode.square_balance ht.1 (P.ν * eigen j) (P.data j) (forceLp_prefix P j ht.2)
  change P.Fint t j = P.Dint t j + (∫ r in 0..t, (P.ν * eigen j * P.y j r)^2) +
    P.ν * eigen j * ((P.y j t)^2 - (P.data j)^2) at eq
  have extract : (∫ r in 0..t, (P.ν * eigen j * P.y j r)^2) = (P.ν*eigen j)^2 * P.Yint t j := by
    simp [Yint, mul_pow, intervalIntegral.integral_const_mul]
  rw [extract] at eq
  rw [show P.y j 0 = P.data j from StokesMode.solution_zero _ _ _]
  unfold m
  field_simp [hν.ne']
  linear_combination -(P.w j)*eq

private theorem Fint_mono (j : Slot d) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.Fint t j ≤ P.Fint P.T j := by
  apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall (fun _ => sq_nonneg _))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mpr (P.forceLp j).integrable_sq

theorem finite_cutoff_conclusion (N : ℕ) (hν : 0 < P.ν) (hT : 0 < P.T) : conclusion (physicalContext P N) := by
  classical
  constructor
  · intro n
    let z := truncation P n
    refine ⟨z, (fun j hj => by simp [z,truncation,hj]), ?_⟩
    intro j hj
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((P.forceLp j).integrable (by norm_num))
    simpa only [z, truncation, if_pos hj, y, StokesMode.solution_zero, true_and] using
      StokesMode.ac_and_ode (P.ν*eigen j) (P.data j) hi
  constructor
  · intro _ t ht
    dsimp only [physicalContext]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact component_balance P ht hν j
  · intro hδ t ht
    change P.δ = 1 at hδ
    have bounds (j : Slot d) (hj : j ∈ P.slots N) :
        P.w j * P.m j * (P.y j t)^2 ≤ P.w j * (P.m j*(P.data j)^2+P.Fint P.T j/P.ν) ∧
        P.ν*(P.w j*(P.m j)^2*P.Yint t j) ≤ gapFactor^2 * (P.w j*(P.m j*(P.data j)^2+P.Fint P.T j/P.ν)) := by
      have hEig := torus_gap j (P.nonzero N j.1 (Finset.mem_product.mp hj).1)
      have hd : 0 < 4 * Real.pi^2 := by positivity
      have hl : 0 < eigen j := hd.trans_le hEig
      have hM : P.m j = 1 + eigen j := by simp [m,hδ]
      have hmp : 0 ≤ P.m j := by rw [hM]; positivity
      have hW : 0 ≤ P.w j := Real.rpow_nonneg hmp _
      have h2 : P.m j ≤ 2*eigen j := by rw [hM]; nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
      have hr : P.m j ≤ gapFactor*eigen j := by
        unfold gapFactor
        rw [hM, add_mul, one_mul, inv_mul_eq_div]
        linarith only [(one_le_div hd).mpr hEig]
      have hB := add_le_add_right (div_le_div_of_nonneg_right (Fint_mono P j ht) hν.le) (P.m j*(P.data j)^2)
      have htrace := StokesMode.trace_bound ht.1 hν hmp h2 (P.data j) (forceLp_prefix P j ht.2)
      have hsmooth := StokesMode.smoothing_bound ht.1 hν hl.le (show eigen j ≤ P.m j by linarith [hM]) hr
        (P.data j) (forceLp_prefix P j ht.2)
      constructor
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (htrace.trans hB) hW
      · have hb := mul_le_mul_of_nonneg_left hB (sq_nonneg gapFactor)
        have hw := mul_le_mul_of_nonneg_left (hsmooth.trans hb) hW
        simpa only [Yint, y, mul_assoc, mul_comm, mul_left_comm] using hw
    dsimp only [physicalContext]
    constructor
    · exact Finset.sum_le_sum fun j hj => (bounds j hj).1
    · simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => (bounds j hj).2

#print axioms finite_cutoff_conclusion

end
end AttackOnStokes.Bridges.WR05C_L2T
