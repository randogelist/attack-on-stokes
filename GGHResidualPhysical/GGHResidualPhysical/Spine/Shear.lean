import GGHResidualPhysical.Spine.Spatial
import GGHResidualPhysical.Spine.Quant

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

namespace Lattice
variable {d : ℕ}

theorem wave_add (k l : Mode d) : wave (k+l) = wave k + wave l := by
  ext j
  simp [wave, freq, mul_add]

/-- Every advecting mode is perpendicular to both output frequencies in
the two-mode shear. The proof uses the same complex convolution as BX02. -/
theorem shear_B_zero {u : Series d} {e : Mode d}
    (hs : ∀ k, u k ≠ 0 → k = e ∨ k = -e)
    (ht : ∀ k, inner ℂ (wave k) (u k) = 0) : B u u = 0 := by
  funext k
  change B u u k = 0
  by_cases hk : k = 0
  · rw [hk, B_zero]
  have hterm (l : Mode d) : fourierTerm u u k l = 0 := by
    by_cases h : u l = 0
    · simp [fourierTerm, h]
    by_cases h' : u (k-l) = 0
    · simp [fourierTerm, h']
    have he : k-l = l ∨ k-l = -l := by
      rcases hs l h with hl | hl <;> rcases hs (k-l) h' with hj | hj <;>
        rw [hj, hl] <;> simp
    rcases he with he | he
    · have hkl := sub_eq_iff_eq_add.mp he
      have hz : inner ℂ (wave k) (u l) = 0 := by
        rw [hkl, wave_add, inner_add_left, ht l, add_zero]
      rw [fourierTerm, hz, mul_zero, zero_smul]
    · exact (hk ((sub_eq_iff_eq_add.mp he).trans (neg_add_cancel l))).elim
  have hz : fourierTerm u u k = (fun _ => (0 : Coeff d)) := funext hterm
  rw [B, if_neg hk, hz, tsum_zero, map_zero]

end Lattice

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
open GGHResidualPhysical.Lattice
variable {d m : ℕ} {X : Scale S H W Z}

/-- A Fourier coefficient description of the first smooth transverse mode.
The scale must supply the actual element and the linear coefficient map. -/
structure FirstMode (P : X.Spatial d m) where
  inj : Function.Injective P.coeff
  smul : ∀ (c : ℝ) f, P.coeff (c • f) = (c : ℂ) • P.coeff f
  h : W
  nz : X.D h ≠ 0
  k : Lattice.Mode d
  freq : q k = 2 * Real.pi
  support : ∀ l, P.coeff (X.D h) l ≠ 0 → l = k ∨ l = -k
  transverse : ∀ l, inner ℂ (wave l) (P.coeff (X.D h) l) = 0

namespace FirstMode
variable {P : X.Spatial d m} (U : FirstMode P)

def unitVector := ‖X.D U.h‖⁻¹ • U.h

theorem unit_norm : ‖X.graph.D U.unitVector‖ = 1 := by
  change ‖X.D (‖X.D U.h‖⁻¹ • U.h)‖ = 1
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr U.nz)]

theorem advect : X.graph.B U.unitVector U.unitVector = 0 := by
  have he : X.B U.h U.h = 0 := by
    apply U.inj
    have hz : P.coeff 0 = 0 := by simpa using U.smul 0 (0:Z)
    rw [P.nonlinear_symbol, shear_B_zero U.support U.transverse, hz]
  change X.B U.unitVector U.unitVector = 0
  simp [unitVector, map_smul, he]

theorem eigen : X.graph.L U.unitVector = (X.ν * (2 * Real.pi)^2) • X.graph.D U.unitVector := by
  have he : X.graph.L U.h = (X.ν * (2 * Real.pi)^2) • X.D U.h := by
    apply U.inj
    rw [U.smul]
    funext l
    rw [P.linear_symbol, Pi.smul_apply]
    by_cases h : P.coeff (X.D U.h) l = 0
    · rw [h, smul_zero, smul_zero]
    have hq : q l ^ 2 = (2 * Real.pi) ^ 2 := by
      rcases U.support l h with hl | hl
      · rw [hl, U.freq]
      · rw [hl, ← U.freq, q_sq, q_sq]
        simp [Lattice.freq]
    rw [hq]
  unfold unitVector
  rw [map_smul, he, map_smul]
  exact smul_comm _ _ _

theorem analytic_profile :
    SmoothProfile (fun u => AnalyticOnNhd ℝ u unitTimes) U.unitVector := by
  intro c _ f hf t _
  exact (amp_analytic c hf t (mem_univ t)).smul (analyticAt_const (v := U.unitVector))

theorem realized (j : ℕ) :
    X.graph.realized (fun u => AnalyticOnNhd ℝ u unitTimes)
      (Quant.shear (X.ν * (2 * Real.pi)^2) (X.graph.D U.unitVector) j) :=
  Quant.shear_realized U.analytic_profile U.eigen U.advect j

end FirstMode
end Scale
end GGHResidualPhysical
end
