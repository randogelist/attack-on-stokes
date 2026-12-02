import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

open Filter
open scoped Topology

namespace AHVR.PrimeReconstruction

def width (X : ℕ) : ℝ := (Real.sqrt (Real.log (X : ℝ)))⁻¹

theorem width_pos {X : ℕ} (hX : 2 ≤ X) : 0 < width X := by
  have hx : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  exact inv_pos.mpr (Real.sqrt_pos.2 (Real.log_pos hx))

theorem width_eventually_pos : ∀ᶠ X : ℕ in atTop, 0 < width X :=
  (eventually_ge_atTop (2 : ℕ)).mono fun _ hX => width_pos hX

theorem width_tendsto_zero : Tendsto width atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

def responsePoint (X : ℕ) (t : ℝ) : ℂ := ⟨1 / 2 + width X, t⟩

theorem responsePoint_continuous (X : ℕ) : Continuous (responsePoint X) := by
  change Continuous (fun t : ℝ => Complex.mk (1 / 2 + width X) t)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

end AHVR.PrimeReconstruction
