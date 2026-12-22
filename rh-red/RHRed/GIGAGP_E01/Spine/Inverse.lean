import RHRed.GIGAGP_E01.Spine.Lift
import RHRed.GIGAGP_E01.Spine.Triangle
import New.Endgame.LongForms

/-!
GIGA_GP E01 · Inverse
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

-- New/Endgame/LongForms.lean L19–32. Keep the multiplier unsquared.
section
open Finset Real

variable {P} {D : Data P} {θ : PrimePadicIso → D.MFoldTwist}

lemma Data.gp_exchange_root {c : D.MFoldTwist → ℂ} {n}
    (h : D.GPSquares n c) (o : D.GPFit θ) :
    D.GPLocal (n * (D.t : ℝ)) fun i ↦ (‖c (θ i) / c 1‖ : ℂ)⁻¹ := by
  intro i
  have H := h θ o i
  change ‖i.2 ((‖c (θ i) / c 1‖ ^ 2 :)⁻¹)‖ ≤
    exp ((n : ℝ) * (2 * (D.t : ℝ)) * D.gpUnit i.1.val) at H
  change ‖i.2 ((‖c (θ i) / c 1‖ : ℂ)⁻¹)‖ ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (exp_pos _).le
  rw [← norm_pow, ← map_pow, inv_pow, ← exp_nat_mul]
  rw [show (↑(2 : ℕ) : ℝ) * ((n * (D.t : ℝ)) * D.gpUnit i.1.val) =
      (n : ℝ) * (2 * (D.t : ℝ)) * D.gpUnit i.1.val by push_cast; ring]
  simpa only [Complex.ofReal_pow] using H

lemma Data.gp_inverse (o : D.GPFit θ) :
    GPEnvelope (D.m * D.gpLiftArch)
      (fun p ↦ D.m * D.gpLiftCost p + D.rowDim * ((D.m : ℝ) * D.m * D.t * D.gpUnit p))
      fun i ↦ D.𝔷 (1 : D.MFoldTwist) / D.𝔷 (θ i) := by
  choose c cost _ vol using D.gp_volume
  have lifts : GPEnvelope (D.m * D.gpLiftArch) (fun p ↦ D.m * D.gpLiftCost p)
      (∏ j ∈ Icc 1 D.m, fun i ↦ D.liftVolume 1 j / D.liftVolume (θ i) j) :=
    (GPEnvelope.prod (s := Icc 1 D.m) fun j h ↦ by exact gp_lift o ⟨j, mem_Icc.1 h⟩).mono
      (by simp) (by intro; simp) fun _ ↦ le_rfl
  refine (lifts.mul (GPEnvelope.local_only ((gp_exchange_root cost o).pow D.rowDim))).mono
    (by simp) (by intro; simp only [Pi.add_apply, Nat.cast_mul]; exact le_of_eq (by ring)) ?_
  intro i
  exact (congrArg (‖i.2 ·‖) (by simp [vol, mul_pow, div_pow, ← pow_mul] <;> ring)).le

end
