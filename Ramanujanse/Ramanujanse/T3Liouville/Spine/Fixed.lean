import Ramanujanse.T3Liouville.Spine.Duality

/-! A bound uniform in time at a single Fourier cutoff.
The factor grows with the cutoff and cannot prove the desired estimate by itself. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
namespace T3Liouville

private theorem fixed_sign {ν z A : ℝ} (hν : 0 < ν) (hz : 0 ≤ z) (hu : z ≤ A) :
    2 * ν ^ 4 * (z ^ 2 / ν ^ 3) + A * (-2 * ν * z) ≤ 0 := by
  calc
    _ = 2 * ν * (z ^ 2 / ν ^ 3 * ν ^ 3) + A * (-2 * ν * z) := by ring
    _ = 2 * ν * z * (z - A) := by
      rw [div_mul_cancel₀ _ (pow_pos hν 3).ne']
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu)

/-- A finite-cutoff supersolution, using only the actual dissipation and
energy identities. Both the datum and the payment horizon are uniform. -/
theorem fixed_action_bound (ν : ℝ) (hν : 0 < ν) (R : ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ a : SmoothDatum, canonicalD ν hν a n 0 ≤ R ^ 2 →
      ∀ T : ℝ, 0 ≤ T → paid ν hν a n T ≤ B := by
  let M := (2 * Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2
  let A := M * R ^ 2
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA : 0 ≤ A := mul_nonneg hM (sq_nonneg _)
  refine ⟨A * R ^ 2 / (2 * ν ^ 4), ?_⟩
  intro a ha T hT
  let g := canonicalFamily ν hν a n
  let E : ℝ → ℝ := fun t => coefficientEnergy (n + 1) (g.coeff t)
  have hE0 : E 0 ≤ R ^ 2 :=
    (coefficientEnergy_le_dissipation (n + 1) (g.coeff 0)).trans ha
  have hE : ∀ t : ℝ, 0 ≤ t → E t ≤ R ^ 2 :=
    fun _ ht => (g.coefficientEnergy_le_initial hν.le ht).trans hE0
  let F : ℝ → ℝ := fun t => 2 * ν ^ 4 * paid ν hν a n t + A * E t
  have hm : AntitoneOn F (Ici 0) := by
    have hc : ContinuousOn E (Ici 0) := g.coefficientEnergy_continuousOn
    have hd : ∀ t ∈ interior (Ici (0 : ℝ)), ∃ r : ℝ, HasDerivAt F r t ∧ r ≤ 0 := by
      rw [interior_Ici]
      intro t ht
      have ht' : 0 < t := ht
      have hEd : HasDerivAt E (-2 * ν * canonicalD ν hν a n t) t :=
        (g.coefficientEnergy_identity ht'.le).hasDerivAt (Ici_mem_nhds ht')
      have hZ : canonicalD ν hν a n t ≤ A :=
        (dissipation_le_cutoff_energy (n + 1) (g.coeff t)).trans
          (mul_le_mul_of_nonneg_left (hE t ht'.le) hM)
      exact ⟨_, ((paid_deriv ν hν a n t ht').const_mul (2 * ν ^ 4)).add
        (hEd.const_mul A), fixed_sign hν (canonicalD_nonneg ν hν a n t) hZ⟩
    have hcF : ContinuousOn F (Ici 0) :=
      (continuousOn_const.mul (paid_continuous ν hν a n)).add (continuousOn_const.mul hc)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcF ?_ ?_
    · intro t ht
      obtain ⟨_, hr, _⟩ := hd t ht
      exact hr.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hr, hle⟩ := hd t ht
      exact hr.deriv.trans_le hle
  apply (le_div_iff₀ (by positivity : 0 < 2 * ν ^ 4)).mpr
  rw [mul_comm (paid ν hν a n T) (2 * ν ^ 4)]
  calc
    _ ≤ F T := le_add_of_nonneg_right (mul_nonneg hA (coefficientEnergy_nonneg (n + 1) (g.coeff T)))
    _ ≤ F 0 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT
    _ = A * E 0 := by simp only [F, paid_zero, mul_zero, zero_add]
    _ ≤ A * R ^ 2 := mul_le_mul_of_nonneg_left hE0 hA

end T3Liouville
end
