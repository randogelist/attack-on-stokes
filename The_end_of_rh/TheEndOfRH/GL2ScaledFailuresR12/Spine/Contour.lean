import TheEndOfRH.GL2ScaledFailuresR12.Spine.Powers

/-! Numerical part of the disk and Gaussian argument in §87.
The analytic estimates below are inputs for every eligible twist,
before any restriction on its number of zeros. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter

/-- Real part of the Gaussian exponent at the center of the shifted line. -/
def verticalRate : ℝ :=
  1 / 100000000 + 2 * (1 / 100000000 : ℝ) ^ 2

/-- Upper rate on the horizontal segments and the original tails. -/
def edgeRate : ℝ :=
  12 / 100 - 2 * (7 / 10 : ℝ) ^ 2

/-- The vertical integral, the horizontal pieces, and the original two tails.
The last two terms in the magnitude estimate account for the unit ideal
and removal of the Gaussian coefficient tail beyond 20 L. -/
def GaussianPieces (K L B value : ℝ) : Prop :=
  ∃ v h t : ℝ,
    v ≤ K * Real.exp (verticalRate * L + B) ∧
    h ≤ K * Real.sqrt L * Real.exp (edgeRate * L + B) ∧
    t ≤ K * Real.sqrt L * Real.exp (edgeRate * L) ∧
    value ≤ v + h + t + Real.exp (-L / 8) + K * Real.exp (-L)

variable {M X : Type*} [Monoid X]

/-- The three-circles estimate for the log modulus after division by
the Blaschke factors, and the separate Gaussian estimates. The factor
R ((1 + N) / R)^η is the normalized form of (1 + N)^η R^(1 - η).
None of these bounds presupposes a zero-count threshold. -/
def DiskInput (D : Twists M X) (J : ℕ) : Prop :=
  ∃ C η K : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ 0 < K ∧
    ∀ᶠ U : ℝ in atTop,
      ∀ l, D.atMod (fixedR J U) l → ∀ x ∈ D.generators l (fixedR J U),
        D.freq x ≤ 1 → ∀ j ∈ powers J, ∃ B : ℝ,
          B ≤ C * (((1 + (D.counted l (x ^ j) : ℝ)) / fixedR J U) ^ η) *
            fixedR J U ∧
          GaussianPieces K (Real.log U) B (D.magnitude U l (x ^ j))

/-- Select the positive relative count cutoff before taking U large. -/
theorem disk_cutoff {C η rate : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hrate : 0 < rate) :
    ∃ a : ℝ, 0 < a ∧ C * ((2 * a) ^ η) * rate = 1 / 1000000000 := by
  let z : ℝ := (1 / 1000000000 : ℝ) / (C * rate)
  have hz : 0 < z := by
    dsimp only [z]
    positivity
  refine ⟨z ^ (1 / η) / 2, by positivity, ?_⟩
  have hhalf : 2 * (z ^ (1 / η) / 2) = z ^ (1 / η) := by ring
  have hinv : (1 / η) * η = 1 := div_mul_cancel₀ _ hη.ne'
  rw [hhalf, ← Real.rpow_mul hz.le, hinv, Real.rpow_one]
  calc
    C * z * rate = z * (C * rate) := by ring
    _ = 1 / 1000000000 := div_mul_cancel₀ _ (mul_pos hC hrate).ne'

private theorem gaussian_edge_bound {K L B : ℝ}
    (hK : 0 < K) (hL : 0 ≤ L) (hB : B ≤ (1 / 1000000000 : ℝ) * L) :
    K * Real.sqrt L * Real.exp (edgeRate * L + B) ≤
      K * Real.exp ((13 / 1000000000 : ℝ) * L) := by
  have hs : Real.sqrt L ≤ Real.exp (L / 2) := by
    nlinarith only [Real.sq_sqrt hL, sq_nonneg (Real.sqrt L - 1),
      Real.add_one_le_exp (L / 2)]
  have he : L / 2 + (edgeRate * L + B) ≤ (13 / 1000000000 : ℝ) * L := by
    have hrate : edgeRate ≤ -1 / 2 := by norm_num [edgeRate]
    linarith only [hL, hB, mul_le_mul_of_nonneg_right hrate hL]
  calc
    _ ≤ K * Real.exp (L / 2) * Real.exp (edgeRate * L + B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK.le)
        (Real.exp_pos _).le
    _ = K * Real.exp (L / 2 + (edgeRate * L + B)) := by
      rw [Real.exp_add (L / 2) (edgeRate * L + B), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hK.le

theorem GaussianPieces.bound {K L B value : ℝ}
    (h : GaussianPieces K L B value) (hK : 0 < K) (hL : 0 ≤ L)
    (hB : B ≤ (1 / 1000000000 : ℝ) * L) :
    value ≤ (4 * K + 1) * Real.exp ((13 / 1000000000 : ℝ) * L) := by
  obtain ⟨v, hseg, t, hv, hh, ht, hvalue⟩ := h
  have hvRate : verticalRate * L + B ≤ (13 / 1000000000 : ℝ) * L := by
    have hrate : verticalRate ≤ 12 / 1000000000 := by norm_num [verticalRate]
    linarith only [hB, mul_le_mul_of_nonneg_right hrate hL]
  have hv' := hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hvRate) hK.le)
  have hh' := hh.trans (gaussian_edge_bound hK hL hB)
  have htEdge := gaussian_edge_bound (B := 0) hK hL (by positivity)
  rw [add_zero] at htEdge
  have ht' := ht.trans htEdge
  have hunit : Real.exp (-L / 8) ≤ Real.exp ((13 / 1000000000 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith only [hL])
  have htail : K * Real.exp (-L) ≤ K * Real.exp ((13 / 1000000000 : ℝ) * L) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL])) hK.le
  rw [add_mul, one_mul, mul_assoc (4 : ℝ) K]
  linarith only [hvalue, hv', hh', ht', hunit, htail]

/-- The fixed-J implication from the numerical disk and inversion inputs
to the contour estimate used in the simultaneous concentration proof. -/
theorem contour_of_disk {D : Twists M X} {J : ℕ} (hJ : 0 < J)
    (h : DiskInput D J) : Contour270 D J := by
  obtain ⟨C, η, K, hC, hη, _, hK, hdisk⟩ := h
  have hrate : 0 < 100 * (J : ℝ) ^ 2 := by positivity
  obtain ⟨a, ha, hchoice⟩ := disk_cutoff hC hη hrate
  refine ⟨a, 4 * K + 1, ha, by positivity, ?_⟩
  have hlim := fixedR_limit hJ
  filter_upwards [hdisk, eventually_gt_atTop (1 : ℝ),
    hlim.eventually (eventually_gt_atTop (0 : ℝ)),
    hlim.eventually (eventually_ge_atTop (1 / a))] with U hU hU1 hR hlarge
  intro l hl x hx hf j hj hcount
  obtain ⟨B, hB, hpieces⟩ := hU l hl x hx hf j hj
  have hone : 1 ≤ fixedR J U * a := (div_le_iff₀ ha).mp hlarge
  have hratio : (1 + (D.counted l (x ^ j) : ℝ)) / fixedR J U ≤ 2 * a := by
    apply (div_le_iff₀ hR).mpr
    rw [mul_comm (fixedR J U) a] at hone
    rw [mul_assoc (2 : ℝ) a]
    linarith only [hone, hcount]
  have hp := Real.rpow_le_rpow (by positivity) hratio hη.le
  apply GaussianPieces.bound hpieces hK (Real.log_pos hU1).le
  calc
    B ≤ C * (((1 + (D.counted l (x ^ j) : ℝ)) / fixedR J U) ^ η) *
        fixedR J U := hB
    _ ≤ C * ((2 * a) ^ η) * fixedR J U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) hR.le
    _ = (1 / 1000000000 : ℝ) * Real.log U := by
      unfold fixedR logChart
      rw [← mul_assoc, hchoice]

end R07GL2.Scaled.R12
end
