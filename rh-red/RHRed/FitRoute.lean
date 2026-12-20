import RHRed.FitBudget
import RHRed.Ladder
import RHRed.LogThree
import New.Data.DataExist

/-!
The second-scale argument adapts New/Main.lean from the compact GRH proof
by Levent Alpöge with Claude, copyright 2026 Anthropic, PBC.
See that project's NOTICE and LICENSE (Apache 2.0).
-/

namespace RHRed.Twist

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

set_option maxHeartbeats 0 in
/-- Reduce the internal exponent to pay for an arbitrary fixed power of
    log b. The public error bound and modulus are unchanged. -/
theorem eventual (P : Parameters) {k : ℕ} (H : ∀ D : Data P, Required D k)
    {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  let η := ε / ((k : ℝ) + 8)
  have hk : 0 < (k : ℝ) + 8 := by positivity
  have he : 0 < η / 6 ∧ η < 1 / 100 := by
    have hε : 0 < ε := by linarith [h.1]
    constructor
    · unfold η
      positivity
    · exact (div_lt_iff₀ hk).mpr (by linarith [h.2, Nat.cast_nonneg (α := ℝ) k])
  filter_upwards [he.elim (RHRed.powerData P), tendsto_log_atTop.const_mul_atTop (r := 1e6)
    (by bound) (RHRed.coarseWindow (isPolar_primeError PrimeSevenModEight.mod_eight
      (P.coprime_N₁_d 0).coprime_mul_right)
      (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left))]
    with x ⟨D, _, _, l, e, H'⟩ W
  subst x
  simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  have pay : ((k : ℝ) + 8) * log D.logB = ε * D.logX := by
    rw [e, ← mul_assoc, show ((k : ℝ) + 8) * η = ε by unfold η; field_simp]
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  calc primeError P.d P.N₀ D.x = D'.m * D'.remainder / D'.m / D'.a / #D.thick +
        (primeError P.d P.N₀ D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by
          simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ k * D'.budget / D'.m / D'.a / #D.thick + exp (-(1e6 * D.logX)) := by
      grw [star D' (H D'), w]
    _ ≤ _ := D'.le_of_hasLogBound (by
      have hc : 64 ≤ P.c := (Data.c_ge (P := P)).1
      have sc := D.scale.1
      have sx := D.scale.2.1
      norm_num at sc sx
      have hx : 0 < D.logX := by linarith only [hc, sc, sx]
      have hp := mul_pos (show 0 < ε by linarith only [h.1]) hx
      rw [← lt_sub_iff_add_lt, max_lt_iff]
      constructor <;> norm_num [D'] <;> linarith only [hc, sc, sx, hp, pay])

/-- The power can depend on the auxiliary prime. -/
def LocalSupply : Prop :=
  ∀ P : Parameters, P.N₀ = 18480 → ∃ k : ℕ, ∀ D : Data P, Required D k

theorem fromPaired (H : LocalSupply) : _root_.RiemannHypothesis := by
  apply RHRed.analyticChord
  intro d hd ε hε
  let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, RHInterchange.auxPrimeCongruences d hd⟩
  obtain ⟨k, h⟩ := H P rfl
  exact eventual P h hε

theorem viaPaired : _root_.RiemannHypothesis :=
  fromPaired (fun _ _ => ⟨2, fun D => singletonSupply D⟩)

end RHRed.Twist
