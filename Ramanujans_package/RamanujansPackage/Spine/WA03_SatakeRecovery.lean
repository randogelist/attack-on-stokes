import RamanujansPackage.Spine.WA02_JumpLocalization

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open LanglandsAssembly.PoissonLelongTopLevel

namespace RamanujansPackage

/-- WA03a: finite consecutive power-trace block recovery. Group repeated
parameters, invert the Vandermonde matrix on distinct nonzero parameters,
then replace the block sum by its maximum times the block length.
This construction remains to be formalized. -/
def SatakeBlockRecovery (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (v : F.Place π),
    ∃ (d : ℕ) (A : ℝ), 0 < d ∧ 0 < A ∧
      ∀ (k : ℕ) (j : Fin (F.satake π v).rank),
        ∃ r : ℕ, r < d ∧
          ‖(F.satake π v).alpha j‖ ^ (2 * k) ≤
            A * traceEnergy (F.satake π v) (k + r)

/-- WA03b: elementary square-root/subexponential cutoff-scale estimate.
It includes the prime-power index domain for the cutoff receiver. -/
def PrimePowerScaleEnvelope : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (d : ℕ) (ε : ℝ), 0 < ε →
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 2 ≤ k →
      ∀ r : ℕ, r < d →
        3 ≤ p ^ (k + r) ∧
        cutoffScale (p ^ (k + r)) ≤
          B * Real.exp ((k : ℝ) * (Real.log (p : ℝ) / 2 + ε))

def SatakeQuarterGrowth (S : SatakeDatum) : Prop :=
  ∀ (j : Fin S.rank) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ‖S.alpha j‖ ^ (2 * k) ≤
        C * Real.exp ((k : ℝ) * (Real.log S.q / 2 + ε))

/-- Recover the exponent by testing arbitrarily large integral powers.
There is no power-trace cancellation hypothesis here. -/
theorem AX_QUARTER_BOUND_OF_RADIAL_GROWTH
    (S : SatakeDatum) (h : SatakeQuarterGrowth S) :
    ∀ j : Fin S.rank, ‖S.alpha j‖ ≤
      Real.exp (Real.log S.q / 4) := by
  intro j
  have hr : 0 < ‖S.alpha j‖ := norm_pos_iff.mpr (S.alpha_ne_zero j)
  have hlog : Real.log ‖S.alpha j‖ ≤ Real.log S.q / 4 := by
    by_contra hn
    let ε : ℝ := Real.log ‖S.alpha j‖ - Real.log S.q / 4
    have he : 0 < ε := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨C, hC, hb⟩ := h j ε he
    obtain ⟨k, hk⟩ := exists_nat_gt (max (2 : ℝ) (Real.log C / ε))
    have hk2r : (2 : ℝ) < (k : ℝ) :=
      (le_max_left _ _).trans_lt hk
    have hk2 : 2 ≤ k := by exact_mod_cast hk2r.le
    have hlarge : Real.log C < (k : ℝ) * ε :=
      (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
    have hl := Real.log_le_log (pow_pos hr _) (hb k hk2)
    rw [Real.log_pow, Real.log_mul (ne_of_gt hC)
      (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hl
    push_cast at hl
    dsimp [ε] at hlarge hl
    nlinarith only [hlarge, hl]
  calc
    ‖S.alpha j‖ = Real.exp (Real.log ‖S.alpha j‖) :=
      (Real.exp_log hr).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

/-- Divide the exact prime-power coefficient by its positive logarithm,
use the finite block maximum, and absorb the fixed block scale. -/
theorem RS_RADIAL_GROWTH_OF_COEFFICIENT_BOUND
    (F : RSFamily) (Q : RSQuadraticReadout F)
    (R : SatakeBlockRecovery F) (E : PrimePowerScaleEnvelope)
    (h : ∀ π : F.Representation, RSCoefficientBound (F.datum π)) :
    ∀ (π : F.Representation) (v : F.Place π),
      SatakeQuarterGrowth (F.satake π v) := by
  intro π v j ε hε
  obtain ⟨C, hC, hc⟩ := h π
  obtain ⟨d, A, _, hA, hblock⟩ := R π v
  obtain ⟨B, hB, hscale⟩ := E (F.prime π v)
    (F.prime_isPrime π v) d ε hε
  have hp : 1 < (F.prime π v : ℝ) := by
    exact_mod_cast (F.prime_isPrime π v).one_lt
  have hlog : 0 < Real.log (F.prime π v : ℝ) := Real.log_pos hp
  refine ⟨A * (C + 1) * B / Real.log (F.prime π v : ℝ),
    div_pos (by positivity) hlog, ?_⟩
  intro k hk
  obtain ⟨r, hr, hrad⟩ := hblock k j
  let X : ℕ := F.prime π v ^ (k + r)
  obtain ⟨hX, hsc⟩ := hscale k hk r hr
  have hxpos : 0 < (X : ℝ) := by
    exact_mod_cast (show 0 < X by omega)
  have hden : 0 < cutoffScale X :=
    mul_pos (Real.sqrt_pos.2 hxpos) (Real.exp_pos _)
  have hb := hc X hX
  unfold normalizedCoeff at hb
  rw [abs_div, abs_of_pos hden] at hb
  have hcoeff : |(F.datum π).coeff X| ≤ C * cutoffScale X :=
    (div_le_iff₀ hden).mp hb
  have hkpos : 1 ≤ k + r := by omega
  have hq := Q π v (k + r) hkpos
  change (F.datum π).coeff X =
    traceEnergy (F.satake π v) (k + r) * Real.log (F.prime π v : ℝ) at hq
  have ht0 : 0 ≤ traceEnergy (F.satake π v) (k + r) := by
    unfold traceEnergy
    positivity
  have ht : traceEnergy (F.satake π v) (k + r) *
      Real.log (F.prime π v : ℝ) ≤ C * cutoffScale X := by
    simpa only [hq, abs_of_nonneg (mul_nonneg ht0 hlog.le)] using hcoeff
  rw [F.residue_eq π v]
  have hsc' : cutoffScale X ≤
      B * Real.exp ((k : ℝ) * (Real.log (F.prime π v : ℝ) / 2 + ε)) := hsc
  have htc := ht.trans (mul_le_mul_of_nonneg_left hsc' hC)
  have hc' : C ≤ C + 1 := by linarith
  have ht' := (le_div_iff₀ hlog).2
    (htc.trans (mul_le_mul_of_nonneg_right hc' (by positivity)))
  calc
    ‖(F.satake π v).alpha j‖ ^ (2 * k) ≤
        A * traceEnergy (F.satake π v) (k + r) := hrad
    _ ≤ A * ((C + 1) *
        (B * Real.exp ((k : ℝ) * (Real.log (F.prime π v : ℝ) / 2 + ε))) /
          Real.log (F.prime π v : ℝ) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left ht' hA.le
    _ = _ := by ring

/-- Downstream receiver; one safe interval per representation suffices. -/
theorem RAMANUJAN_1_4_OF_RS_LOCAL_L1
    (F : RSFamily) (h : RSLocalL1Bound F)
    (I : ∀ π : F.Representation, SafeInterval (F.datum π))
    (J : ∀ π : F.Representation, JumpAnalysis (F.datum π) (I π))
    (Q : RSQuadraticReadout F) (R : SatakeBlockRecovery F)
    (E : PrimePowerScaleEnvelope) : RAMANUJAN_1_4 F := by
  have hc : ∀ π : F.Representation, RSCoefficientBound (F.datum π) :=
    fun π => RS_COEFFICIENT_BOUND_OF_LOCAL_L1
      (F.datum π) (I π) (J π) (h π (I π))
  intro π v j
  exact AX_QUARTER_BOUND_OF_RADIAL_GROWTH (F.satake π v)
    (RS_RADIAL_GROWTH_OF_COEFFICIENT_BOUND F Q R E hc π v) j

end RamanujansPackage
