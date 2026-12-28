import TheEndOfRH.GL2ScaledFailuresR12.Spine.Band

/-! The one-modulus test with a growing allowance of distinct zeros. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

variable {M X : Type*}

def upperR : ℝ → ℝ := powerChart (1 / 4000000)

def tolerance (R : ℝ) : ℝ := Real.sqrt (Real.log R) / Real.log (Real.log R)

def few (D : Twists M X) (l : M) (R r : ℝ) : Finset X :=
  (D.cap l).filter (fun x =>
    Real.exp ((7325 / 10000 : ℝ) * R) < (D.orderSq l x : ℝ) ∧
    (D.distinctLow l x : ℝ) ≤ r)

/-- (263) restricted to high orders. At this scale log U = 4000000 log R. -/
def Few263 (D : Twists M X) (T : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ U : ℝ in atTop, Threat T c U → ∀ l, D.atMod (upperR U) l →
      ∀ r : ℝ, 0 ≤ r →
        ((few D l (upperR U) r).card : ℝ) ≤
          C * (1 + r^2) * (Real.exp (upperR U) * Real.log (upperR U) / upperR U)

def Test264 (D : Twists M X) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ l, D.atMod R l ∧
    Real.exp R * (Real.log R)^2 / R ≤ ((few D l R (tolerance R)).card : ℝ)

theorem tolerance_gap {C : ℝ} (hc : 0 < C) :
    ∀ᶠ R : ℝ in atTop, 0 ≤ tolerance R ∧
      C * (1 + (tolerance R)^2) * (Real.exp R * Real.log R / R) <
        Real.exp R * (Real.log R)^2 / R := by
  have hll : Tendsto (fun R : ℝ => Real.log (Real.log R)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2 * C)),
    hll.eventually (eventually_gt_atTop (2 * C + 1))] with R hr hl hll'
  have hR : 0 < R := by linarith
  have hl' : 0 < Real.log R := Real.log_pos hr
  have ht : 0 < Real.log (Real.log R) := by linarith
  have hs : 2 * C < (Real.log (Real.log R))^2 := by
    nlinarith only [hll', sq_nonneg (Real.log (Real.log R) - 1), hc]
  refine ⟨div_nonneg (Real.sqrt_nonneg _) ht.le, ?_⟩
  have hsmall : 2 * C * (tolerance R)^2 < Real.log R := by
    unfold tolerance
    rw [div_pow, Real.sq_sqrt hl'.le, ← mul_div_assoc]
    apply (div_lt_iff₀ (pow_pos ht 2)).mpr
    rw [mul_comm (Real.log R)]
    exact mul_lt_mul_of_pos_right hs hl'
  have hcoeff : C * (1 + (tolerance R)^2) < Real.log R := by
    linarith only [hl, hsmall]
  calc
    _ < Real.log R * (Real.exp R * Real.log R / R) :=
      mul_lt_mul_of_pos_right hcoeff (div_pos (mul_pos (Real.exp_pos _) hl') hR)
    _ = _ := by ring

theorem band_of_few {D : Twists M X} {T : ℝ → ℝ}
    (hu : Few263 D T) (ht : Test264 D) : Band77 T := by
  unfold Test264 at ht
  apply band_of_no_threat
  intro c hc
  obtain ⟨C, hC, hbound⟩ := hu c hc
  have hlim : Tendsto upperR atTop atTop :=
    powerChart_limit (rate := 1 / 4000000) (by norm_num)
  filter_upwards [hbound, hlim.eventually ht, hlim.eventually (tolerance_gap hC)]
    with U hU htest hgap
  intro hth
  obtain ⟨l, hl, hle⟩ := htest
  exact (not_le_of_gt hgap.2) (hle.trans (hU hth l hl _ hgap.1))

end R07GL2.Scaled.R12
end
