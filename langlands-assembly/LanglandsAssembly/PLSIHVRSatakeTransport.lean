import LanglandsAssembly.PoissonLelongTopLevel

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace LanglandsAssembly.PLSIAxiomatic
open PoissonLelongTopLevel

private theorem unit_pow_le_one (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1)
    (k : ℕ) : x ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x ^ (k + 1) = x ^ k * x := pow_succ x k
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right ih hx
      _ = x := one_mul x
      _ ≤ 1 := h1

/-- Derive the moment bounds from the registered HVR probability measure. -/
theorem HVR_NORMALIZED_MOMENT_UNIT_INTERVAL (H : HVRPositiveResolvent) (k : ℕ) :
    0 ≤ H.actualNormalizedMoment k ∧ H.actualNormalizedMoment k ≤ 1 := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  have hs : Set.Icc (0 : ℝ) 1 ∈ ae H.sigma :=
    (mem_ae_iff_prob_eq_one (μ := H.sigma) measurableSet_Icc).2
      H.support_on_unit_interval
  have hae : ∀ᵐ x ∂H.sigma, x ∈ Set.Icc (0 : ℝ) 1 := hs
  have hn : ∀ᵐ x ∂H.sigma, 0 ≤ x ^ k :=
    hae.mono (fun x hx => pow_nonneg hx.1 k)
  have hl : ∀ᵐ x ∂H.sigma, x ^ k ≤ (1 : ℝ) :=
    hae.mono (fun x hx => unit_pow_le_one x hx.1 hx.2 k)
  have hi : (∫ x : ℝ, x ^ k ∂H.sigma) ≤
      ∫ _ : ℝ, (1 : ℝ) ∂H.sigma :=
    integral_mono_of_nonneg hn (integrable_const (1 : ℝ)) hl
  rw [← H.moments k]
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  simpa [integral_const, Measure.real, measure_univ] using hi

/-- Any nonnegative uniform horizontal bound; no supremum convention is needed. -/
def GlobalDisplacementBound (F : LanglandsFamily) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ D : F.Datum, ∀ ρ : ℂ, F.nontrivialZero D ρ →
    |ρ.re - (1 : ℝ) / 2| ≤ δ

def satakeRadialMoment (S : SatakeDatum) (k : ℕ) : ℝ :=
  (∑ j : Fin S.rank, ‖S.alpha j‖ ^ (2 * k)) / (S.rank : ℝ)

def CentralCharacterUnitary (S : SatakeDatum) : Prop :=
  (∏ j : Fin S.rank, ‖S.alpha j‖) = 1

/-- New open transport condition, not an inhabitant supplied by HVR. -/
structure HVRSatakeCofinalTransport (H : HVRPositiveResolvent)
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) : Prop where
  transport : ∀ v, ∃ C : ℝ, 0 ≤ C ∧
    ∀ δ : ℝ, GlobalDisplacementBound F δ → ∀ R : ℝ,
      ∃ k : ℕ, R < (k : ℝ) ∧
        satakeRadialMoment (S v) k ≤
          (1 + C * H.actualNormalizedMoment k) *
            Real.exp (2 * (k : ℝ) * Real.log (S v).q * δ)

/-- Cofinal positive moments control every individual radius. -/
theorem SATAKE_LOG_RADIUS_BOUND_OF_HVR_COFINAL_TRANSPORT
    (H : HVRPositiveResolvent) (S : SatakeDatum) (δ C : ℝ)
    (hC : 0 ≤ C)
    (ht : ∀ R : ℝ, ∃ k : ℕ, R < (k : ℝ) ∧
      satakeRadialMoment S k ≤ (1 + C * H.actualNormalizedMoment k) *
        Real.exp (2 * (k : ℝ) * Real.log S.q * δ)) :
    ∀ j : Fin S.rank, Real.log ‖S.alpha j‖ ≤ Real.log S.q * δ := by
  intro j
  have hn : 0 < (S.rank : ℝ) := by exact_mod_cast S.rank_pos
  have hr : 0 < ‖S.alpha j‖ := norm_pos_iff.mpr (S.alpha_ne_zero j)
  have hK : 0 < (S.rank : ℝ) * (1 + C) := mul_pos hn (by linarith)
  by_contra hbad
  have hd : 0 < Real.log ‖S.alpha j‖ - Real.log S.q * δ :=
    sub_pos.mpr (lt_of_not_ge hbad)
  have hd2 : 0 < 2 * (Real.log ‖S.alpha j‖ - Real.log S.q * δ) := by linarith
  obtain ⟨k, hk, hb⟩ := ht
    (Real.log ((S.rank : ℝ) * (1 + C)) /
      (2 * (Real.log ‖S.alpha j‖ - Real.log S.q * δ)))
  have hstrict : Real.log ((S.rank : ℝ) * (1 + C)) <
      (k : ℝ) * (2 * (Real.log ‖S.alpha j‖ - Real.log S.q * δ)) :=
    (div_lt_iff₀ hd2).mp hk
  have hm := (HVR_NORMALIZED_MOMENT_UNIT_INTERVAL H k).2
  have hfactor : 1 + C * H.actualNormalizedMoment k ≤ 1 + C := by
    have hh := mul_le_mul_of_nonneg_left hm hC
    linarith
  have hs : ‖S.alpha j‖ ^ (2 * k) ≤
      ∑ i : Fin S.rank, ‖S.alpha i‖ ^ (2 * k) :=
    Finset.single_le_sum (fun i _ => pow_nonneg (norm_nonneg (S.alpha i)) _) (Finset.mem_univ j)
  unfold satakeRadialMoment at hb
  have hsum := (div_le_iff₀ hn).mp hb
  have hpow : ‖S.alpha j‖ ^ (2 * k) ≤
      ((S.rank : ℝ) * (1 + C)) * Real.exp (2 * (k : ℝ) * Real.log S.q * δ) := by
    calc
      ‖S.alpha j‖ ^ (2 * k) ≤ ∑ i : Fin S.rank, ‖S.alpha i‖ ^ (2 * k) := hs
      _ ≤ ((1 + C * H.actualNormalizedMoment k) *
          Real.exp (2 * (k : ℝ) * Real.log S.q * δ)) * (S.rank : ℝ) := hsum
      _ ≤ ((1 + C) * Real.exp (2 * (k : ℝ) * Real.log S.q * δ)) *
          (S.rank : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le) hn.le
      _ = ((S.rank : ℝ) * (1 + C)) *
          Real.exp (2 * (k : ℝ) * Real.log S.q * δ) := by ring
  have hlog := Real.log_le_log (pow_pos hr _) hpow
  rw [Real.log_pow, Real.log_mul (ne_of_gt hK) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp] at hlog
  push_cast at hlog
  have hweak : (k : ℝ) * (2 * (Real.log ‖S.alpha j‖ - Real.log S.q * δ)) ≤
      Real.log ((S.rank : ℝ) * (1 + C)) := by
    nlinarith only [hlog]
  exact (not_lt_of_ge hweak) hstrict

theorem HVR_SATAKE_QUANTITATIVE_DISPLACEMENT
    (H : HVRPositiveResolvent) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (T : HVRSatakeCofinalTransport H F S)
    (δ : ℝ) (hδ : GlobalDisplacementBound F δ) :
    ∀ v j, Real.log ‖(S v).alpha j‖ / Real.log (S v).q ≤ δ := by
  intro v j
  obtain ⟨C, hC, hc⟩ := T.transport v
  apply (div_le_iff₀ (Real.log_pos (S v).q_gt_one)).2
  simpa only [mul_comm] using
    SATAKE_LOG_RADIUS_BOUND_OF_HVR_COFINAL_TRANSPORT H (S v) δ C hC (hc δ hδ) j

theorem SATAKE_RAMANUJAN_OF_UNIT_PRODUCT_AND_UPPER_BOUND
    (S : SatakeDatum) (hU : CentralCharacterUnitary S)
    (h : ∀ j : Fin S.rank, ‖S.alpha j‖ ≤ 1) : SatakeRamanujan S := by
  classical
  intro j
  have hp : (∏ i ∈ (Finset.univ : Finset (Fin S.rank)).erase j,
      ‖S.alpha i‖) ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg (S.alpha i)) (fun i _ => h i)
  have he := Finset.mul_prod_erase (Finset.univ : Finset (Fin S.rank))
    (fun i => ‖S.alpha i‖) (Finset.mem_univ j)
  have hl : (1 : ℝ) ≤ ‖S.alpha j‖ := by
    calc
      1 = ∏ i : Fin S.rank, ‖S.alpha i‖ := hU.symm
      _ = ‖S.alpha j‖ *
          (∏ i ∈ (Finset.univ : Finset (Fin S.rank)).erase j, ‖S.alpha i‖) := he.symm
      _ ≤ ‖S.alpha j‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ‖S.alpha j‖ := mul_one _
  exact le_antisymm (h j) hl

theorem GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
    (H : HVRPositiveResolvent) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (T : HVRSatakeCofinalTransport H F S)
    (hU : ∀ v, CentralCharacterUnitary (S v))
    (hg : GRAND_RH_PLUS F) : RAMANUJAN_GL S := by
  have hb : GlobalDisplacementBound F 0 := by
    refine ⟨le_rfl, ?_⟩
    intro D ρ hρ
    simp [hg D ρ hρ]
  intro v
  apply SATAKE_RAMANUJAN_OF_UNIT_PRODUCT_AND_UPPER_BOUND (S v) (hU v)
  intro j
  have hd := HVR_SATAKE_QUANTITATIVE_DISPLACEMENT H F S T 0 hb v j
  have hlog := (div_le_iff₀ (Real.log_pos (S v).q_gt_one)).mp hd
  apply (Real.log_nonpos_iff (norm_nonneg ((S v).alpha j))).mp
  simpa using hlog

end LanglandsAssembly.PLSIAxiomatic
