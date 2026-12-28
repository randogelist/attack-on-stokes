import Ramanujanse.T3Liouville.Restart.main
import Ramanujanse.T3Liouville.SCBEscape.main
import Ramanujanse.T3Liouville.Converse.Spine.Bound

/-! The infimum of strict drift losses need not be a strict loss.
Adapted from the fixed-cutoff argument in SCBAnalyticalWitness. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open AttackOnStokes.XRegular

namespace T3Liouville.Converse

/-- A strict loss of the required lower bound on minus the derivative. -/
def losses (d : ℝ → ℝ) (γ : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ t < 1 / γ ∧ -γ < d t}

def lossTime (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (r γ : ℝ) (n : ℕ) : ℝ :=
  sInf (losses (canonicalDrift ν hν a r n) γ)

/-- The infimum need not itself be a strict loss. -/
def lossHeight (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (r γ : ℝ) (n : ℕ) : ℝ :=
  canonicalEnstrophy ν hν a n (lossTime ν hν a r γ n)

section Fixed

variable (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
  (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ)

include hr hγ in
theorem loss_nonempty (n : ℕ) :
    (losses (canonicalDrift ν hν a r n) γ).Nonempty := by
  by_contra hempty
  have ht : 0 < (1 : ℝ) / γ := div_pos zero_lt_one hγ
  have hbudget : canonicalReciprocal ν hν a r n 0 ≤ γ * (1 / γ) := by
    have hmul : γ * (1 / γ) = 1 := by field_simp [ne_of_gt hγ]
    rw [hmul]
    exact (canonical_reciprocal_bounds ν hν a r hr n 0 le_rfl).2
  refine positive_terminal_contradiction
    (canonicalReciprocal ν hν a r n) (canonicalDrift ν hν a r n)
    (1 / γ) γ ht (canonical_reciprocal_continuousOn_Icc ν hν a r hr n _)
    (fun t h => canonical_reciprocal_hasDerivAt ν hν a r hr n t h.1)
    ?_ hbudget (canonical_reciprocal_bounds ν hν a r hr n _ ht.le).1
  intro t h
  exact le_of_not_gt (fun hbad => hempty ⟨t, h.1.le, h.2, hbad⟩)

include hr hγ in
theorem loss_window (n : ℕ) :
    0 ≤ lossTime ν hν a r γ n ∧ lossTime ν hν a r γ n < 1 / γ ∧
    ∀ s ∈ Icc (0 : ℝ) (lossTime ν hν a r γ n),
      canonicalEnstrophy ν hν a n s ≤ lossHeight ν hν a r γ n := by
  let e := canonicalEnstrophy ν hν a n
  let q := canonicalReciprocal ν hν a r n
  let d := canonicalDrift ν hν a r n
  let D := losses d γ
  let b := sInf D
  have hD : D.Nonempty := loss_nonempty ν hν a r γ hr hγ n
  have hlow : BddBelow D := ⟨0, fun _ h => h.1⟩
  have hb : 0 ≤ b := le_csInf hD (fun _ h => h.1)
  have hbefore : ∀ t : ℝ, 0 ≤ t → t < b → d t ≤ -γ := by
    intro t ht htb
    obtain ⟨z, hz⟩ := hD
    have hbT : b < 1 / γ := (csInf_le hlow hz).trans_lt hz.2.1
    exact le_of_not_gt fun h =>
      (not_le_of_gt htb) (csInf_le hlow (show t ∈ D from ⟨ht, htb.trans hbT, h⟩))
  obtain ⟨z, hz⟩ := hD
  refine ⟨hb, (csInf_le hlow hz).trans_lt hz.2.1, ?_⟩
  have hmax : ∀ s : ℝ, 0 ≤ s → s ≤ b → e s ≤ e b := by
    intro s hs hsb
    rcases hsb.eq_or_lt with heq | hlt
    · exact le_of_eq (congrArg e heq)
    have hc : ContinuousOn q (Icc s b) :=
      (canonical_reciprocal_continuousOn_Ici ν hν a r hr n).mono
        (fun _ h => hs.trans h.1)
    have hd : ∀ t ∈ Ioo s b, HasDerivAt q (d t) t := fun t h =>
      canonical_reciprocal_hasDerivAt ν hν a r hr n t (hs.trans_lt h.1)
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope q d hlt hc hd
    have hneg : d z ≤ 0 :=
      (hbefore z (hs.trans hz.1.le) hz.2).trans (neg_nonpos.mpr hγ.le)
    rw [hslope] at hneg
    have hdiff := (div_le_iff₀ (sub_pos.mpr hlt)).mp hneg
    rw [zero_mul] at hdiff
    have hq : q b ≤ q s := sub_nonpos.mp hdiff
    apply le_of_not_gt
    intro hltE
    have hpos : 0 < 1 + e b / r :=
      reciprocal_denominator_pos r hr (n + 1) ((canonicalFamily ν hν a n).coeff b)
    have hltDen : 1 + e b / r < 1 + e s / r := by
      linarith [div_lt_div_of_pos_right hltE hr]
    have hrev := one_div_lt_one_div_of_lt hpos hltDen
    simp only [one_div] at hrev
    apply (not_lt_of_ge hq)
    change (1 + e s / r)⁻¹ < (1 + e b / r)⁻¹
    exact hrev
  exact fun s hs => hmax s hs.1 hs.2

include hr hγ in
theorem guard_iff (n : ℕ) (R : ℝ) :
    (∀ t : ℝ, PreHit (canonicalEnstrophy ν hν a n) R (1 / γ) t →
      canonicalDrift ν hν a r n t ≤ -γ) ↔ R ≤ lossHeight ν hν a r γ n := by
  let e := canonicalEnstrophy ν hν a n
  let d := canonicalDrift ν hν a r n
  let D := losses d γ
  let b := sInf D
  have hlow : BddBelow D := ⟨0, fun _ h => h.1⟩
  have hb : 0 ≤ b := (loss_window ν hν a r γ hr hγ n).1
  have hD : D.Nonempty := loss_nonempty ν hν a r γ hr hγ n
  change (∀ t : ℝ, PreHit e R (1 / γ) t → d t ≤ -γ) ↔ R ≤ e b
  constructor
  · intro hguard
    have hmax : ∀ s : ℝ, 0 ≤ s → s ≤ b → e s ≤ e b :=
      fun s hs hsb => (loss_window ν hν a r γ hr hγ n).2.2 s ⟨hs, hsb⟩
    apply le_of_not_gt
    intro hsmall
    have hc : ContinuousWithinAt e (Ici 0) b :=
      (((canonicalFamily ν hν a n).coefficientEnstrophy_identity hb).div_const 2).continuousWithinAt
    obtain ⟨δ, hδ, hnear⟩ :=
      Metric.continuousWithinAt_iff.mp hc (R - e b) (sub_pos.mpr hsmall)
    have hfar : b + δ ≤ b := by
      apply le_csInf hD
      intro t ht
      apply le_of_not_gt
      intro htδ
      refine (not_lt_of_ge (hguard t ⟨ht.1, ht.2.1, ?_⟩)) ht.2.2
      intro s hs hst
      rcases le_or_gt s b with hsb | hsb
      · exact (hmax s hs hsb).trans_lt hsmall
      have hd : dist s b < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsb.le)]
        linarith
      have hdist : dist (e s) (e b) < R - e b :=
        hnear (show s ∈ Ici (0 : ℝ) from hs) hd
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2]
    exact (not_le_of_gt (lt_add_of_pos_right b hδ)) hfar
  · intro hR t ht
    apply le_of_not_gt
    intro hbad
    have htb : t ∈ D := ⟨ht.1, ht.2.1, hbad⟩
    exact (not_lt_of_ge hR) (ht.2.2 b hb (csInf_le hlow htb))

include hr hγ in
theorem stopped_iff :
    (∃ R : ℕ → ℝ, StoppedForDatum ν hν a r γ R) ↔
      Tendsto (lossHeight ν hν a r γ) atTop atTop := by
  let H := lossHeight ν hν a r γ
  constructor
  · rintro ⟨R, _, _, _, hlim, n₀, hg⟩
    apply tendsto_atTop.2
    intro c
    filter_upwards [hlim.eventually (eventually_ge_atTop c), eventually_ge_atTop n₀]
      with n hc hn
    exact hc.trans ((guard_iff ν hν a r γ hr hγ n (R n)).mp (hg n hn))
  · intro hlim
    let R : ℕ → ℝ := fun n => max 1 (H n)
    have hR : Tendsto R atTop atTop := by
      apply tendsto_atTop.2
      intro c
      filter_upwards [hlim.eventually (eventually_ge_atTop c)] with n hn
      exact hn.trans (le_max_right _ _)
    obtain ⟨n₀, h₀⟩ := eventually_atTop.1 (hlim.eventually (eventually_ge_atTop (1 : ℝ)))
    refine ⟨R, hr, hγ, fun n => zero_lt_one.trans_le (le_max_left _ _), hR, n₀, ?_⟩
    intro n hn
    exact (guard_iff ν hν a r γ hr hγ n (R n)).mpr (max_le (h₀ n hn) le_rfl)

include hr hγ in
theorem loss_payment_iff :
    Tendsto (fun n => paid ν hν a n (lossTime ν hν a r γ n)) atTop atTop ↔
      Tendsto (lossHeight ν hν a r γ) atTop atTop := by
  constructor
  · intro hp
    obtain ⟨R, _, hR⟩ := initial_ball ν hν a
    apply tendsto_atTop.mpr
    intro C
    let B := max (2 * C) 0 * R ^ 2 / (2 * ν ^ 4)
    filter_upwards [hp.eventually (eventually_gt_atTop B)] with n hn
    have hw := loss_window ν hν a r γ hr hγ n
    apply le_of_not_gt
    intro hbad
    apply (not_le_of_gt hn)
    apply R89.initial_cost ν hν a n (B := 2 * C) (R := R) hw.1 (hR n)
    intro s hs
    have hu := (hw.2.2 s hs).trans hbad.le
    change canonicalD ν hν a n s / 2 ≤ C at hu
    linarith only [hu]
  · intro he
    apply tendsto_atTop.mpr
    intro C
    obtain ⟨M, hM⟩ := payment_forces_bound ν hν a C
    filter_upwards [he.eventually (eventually_gt_atTop (M / 2))] with n hn
    apply le_of_not_gt
    intro hbad
    have hu := hM n _ (loss_window ν hν a r γ hr hγ n).1 hbad.le
    apply not_le_of_gt hn
    exact div_le_div_of_nonneg_right hu (by norm_num : (0 : ℝ) ≤ 2)

include hr hγ in
theorem stopped_iff_loss_payment :
    (∃ R : ℕ → ℝ, StoppedForDatum ν hν a r γ R) ↔
      Tendsto (fun n => paid ν hν a n (lossTime ν hν a r γ n)) atTop atTop :=
  (stopped_iff ν hν a r γ hr hγ).trans (loss_payment_iff ν hν a r γ hr hγ).symm

end Fixed

end T3Liouville.Converse
end
