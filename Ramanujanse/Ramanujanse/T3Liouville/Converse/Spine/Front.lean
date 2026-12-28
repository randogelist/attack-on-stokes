import Ramanujanse.Spine.AN02Calibration
import MethbokeAddon.WeakFouriermanB.MaximalFrontRestriction
import Ramanujanse.T3Liouville.Converse.Spine.Clocks
import Ramanujanse.T3Liouville.Converse.Spine.Occupation

/-! The omission test is attached to the physical front at unit viscosity.
Calibration permits a fresh cutoff on each compact prefix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter SingularClosure Ramanujanse
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open QuasiFeffermanB AttackOnStokes.XRegular
open scoped ENNReal Topology

namespace T3Liouville.Converse

def FiniteFront (ν : ℝ) : Prop :=
  ∃ (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ),
    0 < T ∧ MaximalClassicalFront ν a.val u p (ENNReal.ofReal T)

theorem not_cx_iff_finite {ν : ℝ} (hν : 0 < ν) :
    ¬ CX_LIOUVILLE ν ↔ FiniteFront ν := by
  rw [CX_LIOUVILLE_IFF_NSE_B_NATIVE hν]
  constructor
  · intro hn
    by_contra hnone
    apply hn
    intro x hx
    obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν x hx
    apply (regular3_iff_lifetime_top ν hν x u p τ F).mpr
    by_contra hfin
    refine hnone ⟨⟨x, hx⟩, u, p, τ.toReal, ENNReal.toReal_pos F.lifetime_pos.ne' hfin, ?_⟩
    rw [ENNReal.ofReal_toReal hfin]
    exact F
  · rintro ⟨a, u, p, T, _, F⟩ hreg
    have ht := (regular3_iff_lifetime_top ν hν a.val u p (ENNReal.ofReal T) F).mp
      (hreg a.val a.property)
    exact ENNReal.ofReal_lt_top.ne ht

def physicalG (u : Velocity) (t : ℝ) : ℝ := 1 + physicalHalfEnstrophy (u t)
def physicalF (u : Velocity) (t : ℝ) : ℝ := normalizedPhysicalProduction (u t)

private theorem continuous_halfopen {f : ℝ → ℝ} {T : ℝ}
    (h : ∀ b : ℝ, b < T → ContinuousOn f (Icc 0 b)) :
    ContinuousOn f (Ico 0 T) := by
  intro t ht
  obtain ⟨b, hb, hbT⟩ := exists_between ht.2
  apply (h b hbT t ⟨ht.1, hb.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with y hy hyb
  exact ⟨hy.1, (show y < b from hyb).le⟩

private theorem prefix_budget (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ)
    (HF : InitialClassicalFront 1 T a.val u p) :
    ∃ B : ℝ, ∀ t ∈ Ico (0 : ℝ) T, ∃ J : ℝ → ℝ,
      ContinuousOn J (Icc 0 t) ∧
      (∀ s ∈ Ioc (0 : ℝ) t, ∃ d : ℝ, HasDerivAt J d s ∧ physicalG u s ≤ d) ∧
      ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ J s ∧ J s ≤ B := by
  obtain ⟨R, _, hi⟩ := initial_ball 1 unitViscosity_pos a
  refine ⟨2 * T + R ^ 2 / 4, ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := SMOOTH_SLAB_CALIBRATION a T u p HF t ht.1 ht.2 1 1
    zero_lt_one zero_lt_one
  let z := canonicalFamily 1 unitViscosity_pos a n
  let E : ℝ → ℝ := fun s => coefficientEnergy (n+1) (z.coeff s)
  let J : ℝ → ℝ := fun s => 2 * s + (E 0 - E s) / 4
  have hc : ContinuousOn E (Ici 0) := z.coefficientEnergy_continuousOn
  have hinit : E 0 ≤ R ^ 2 :=
    (coefficientEnergy_le_dissipation (n+1) (z.coeff 0)).trans (hi n)
  refine ⟨J, ?_, ?_, ?_⟩
  · have hce : ContinuousOn E (Icc 0 t) := hc.mono (fun _ hs => hs.1)
    exact (continuousOn_const.mul continuousOn_id).add
      ((continuousOn_const.sub hce).div_const 4)
  · intro s hs
    have he : HasDerivAt E (-2 * 1 * coefficientDissipation (n+1) (z.coeff s)) s :=
      (z.coefficientEnergy_identity hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    refine ⟨_, ((hasDerivAt_id' s).const_mul (2 : ℝ)).add
      ((he.const_sub (E 0)).div_const 4), ?_⟩
    have hnear := (hn n le_rfl s ⟨hs.1.le, hs.2⟩).1
    change |coefficientDissipation (n+1) (z.coeff s) / 2 -
      physicalHalfEnstrophy (u s)| < 1 at hnear
    unfold physicalG
    linarith only [(abs_lt.mp hnear).1]
  · intro s hs
    have he : E s ≤ E 0 := z.coefficientEnergy_le_initial zero_le_one hs.1
    have h0 : 0 ≤ E s := coefficientEnergy_nonneg _ _
    dsimp only [J]
    constructor
    · linarith only [hs.1, he]
    · linarith only [hs.2, ht.2, h0, hinit]

theorem record_core (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ) (hT : 0 < T)
    (H : MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T)) :
    RecordCore T (physicalG u) (physicalF u) := by
  have HF := maximal_classical_front_restrict_le 1 T a.val u p (ENNReal.ofReal T) H hT le_rfl
  have hg : ∀ t : ℝ, 1 ≤ physicalG u t :=
    fun t => le_add_of_nonneg_right (physicalHalfEnstrophy_nonneg _)
  have hc : ContinuousOn (physicalG u) (Ico 0 T) := by
    apply continuous_halfopen
    intro b hb
    exact continuousOn_const.add
      ((initial_physicalDissipation_continuousOn_Icc u T HF.velocity_smooth b hb).div_const 2)
  refine ⟨hT, fun t _ => hg t, hc, ?_, ?_, ?_, prefix_budget a u p T HF⟩
  · have hr : ContinuousOn (fun s => physicalEnstrophyRate 1 (u s)) (Ico 0 T) :=
      continuous_halfopen (initial_physicalEnstrophyRate_continuousOn_Icc 1 u T HF.velocity_smooth)
    have hne : ∀ s ∈ Ico (0 : ℝ) T, physicalG u s ^ 2 ≠ 0 :=
      fun s _ => (pow_pos (zero_lt_one.trans_le (hg s)) 2).ne'
    have hform : physicalF u =
        (fun s => (physicalEnstrophyRate 1 (u s) / 2) / (physicalG u s) ^ 2) := by
      funext s
      unfold physicalF normalizedPhysicalProduction scaledPhysicalProduction physicalG
      rw [one_mul]
    rw [hform]
    exact (hr.div_const 2).div (hc.pow 2) hne
  · intro t ht
    have hne : (1 + physicalHalfEnstrophy (u t)) ^ 2 ≠ 0 :=
      (pow_pos (zero_lt_one.trans_le (hg t)) 2).ne'
    unfold physicalF normalizedPhysicalProduction scaledPhysicalProduction physicalG
    rw [one_mul, div_mul_cancel₀ _ hne]
    exact (PHYSICAL_HALF_ENSTROPHY_HAS_DERIV a T u p HF t ht).const_add (1 : ℝ)
  · intro M
    obtain ⟨t, ht, hm⟩ := FINITE_MAXIMAL_TAIL_ENSTROPHY_UNBOUNDED a u p T H 0
      ⟨le_rfl, hT⟩ M
    exact ⟨t, ht, hm.trans_le (le_add_of_nonneg_left zero_le_one)⟩

def Omission : Prop :=
  ∃ (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ), 0 < T ∧
    MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T) ∧
    MissingValue T (physicalG u) (physicalF u)

theorem scb_iff_omission : StoppedCommutatorBound 1 ↔ Omission := by
  rw [← TERMINAL_RATE_IFF_UNIT_STOPPED SMOOTH_SLAB_CALIBRATION]
  constructor
  · rintro ⟨δ, hδ, a, u, p, T, hT, H, s, hs, htail⟩
    exact ⟨a, u, p, T, hT, H, (positiveTail_iff_missing (record_core a u p T hT H)).mp
      ⟨δ, hδ, s, hs, htail⟩⟩
  · rintro ⟨a, u, p, T, hT, H, hmiss⟩
    obtain ⟨δ, hδ, s, hs, htail⟩ :=
      (positiveTail_iff_missing (record_core a u p T hT H)).mpr hmiss
    exact ⟨δ, hδ, a, u, p, T, hT, H, s, hs, htail⟩

/-- Only the occupation route requires the extra regularity in RecordProfile. -/
theorem scb_of_record_cost (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ)
    (hT : 0 < T) (H : MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T))
    (P : RecordProfile T (physicalG u) (physicalF u))
    (hcost : ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, ∀ b ∈ Ico (0 : ℝ) T,
      prefixCost (occupationDensity (physicalG u) (physicalF u) δ) b ≤ B) :
    StoppedCommutatorBound 1 := by
  apply scb_iff_omission.mpr
  exact ⟨a, u, p, T, hT, H, (positiveTail_iff_missing P.toRecordCore).mp
    ((positiveTail_iff_bounded_cost P).mpr hcost)⟩

end T3Liouville.Converse
end
