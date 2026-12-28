import MMSMPhysical.TotalAction.Spine.Prelude

/-!
BX27–BX28. The compact parameter can be the reciprocal viscosity interval
[0, 1/ν₀], with action zero at the added point. The continuity input is
pointwise in the datum. The null sets may depend on the parameter.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MMSMPhysical.TotalAction.Consequences

set_option autoImplicit false
set_option maxHeartbeats 1600000

section Uniform

variable {A V : Type*} [MeasurableSpace A] [TopologicalSpace V] [SequentialSpace V]
variable (μ : Measure A) [IsFiniteMeasure μ] (J : V → A → ℝ≥0∞)

/-- Closed superlevel sets of the probability of a closed action threshold.
A countable union over a sequence suffices. No joint supremum over data is used. -/
theorem thresholdClosed
    (hm : ∀ x, Measurable (J x)) (hc : ∀ a, Continuous (fun x => J x a))
    (b ε : ℝ≥0∞) :
    IsClosed {x | ε ≤ μ {a | b ≤ J x a}} := by
  refine IsSeqClosed.isClosed ?_
  intro v x hv hx
  let E : ℕ → Set A := fun k => {a | b ≤ J (v k) a}
  let S : ℕ → Set A := fun n => ⋃ k, ⋃ (_ : n ≤ k), E k
  have hS : Antitone S := by
    intro n m hnm a ha
    obtain ⟨k, hmk, hak⟩ := Set.mem_iUnion₂.mp ha
    exact Set.mem_iUnion₂.mpr ⟨k, hnm.trans hmk, hak⟩
  have hs : ∀ n, NullMeasurableSet (S n) μ := by
    intro n
    have hme : MeasurableSet (S n) :=
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
        measurableSet_le measurable_const (hm (v k))
    exact hme.nullMeasurableSet
  have hsub : (⋂ n, S n) ⊆ {a | b ≤ J x a} := by
    intro a ha
    change b ≤ J x a
    by_contra! hlt
    have ht : Tendsto (fun n => J (v n) a) atTop (𝓝 (J x a)) :=
      ((hc a).tendsto x).comp hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hlt))
    obtain ⟨k, hNk, hak⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp ha N)
    exact (not_le_of_gt (hN k hNk)) hak
  change ε ≤ μ {a | b ≤ J x a}
  refine le_trans ?_ (measure_mono hsub)
  rw [hS.measure_iInter hs ⟨0, measure_ne_top μ _⟩]
  refine le_iInf fun n => le_trans (show ε ≤ μ (E n) from hv n) (measure_mono ?_)
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨n, le_rfl, ha⟩

/-- Continuity from above converts a null infinite-action section into a
strict finite threshold at any prescribed tolerance. -/
theorem smallThreshold
    (hm : ∀ x, Measurable (J x)) (hz : ∀ x, μ {a | J x a = ∞} = 0)
    (x : V) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, μ {a | (n : ℝ≥0∞) ≤ J x a} < ε := by
  let E : ℕ → Set A := fun n => {a | (n : ℝ≥0∞) ≤ J x a}
  have hE : Antitone E := by
    intro n m hnm a ha
    exact le_trans (Nat.cast_le.mpr hnm : (n : ℝ≥0∞) ≤ m) ha
  have hmE : ∀ n, NullMeasurableSet (E n) μ := by
    intro n
    have he : MeasurableSet (E n) := measurableSet_le measurable_const (hm x)
    exact he.nullMeasurableSet
  have hsub : (⋂ n, E n) ⊆ {a | J x a = ∞} := by
    intro a ha
    change J x a = ∞
    by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
    exact (not_le_of_gt hn) (Set.mem_iInter.mp ha n)
  by_contra! h
  apply (not_le_of_gt hε)
  calc
    ε ≤ ⨅ n, μ (E n) := le_iInf fun n => h n
    _ = μ (⋂ n, E n) := (hE.measure_iInter hmE ⟨0, measure_ne_top μ _⟩).symm
    _ ≤ μ {a | J x a = ∞} := measure_mono hsub
    _ = 0 := hz x

variable [CompactSpace V]

/-- A common threshold for the probabilities, obtained by compactness.
This is not a bound for the probability of a supremum of actions. -/
theorem commonThreshold
    (hm : ∀ x, Measurable (J x)) (hc : ∀ a, Continuous (fun x => J x a))
    (hz : ∀ x, μ {a | J x a = ∞} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ x, μ {a | (m : ℝ≥0∞) ≤ J x a} < ε := by
  let U : ℕ → Set V := fun n => {x | μ {a | (n : ℝ≥0∞) ≤ J x a} < ε}
  have ho : ∀ n, IsOpen (U n) := by
    intro n
    have heq : U n = {x | ε ≤ μ {a | (n : ℝ≥0∞) ≤ J x a}}ᶜ := by
      ext x
      change μ {a | (n : ℝ≥0∞) ≤ J x a} < ε ↔ ¬ ε ≤ μ {a | (n : ℝ≥0∞) ≤ J x a}
      exact not_le.symm
    rw [heq]
    exact (thresholdClosed μ J hm hc n ε).isOpen_compl
  have hu : (Set.univ : Set V) ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨n, hn⟩ := smallThreshold μ J hm hz x hε
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hmono : Monotone U := by
    intro n m hnm x hx
    change μ {a | (m : ℝ≥0∞) ≤ J x a} < ε
    refine lt_of_le_of_lt (measure_mono ?_) (show μ {a | (n : ℝ≥0∞) ≤ J x a} < ε from hx)
    intro a ha
    exact le_trans (Nat.cast_le.mpr hnm : (n : ℝ≥0∞) ≤ m) ha
  have hd : Directed (· ⊆ ·) U := by
    intro i j
    exact ⟨max i j, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U ho hu hd
  exact ⟨n, fun x => hn (Set.mem_univ x)⟩

/-- Equation (53) along any parameter family and diverging thresholds.
For positive viscosities use their reciprocal as the map into V. -/
theorem uniformWindowTails {I : Type*} (p : I → V)
    (hm : ∀ x, Measurable (J x)) (hc : ∀ a, Continuous (fun x => J x a))
    (hz : ∀ x, μ {a | J x a = ∞} = 0)
    (W : ℕ → I → A → ℝ≥0∞) (hw : ∀ n i a, W n i a ≤ J (p i) a)
    (b : ℕ → ℝ≥0∞) (hb : ∀ m : ℕ, ∀ᶠ n in atTop, (m : ℝ≥0∞) ≤ b n) :
    Tendsto (fun n => ⨆ i, μ {a | b n ≤ W n i a}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  obtain ⟨m, hm'⟩ := commonThreshold μ J hm hc hz hε
  filter_upwards [hb m] with n hn
  refine iSup_le fun i => le_trans (measure_mono ?_) (hm' (p i)).le
  intro a ha
  exact hn.trans (le_trans ha (hw n i a))

/-- The first line of (53). -/
theorem uniformTails
    (hm : ∀ x, Measurable (J x)) (hc : ∀ a, Continuous (fun x => J x a))
    (hz : ∀ x, μ {a | J x a = ∞} = 0) :
    Tendsto (fun n : ℕ => ⨆ x, μ {a | (n : ℝ≥0∞) ≤ J x a}) atTop (𝓝 0) := by
  refine uniformWindowTails μ J (fun x : V => x) hm hc hz (fun _ => J)
    (fun _ _ _ => le_rfl) (fun n => (n : ℝ≥0∞)) ?_
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Nat.cast_le.mpr hn

end Uniform

section Energy

/-- S_d(T,ν) in (42), with c=(d−2)/2 and g=(c−1)^(c−1). -/
def energyScale (c g T ν : ℝ) : ℝ := ν ^ 2 * (ν * T) ^ c / g

theorem scale_pos {c g T ν : ℝ} (hg : 0 < g) (ht : 0 < T) (hv : 0 < ν) :
    0 < energyScale c g T ν := by
  unfold energyScale
  positivity

theorem scale_mono {c g T l ν : ℝ} (hc : 0 ≤ c) (hg : 0 < g) (ht : 0 < T)
    (hl : 0 < l) (hv : l ≤ ν) :
    energyScale c g T l ≤ energyScale c g T ν := by
  unfold energyScale
  have hp := Real.rpow_le_rpow (mul_nonneg hl.le ht.le)
    (mul_le_mul_of_nonneg_right hv ht.le) hc
  have hn : 0 ≤ (l * T) ^ c := by positivity
  have hs : l ^ 2 ≤ ν ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self hl.le hv
  exact div_le_div_of_nonneg_right (mul_le_mul hs hp hn (sq_nonneg ν)) hg.le

/-- The two uses of the same low-energy set. The first gives entry and
the second controls the normalized remaining action from (49). -/
theorem lowEnergy {E S₀ S κ δ : ℝ} (he : 0 ≤ E) (hs : 0 < S₀)
    (hss : S₀ ≤ S) (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (h : E ≤ S₀ * min κ (Real.sqrt (2 * δ))) :
    E ≤ κ * S ∧ (E / S) ^ 2 / 2 ≤ δ := by
  have hs' : 0 < S := hs.trans_le hss
  constructor
  · calc
      E ≤ S₀ * κ := h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le)
      _ ≤ S * κ := mul_le_mul_of_nonneg_right hss hk
      _ = κ * S := mul_comm _ _
  · have hb : E / S ≤ Real.sqrt (2 * δ) := by
      apply (div_le_iff₀ hs').mpr
      calc
        E ≤ S₀ * Real.sqrt (2 * δ) :=
          h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le)
        _ ≤ S * Real.sqrt (2 * δ) :=
          mul_le_mul_of_nonneg_right hss (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * δ) * S := mul_comm _ _
    have hp : 0 ≤ E / S := div_nonneg he hs'.le
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * δ by positivity)
    have hsq' : (E / S) ^ 2 ≤ Real.sqrt (2 * δ) ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hp hb
    linarith

variable {A I : Type*} [MeasurableSpace A]

/-- Equation (54). The two analytic inputs are the initial Gaussian energy
tail and (49) on an active window after entry, written using S_d. -/
theorem lateProbability (μ : Measure A) [IsProbabilityMeasure μ]
    (E : A → ℝ) (ν : I → ℝ) (τ W J : I → A → ℝ≥0∞)
    {c g T ν₀ κ δ m : ℝ} (hc : 0 ≤ c) (hg : 0 < g) (ht : 0 < T)
    (hv : 0 < ν₀) (hν : ∀ i, ν₀ ≤ ν i) (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (he : ∀ a, 0 ≤ E a)
    (hgauss : ∀ r : ℝ, 0 ≤ r →
      μ {a | r < E a} ≤ ENNReal.ofReal (Real.exp (1 / 2 - r / (4 * m))))
    (hpost : ∀ i a, ENNReal.ofReal T < τ i a →
      E a ≤ κ * energyScale c g T (ν i) →
      J i a ≤ W i a + ENNReal.ofReal ((E a / energyScale c g T (ν i)) ^ 2 / 2)) :
    let B := energyScale c g T ν₀ * min κ (Real.sqrt (2 * δ))
    (⨆ i, μ {a | ENNReal.ofReal T < τ i a ∧ W i a + ENNReal.ofReal δ < J i a}) ≤
      min 1 (ENNReal.ofReal (Real.exp (1 / 2 - B / (4 * m)))) := by
  let B := energyScale c g T ν₀ * min κ (Real.sqrt (2 * δ))
  have hs : 0 < energyScale c g T ν₀ := scale_pos hg ht hv
  have hb : 0 ≤ B := mul_nonneg hs.le (le_min hk (Real.sqrt_nonneg _))
  refine iSup_le fun i => le_min (prob_le_one) (le_trans (measure_mono ?_) (hgauss B hb))
  intro a ha
  change B < E a
  by_contra! h
  obtain ⟨hentry, htail⟩ :=
    lowEnergy (he a) hs (scale_mono hc hg ht hv (hν i)) hk hd h
  exact (not_le_of_gt ha.2) ((hpost i a ha.1 hentry).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal htail)))

/-- Deterministic check (55). L is the initial L² norm, Y the observation
norm and Z the radius plus the norm of the catalogue centre. -/
theorem catalogueEntry {c g H l ν κ L Y Z : ℝ}
    (hc : 0 ≤ c) (hg : 0 < g) (ht : 0 < H) (hl : 0 < l) (hv : l < ν)
    (hk : 0 ≤ κ) (hL : 0 ≤ L) (hY : L ≤ Y) (hz : Y < Z)
    (hcert : g * Z ^ 2 < κ * l ^ 2 * (l * H) ^ c) :
    L ^ 2 < κ * energyScale c g H ν := by
  have hLZ : L ^ 2 ≤ Z ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self hL (hY.trans hz.le)
  have hZ : Z ^ 2 < κ * energyScale c g H l := by
    unfold energyScale
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hg).mpr
    rw [mul_comm (Z ^ 2), ← mul_assoc]
    exact hcert
  exact (hLZ.trans_lt hZ).trans_le
    (mul_le_mul_of_nonneg_left (scale_mono hc hg ht hl hv.le) hk)

/-- A sufficient integer horizon, chosen before approximating a single
trajectory. The linear comparison uses c ≥ 1 and lH ≥ 1. -/
theorem largeHorizon {c g l κ : ℝ} (hc : 1 ≤ c) (hg : 0 < g)
    (hl : 0 < l) (hk : 0 < κ) (R : ℝ) :
    ∃ H : ℕ, 0 < (H : ℝ) ∧ R ^ 2 < κ * energyScale c g H l := by
  let B := max 1 (R ^ 2 * g / (κ * l ^ 2))
  obtain ⟨H, hH⟩ := exists_nat_gt (B / l)
  have hm : B < l * (H : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hl).mp hH
  have hx : 1 ≤ l * (H : ℝ) := (le_max_left _ _).trans hm.le
  have hp : 0 < (H : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hl.le h]
  refine ⟨H, hp, ?_⟩
  have hpow : l * (H : ℝ) ≤ (l * (H : ℝ)) ^ c := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hc
  have hlt : R ^ 2 * g / (κ * l ^ 2) < (l * (H : ℝ)) ^ c :=
    (le_max_right _ _).trans_lt (hm.trans_le hpow)
  have ha := (div_lt_iff₀ (show 0 < κ * l ^ 2 by positivity)).mp hlt
  unfold energyScale
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hg).mpr
  rw [← mul_assoc, mul_comm (κ * l ^ 2)]
  exact ha

/-- Global coverage from finite-window residual approximation. The ball
family is preindexed before testing energy. Its union is then filtered
by the normalized form of (55). -/
theorem catalogueExact {X : Type*} (good : Set X) (ball : ℕ → Set X)
    (survives : ℕ → X → Prop) (H : ℕ → ℕ) (l Z : ℕ → ℝ) (ν L Y : X → ℝ)
    {c g κ : ℝ} (hc : 1 ≤ c) (hg : 0 < g) (hk : 0 < κ)
    (hv : ∀ x, 0 < ν x) (hL : ∀ x, 0 ≤ L x) (hY : ∀ x, L x ≤ Y x)
    (hrecord : ∀ j x, x ∈ ball j →
      0 < (H j : ℝ) ∧ 0 < l j ∧ l j < ν x ∧ Y x < Z j ∧ survives (H j) x)
    (hcontinue : ∀ n x, survives n x → L x ^ 2 < κ * energyScale c g n (ν x) → x ∈ good)
    (happrox : ∀ x ∈ good, ∀ n : ℕ, 0 < (n : ℝ) →
      ∃ j, x ∈ ball j ∧ H j = n ∧ ν x / 2 ≤ l j ∧ Z j ≤ Y x + 1) :
    (⋃ j, {x | x ∈ ball j ∧ Z j ^ 2 < κ * energyScale c g (H j) (l j)}) = good := by
  have hc' : 0 ≤ c := le_trans zero_le_one hc
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hx, hj⟩
    obtain ⟨ht, hl, hν, hz, hs⟩ := hrecord j x hx
    apply hcontinue (H j) x hs
    have hsq : L x ^ 2 ≤ Z j ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self (hL x) ((hY x).trans hz.le)
    exact (hsq.trans_lt hj).trans_le
      (mul_le_mul_of_nonneg_left (scale_mono hc' hg ht hl hν.le) hk.le)
  · intro hx
    have hp : 0 < ν x / 2 := half_pos (hv x)
    obtain ⟨n, hn, hbig⟩ := largeHorizon hc hg hp hk (Y x + 1)
    obtain ⟨j, hj, hjn, hl, hz⟩ := happrox x hx n hn
    obtain ⟨_, _, _, hy, _⟩ := hrecord j x hj
    have hZ : 0 ≤ Z j := (hL x).trans ((hY x).trans hy.le)
    have hsq : Z j ^ 2 ≤ (Y x + 1) ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hZ hz
    refine ⟨j, hj, ?_⟩
    rw [hjn]
    exact (hsq.trans_lt hbig).trans_le
      (mul_le_mul_of_nonneg_left (scale_mono hc' hg hn hp hl) hk.le)

end Energy

end MMSMPhysical.TotalAction.Consequences

end
