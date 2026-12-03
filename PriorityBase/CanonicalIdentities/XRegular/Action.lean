import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Dimension-free action comparison. Adapted from ModifiedNSE.Integrated
(budgetLimit_lt_top_iff_before_of_bounds), at the integrand level with
arbitrary finite affine constants. No physical domain is assumed here.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace AttackOnStokes.XRegular
noncomputable section

def action (q : ℕ → ℝ → ℝ≥0∞) (H : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) H, q N t

def actionLimit (q : ℕ → ℝ → ℝ≥0∞) (H : ℝ) : ℝ≥0∞ :=
  atTop.liminf (action q H)

variable {q : ℕ → ℝ → ℝ≥0∞} {a : ℝ → ℝ≥0∞} {τ A C : ℝ≥0∞}

/-- The lower comparison is only pointwise eventual. No uniform rate is required. -/
theorem actionLimit_lt_top_iff_before_of_affine
    (hA : A < ⊤) (hC : C < ⊤)
    (upper : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
      ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ N : ℕ in atTop,
        ∀ t ∈ Icc (0 : ℝ) H, q N t ≤ B)
    (lower : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
      ∀ᶠ N : ℕ in atTop, a t ≤ A * q N t + C)
    (hmeas : ∀ N : ℕ, AEMeasurable (q N)
      (volume.restrict (Ico (0 : ℝ) τ.toReal)))
    (terminal : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, a t) = ⊤)
    (H : ℝ) (hH : 0 ≤ H) :
    actionLimit q H < ⊤ ↔ ENNReal.ofReal H < τ := by
  constructor
  · intro hlim
    by_contra hlate
    have hτH : τ ≤ ENNReal.ofReal H := le_of_not_gt hlate
    have hτ : τ < ⊤ := hτH.trans_lt ENNReal.ofReal_lt_top
    let s := Ico (0 : ℝ) τ.toReal
    have hsub : s ⊆ Icc 0 H :=
      fun _ ht => ⟨ht.1, ht.2.le.trans (ENNReal.toReal_le_of_le_ofReal hH hτH)⟩
    let f : ℕ → ℝ → ℝ≥0∞ := fun N t => A * q N t + C
    have hfatou := lintegral_liminf_le' (μ := volume.restrict s)
      (u := (atTop : Filter ℕ)) (f := f)
      (fun N => ((hmeas N).const_mul A).add_const C)
    have hpoint : (∫⁻ t in s, a t) ≤ ∫⁻ t in s, atTop.liminf (fun N => f N t) := by
      apply setLIntegral_mono' measurableSet_Ico
      intro t ht
      apply le_liminf_of_le (by isBoundedDefault)
      exact lower t ht.1 ((ENNReal.ofReal_lt_iff_lt_toReal ht.1 hτ.ne).mpr ht.2)
    obtain ⟨B, hB, hBfinite⟩ := exists_between hlim
    have hsmall : ∃ᶠ N : ℕ in atTop, action q H N < B :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hB
    have hmajor : ∃ᶠ N : ℕ in atTop, (∫⁻ t in s, f N t) ≤ A * B + C * volume s := by
      apply hsmall.mono
      intro N hN
      have hshort : (∫⁻ t in s, q N t) ≤ B :=
        (lintegral_mono_set hsub).trans hN.le
      change (∫⁻ t in s, A * q N t + C) ≤ _
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ (hmeas N),
        setLIntegral_const]
      exact add_le_add (mul_le_mul' le_rfl hshort) le_rfl
    have hvol : volume s < ⊤ := measure_Ico_lt_top
    have hfinite : A * B + C * volume s < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hA hBfinite, ENNReal.mul_lt_top hC hvol⟩
    exact ((hpoint.trans (hfatou.trans (liminf_le_of_frequently_le' hmajor))).trans_lt hfinite).ne
      (terminal hτ)
  · intro hbefore
    obtain ⟨B, hB, hupper⟩ := upper H hH hbefore
    have hu : ∀ᶠ N : ℕ in atTop, action q H N ≤ B * volume (Icc (0 : ℝ) H) := by
      filter_upwards [hupper] with N hN
      calc
        action q H N ≤ ∫⁻ _t in Icc (0 : ℝ) H, B :=
          setLIntegral_mono measurable_const hN
        _ = _ := setLIntegral_const _ _
    exact (liminf_le_of_frequently_le' hu.frequently).trans_lt
      (ENNReal.mul_lt_top hB measure_Icc_lt_top)

/-- Integer windows suffice; the test includes the endpoint on the divergent side. -/
theorem all_windows_iff_top
    (test : ∀ H : ℝ, 0 ≤ H → (actionLimit q H < ⊤ ↔ ENNReal.ofReal H < τ)) :
    (∀ n : ℕ, actionLimit q ((n : ℝ) + 1) < ⊤) ↔ τ = ⊤ := by
  constructor
  · intro hall
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt τ.toReal
    have hb := (test ((n : ℝ) + 1) (by positivity)).mp (hall n)
    have hle : τ ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal ((n : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    exact (not_lt_of_ge hle) hb
  · intro htop n
    apply (test ((n : ℝ) + 1) (by positivity)).mpr
    rw [htop]
    exact ENNReal.ofReal_lt_top

/-- Per-datum inputs for any dimension and domain with a maximal lifetime.
The density may already include viscosity and Fourier normalization. -/
structure ActionComparison (q : ℕ → ℝ → ℝ≥0∞) (a : ℝ → ℝ≥0∞)
    (τ A C : ℝ≥0∞) : Prop where
  factor_finite : A < ⊤
  offset_finite : C < ⊤
  upper : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) H, q N t ≤ B
  lower : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
    ∀ᶠ N : ℕ in atTop, a t ≤ A * q N t + C
  measurable_cutoff : ∀ N : ℕ, AEMeasurable (q N) (volume.restrict (Ico (0 : ℝ) τ.toReal))
  terminal : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, a t) = ⊤

/-- Shared finite-horizon interface for domain-specific comparison records. -/
theorem ActionComparison.before (h : ActionComparison q a τ A C)
    (H : ℝ) (hH : 0 ≤ H) :
    actionLimit q H < ⊤ ↔ ENNReal.ofReal H < τ :=
  actionLimit_lt_top_iff_before_of_affine
    h.factor_finite h.offset_finite h.upper h.lower h.measurable_cutoff h.terminal H hH

/-- At the endpoint and beyond, every sufficiently large index exceeds each
finite budget. Merely having a subsequence with unbounded action is weaker. -/
theorem ActionComparison.escape (h : ActionComparison q a τ A C)
    (H : ℝ) (hH : 0 ≤ H) (hlate : τ ≤ ENNReal.ofReal H)
    (K : ℝ≥0∞) (hK : K < ⊤) :
    ∀ᶠ N : ℕ in atTop, K < action q H N := by
  classical
  apply Classical.byContradiction
  intro hno
  have hsmall : ∃ᶠ N : ℕ in atTop, action q H N ≤ K := by
    intro hlarge
    apply hno
    filter_upwards [hlarge] with N hN
    exact lt_of_not_ge hN
  have hfin : actionLimit q H < ⊤ :=
    (liminf_le_of_frequently_le' hsmall).trans_lt hK
  exact (not_lt_of_ge hlate) ((h.before H hH).mp hfin)

/-- Two approximation schemes for the same lifetime agree on finiteness.
They need not have the same integrands, constants or finite action values. -/
theorem ActionComparison.same_window
    {q' : ℕ → ℝ → ℝ≥0∞} {a' : ℝ → ℝ≥0∞} {A' C' : ℝ≥0∞}
    (h : ActionComparison q a τ A C) (h' : ActionComparison q' a' τ A' C')
    (H : ℝ) (hH : 0 ≤ H) :
    actionLimit q H < ⊤ ↔ actionLimit q' H < ⊤ :=
  (h.before H hH).trans (h'.before H hH).symm

/-- Any nonnegative cofinal family of times works, with no ordering on its index. -/
theorem ActionComparison.cofinal_windows {ι : Type*}
    (h : ActionComparison q a τ A C) (H : ι → ℝ)
    (hpos : ∀ i, 0 ≤ H i) (hcof : ∀ T : ℝ, 0 ≤ T → ∃ i, T ≤ H i) :
    (∀ i, actionLimit q (H i) < ⊤) ↔ τ = ⊤ := by
  constructor
  · intro hall
    by_contra hne
    obtain ⟨i, hi⟩ := hcof τ.toReal ENNReal.toReal_nonneg
    have hle : τ ≤ ENNReal.ofReal (H i) := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal (H i) := ENNReal.ofReal_le_ofReal hi
    exact (not_lt_of_ge hle) ((h.before (H i) (hpos i)).mp (hall i))
  · intro htop i
    apply (h.before (H i) (hpos i)).mpr
    rw [htop]
    exact ENNReal.ofReal_lt_top

/-- One window suffices only with a strict continuation-to-global theorem. -/
theorem ActionComparison.single_window (h : ActionComparison q a τ A C)
    (H : ℝ) (hH : 0 ≤ H) (restart : ENNReal.ofReal H < τ → τ = ⊤) :
    actionLimit q H < ⊤ ↔ τ = ⊤ := by
  constructor
  · intro hf
    exact restart ((h.before H hH).mp hf)
  · intro htop
    apply (h.before H hH).mpr
    rw [htop]
    exact ENNReal.ofReal_lt_top

/-- The physics and geometry enter only through the comparison and lifetime facts. -/
theorem DOMAIN_X_EQ_REGULAR_OF_COMPARISON {Data : Type*}
    (density : Data → ℕ → ℝ → ℝ≥0∞) (regular : Data → Prop)
    (inputs : ∀ x : Data, ∃ (b : ℝ → ℝ≥0∞) (life factor offset : ℝ≥0∞),
      ActionComparison (density x) b life factor offset ∧ (regular x ↔ life = ⊤)) :
    {x : Data | ∀ n : ℕ, actionLimit (density x) ((n : ℝ) + 1) < ⊤} =
      {x : Data | regular x} := by
  apply Set.ext
  intro x
  obtain ⟨b, life, factor, offset, h, hreg⟩ := inputs x
  exact (all_windows_iff_top h.before).trans hreg.symm

end
end AttackOnStokes.XRegular
