import XRegular

/-!
# The supremum of the periodic Galerkin actions

For smooth data each spherical cutoff has finite action on every compact
time interval. The eventual uniform bound from the classical front therefore
bounds the whole family strictly before the maximal lifetime. At and after
a finite lifetime the existing escape theorem forces its supremum to infinity.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SingularClosure QuasiFeffermanB
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped ENNReal

namespace AttackOnStokes.XRegular
noncomputable section

/-- An individual spherical cutoff has finite action even when the time window
reaches the maximal lifetime of the untruncated problem. -/
theorem T3_CUTOFF_ACTION_LT_TOP (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (H : ℝ) (hH : 0 ≤ H) (n : ℕ) :
    action (torusDensity ν hν a) H n < ⊤ := by
  let f : ℝ → ℝ := fun t => canonicalD ν hν a n t ^ 2 / ν ^ 3
  have hc : ContinuousOn f (Icc 0 H) :=
    (((canonicalD_continuousOn ν hν a n).pow 2).div_const _).mono (fun _ ht => ht.1)
  obtain ⟨b, _, hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hH) hc
  calc
    action (torusDensity ν hν a) H n ≤ ∫⁻ _ in Icc (0 : ℝ) H, ENNReal.ofReal (f b) :=
      setLIntegral_mono measurable_const (fun t ht => ENNReal.ofReal_le_ofReal (hb ht))
    _ = _ := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

/-- The supremum of the cutoff actions detects the exact maximal lifetime,
including the endpoint. -/
theorem T3_SUP_ACTION_LT_TOP_IFF_BEFORE (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a.val u p τ) (H : ℝ) (hH : 0 ≤ H) :
    (⨆ n, action (torusDensity ν hν a) H n) < ⊤ ↔ ENNReal.ofReal H < τ := by
  let J := action (torusDensity ν hν a) H
  constructor
  · intro h
    apply (T3_ACTION_FINITE_IFF_BEFORE ν hν a u p τ F H hH).mp
    have hu : ∀ᶠ n : ℕ in atTop, J n ≤ ⨆ m, J m :=
      Eventually.of_forall (fun n => le_iSup J n)
    exact (liminf_le_of_frequently_le' hu.frequently).trans_lt h
  · intro hbefore
    obtain ⟨B, hB, htail⟩ := (T3_ACTION_COMPARISON ν hν a u p τ F).upper H hH hbefore
    obtain ⟨N, hN⟩ := eventually_atTop.1 htail
    have hprefix (m : ℕ) : ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ n < m, J n ≤ K := by
      induction m with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ m ih =>
        obtain ⟨K, hK, hkm⟩ := ih
        refine ⟨max K (J m), max_lt hK (T3_CUTOFF_ACTION_LT_TOP ν hν a H hH m), ?_⟩
        intro n hn
        rcases Nat.lt_succ_iff.mp hn |>.lt_or_eq with hlt | rfl
        · exact (hkm n hlt).trans (le_max_left _ _)
        · exact le_max_right _ _
    obtain ⟨K, hK, hKN⟩ := hprefix N
    let C := B * volume (Icc (0 : ℝ) H)
    have hC : C < ⊤ := ENNReal.mul_lt_top hB measure_Icc_lt_top
    refine lt_of_le_of_lt (iSup_le (fun n => ?_)) (max_lt hK hC)
    rcases lt_or_ge n N with hn | hn
    · exact (hKN n hn).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right K C)
      calc
        J n ≤ ∫⁻ _ in Icc (0 : ℝ) H, B := setLIntegral_mono measurable_const (hN n hn)
        _ = C := setLIntegral_const _ _

/-- SM-T02 on the datum-dependent periodic restart window. -/
theorem T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    Regular3 ν a.val ↔ (⨆ n, action (torusDensity ν hν a) (torusQFBWindow ν a) n) < ⊤ := by
  obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  have hQ : 0 ≤ torusQFBWindow ν a :=
    QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative a.val) hν
  exact (T3_QFB_ACTION_IFF_REGULAR ν hν a).symm.trans
    ((T3_ACTION_FINITE_IFF_BEFORE ν hν a u p τ F _ hQ).trans
      (T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν a u p τ F _ hQ).symm)

/-- SM-T02 on one maximal classical front, with the physical spherical cutoff
indexed by `n + 1` and the strict periodic restart window. -/
theorem T3_NATIVE_ACTION_DICHOTOMY (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a.val u p τ) :
    (Regular3 ν a.val ↔ τ = ⊤) ∧
    (∀ H : ℝ, 0 ≤ H → ∀ n : ℕ, action (torusDensity ν hν a) H n < ⊤) ∧
    (∀ H : ℝ, 0 ≤ H → ((⨆ n, action (torusDensity ν hν a) H n) < ⊤ ↔
      ENNReal.ofReal H < τ)) ∧
    (∀ H : ℝ, 0 ≤ H → τ ≤ ENNReal.ofReal H → ∀ K : ℝ≥0∞, K < ⊤ →
      ∀ᶠ n : ℕ in atTop, K < action (torusDensity ν hν a) H n) ∧
    (ENNReal.ofReal (torusQFBWindow ν a) < τ → τ = ⊤) := by
  exact ⟨regular3_iff_lifetime_top ν hν a.val u p τ F, T3_CUTOFF_ACTION_LT_TOP ν hν a,
    T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν a u p τ F,
    T3_ACTION_EVENTUALLY_EXCEEDS ν hν a u p τ F,
    fun h => (maximal_classical_front_global_of_strict_cutoff ν a.val u p τ hν F h).1⟩

#print axioms T3_NATIVE_ACTION_DICHOTOMY
#print axioms T3_CUTOFF_ACTION_LT_TOP
#print axioms T3_SUP_ACTION_LT_TOP_IFF_BEFORE
#print axioms T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP

end
end AttackOnStokes.XRegular
