import XRegular.Action
import XRegular.Comparison
import XRegular.Terminal
import MethbokeAddon.WeakFouriermanB.SmoothDatum

/-! Integrated action of the native spherical Galerkin family on the unit torus.
No assumed Galerkin approximation, regularity, or GGH admission. -/

set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure QuasiFeffermanB
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped ENNReal

namespace AttackOnStokes.XRegular
noncomputable section

/-- Viscosity-normalized fourth power of the homogeneous first-order norm. -/
def torusDensity (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (canonicalD ν hν a n t ^ 2 / ν ^ 3)

def torusX (ν : ℝ) (hν : 0 < ν) : Set SmoothDatum :=
  {a | ∀ n : ℕ, actionLimit (torusDensity ν hν a) ((n : ℝ) + 1) < ⊤}

private theorem affine_square (ν x y : ℝ) (hν : 0 < ν) (hx : 0 ≤ x)
    (hy : y ≤ 2 * x + 3) :
    ENNReal.ofReal y ^ 2 ≤
      ENNReal.ofReal (25 * ν ^ 3) * ENNReal.ofReal (x ^ 2 / ν ^ 3) +
        ENNReal.ofReal 25 := by
  have hν3 : 0 < ν ^ 3 := pow_pos hν 3
  have hb : 0 ≤ 2 * x + 3 := add_nonneg (mul_nonneg zero_le_two hx) (Nat.cast_nonneg 3)
  have he : 25 * ν ^ 3 * (x ^ 2 / ν ^ 3) = 25 * x ^ 2 := by
    rw [mul_assoc, mul_div_cancel₀ _ hν3.ne']
  have hs : (2 * x + 3) ^ 2 ≤ 25 * ν ^ 3 * (x ^ 2 / ν ^ 3) + 25 := by
    rw [he]
    -- Completing the square leaves (3x − 2)² plus twelve times (x² + 1).
    calc
      (2 * x + 3) ^ 2 ≤ (2 * x + 3) ^ 2 + (3 * x - 2) ^ 2 + 12 * (x ^ 2 + 1) :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg 12) (add_nonneg (sq_nonneg x) zero_le_one)))
      _ = 25 * x ^ 2 + 25 := by ring
  calc
    ENNReal.ofReal y ^ 2 ≤ ENNReal.ofReal (2 * x + 3) ^ 2 :=
      pow_le_pow_left' (ENNReal.ofReal_le_ofReal hy) 2
    _ = ENNReal.ofReal ((2 * x + 3) ^ 2) := (ENNReal.ofReal_pow hb 2).symm
    _ ≤ ENNReal.ofReal (25 * ν ^ 3 * (x ^ 2 / ν ^ 3) + 25) :=
      ENNReal.ofReal_le_ofReal hs
    _ = _ := by
      have h25 : (0 : ℝ) ≤ 25 := Nat.cast_nonneg 25
      have hfactor := mul_nonneg h25 hν3.le
      rw [ENNReal.ofReal_add (mul_nonneg hfactor (div_nonneg (sq_nonneg x) hν3.le)) h25,
        ENNReal.ofReal_mul hfactor]

/-- Native realization of the same record used by the general domain endpoint. -/
theorem T3_ACTION_COMPARISON
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a.val u p τ) :
    ActionComparison (torusDensity ν hν a)
      (fun t => ENNReal.ofReal (physicalDissipation (u t)) ^ 2)
      τ (ENNReal.ofReal (25 * ν ^ 3)) (ENNReal.ofReal 25) := by
  refine ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top, ?_, ?_, ?_,
    terminal_action ν hν a.val u p τ F⟩
  · intro H hH hbefore
    obtain ⟨S, _, hHS, hSτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hbefore
    have hlt : H < S := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH).mp hHS
    obtain ⟨B, hu⟩ := eventual_canonicalD_upper ν hν a S H u p
      (F.finite_front S (hH.trans_lt hlt) hSτ) hlt
    refine ⟨ENNReal.ofReal (B ^ 2 / ν ^ 3), ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [hu] with n hn
    intro t ht
    unfold torusDensity
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (pow_nonneg hν.le 3)
    exact pow_le_pow_left₀ (canonicalD_nonneg ν hν a n t) (hn t ht) 2
  · intro t ht hbefore
    obtain ⟨S, _, htS, hSτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hbefore
    have hlt : t < S := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp htS
    have hl := eventual_exactD_lower ν hν a S u p
      (F.finite_front S (ht.trans_lt hlt) hSτ) t ⟨ht, hlt⟩
    filter_upwards [hl] with n hn
    exact affine_square ν (canonicalD ν hν a n t) (physicalDissipation (u t))
      hν (canonicalD_nonneg ν hν a n t) hn
  · intro n
    have hc : ContinuousOn (fun t => canonicalD ν hν a n t ^ 2 / ν ^ 3)
        (Ico (0 : ℝ) τ.toReal) :=
      (((canonicalD_continuousOn ν hν a n).pow 2).div_const (ν ^ 3)).mono
        (fun _ ht => ht.1)
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Ico

theorem T3_ACTION_FINITE_IFF_BEFORE
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a.val u p τ) (T : ℝ) (hT : 0 ≤ T) :
    actionLimit (torusDensity ν hν a) T < ⊤ ↔ ENNReal.ofReal T < τ := by
  exact (T3_ACTION_COMPARISON ν hν a u p τ F).before T hT

theorem T3_ACTION_EVENTUALLY_EXCEEDS
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a.val u p τ) (T : ℝ) (hT : 0 ≤ T)
    (hlate : τ ≤ ENNReal.ofReal T) (K : ℝ≥0∞) (hK : K < ⊤) :
    ∀ᶠ n : ℕ in atTop, K < action (torusDensity ν hν a) T n :=
  (T3_ACTION_COMPARISON ν hν a u p τ F).escape T hT hlate K hK

/-- The borderline T equal to a finite lifetime is on the divergent side. -/
theorem T3_ACTION_TOP_IFF_AT_OR_AFTER
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a.val u p τ) (T : ℝ) (hT : 0 ≤ T) :
    actionLimit (torusDensity ν hν a) T = ⊤ ↔ τ ≤ ENNReal.ofReal T := by
  have hw := T3_ACTION_FINITE_IFF_BEFORE ν hν a u p τ F T hT
  constructor
  · intro h
    exact le_of_not_gt (fun hb => (hw.mpr hb).ne h)
  · intro h
    by_contra hne
    exact (not_lt_of_ge h) (hw.mp (lt_top_iff_ne_top.mpr hne))

theorem T3_X_EQ_REGULAR (ν : ℝ) (hν : 0 < ν) :
    torusX ν hν = {a : SmoothDatum | Regular3 ν a.val} := by
  unfold torusX
  refine DOMAIN_X_EQ_REGULAR_OF_COMPARISON (torusDensity ν hν)
    (fun a : SmoothDatum => Regular3 ν a.val) ?_
  intro a
  obtain ⟨τ, u, p, F⟩ :=
    smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  exact ⟨_, τ, _, _, T3_ACTION_COMPARISON ν hν a u p τ F,
    regular3_iff_lifetime_top ν hν a.val u p τ F⟩

/-- The native strict cutoff used by the periodic continuation theorem. -/
def torusQFBWindow (ν : ℝ) (a : SmoothDatum) : ℝ :=
  QuasiFeffermanB.cutoff (criticalL2Representative a.val) ν

theorem torusQFBWindow_eq (ν : ℝ) (a : SmoothDatum) :
    torusQFBWindow ν a = physicalEnergy a.val ^ 2 / (8 * Real.pi ^ 2 * ν ^ 5) :=
  smooth_datum_cutoff a.property ν

/-- The single-window criterion is specific to the calibrated periodic restart. -/
theorem T3_QFB_ACTION_IFF_REGULAR (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    actionLimit (torusDensity ν hν a) (torusQFBWindow ν a) < ⊤ ↔
      Regular3 ν a.val := by
  obtain ⟨τ, u, p, F⟩ :=
    smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  have hQ : 0 ≤ torusQFBWindow ν a :=
    QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative a.val) hν
  have hrestart : ENNReal.ofReal (torusQFBWindow ν a) < τ → τ = ⊤ := by
    intro hcut
    exact (maximal_classical_front_global_of_strict_cutoff ν a.val u p τ hν F hcut).1
  exact ((T3_ACTION_COMPARISON ν hν a u p τ F).single_window
    (torusQFBWindow ν a) hQ hrestart).trans (regular3_iff_lifetime_top ν hν a.val u p τ F).symm

theorem T3_MEM_X_IFF_QFB_ACTION (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    a ∈ torusX ν hν ↔
      actionLimit (torusDensity ν hν a) (torusQFBWindow ν a) < ⊤ := by
  rw [T3_X_EQ_REGULAR ν hν]
  exact (T3_QFB_ACTION_IFF_REGULAR ν hν a).symm

/-- Uniqueness is on physical nonnegative times in the native pressure gauge. -/
theorem T3_GLOBAL_PAIR_UNIQUE (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (u v : Velocity) (p q : Pressure)
    (hu : GlobalSmoothNSE ν a.val u p) (hv : GlobalSmoothNSE ν a.val v q)
    (t : ℝ) (ht : 0 ≤ t) : u t = v t ∧ p t = q t := by
  obtain ⟨τ, U, P, F⟩ :=
    smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  have hnext : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  have hT : 0 < t + 1 := ht.trans_lt hnext
  have hmem : t ∈ Ico (0 : ℝ) (t + 1) := ⟨ht, hnext⟩
  have hu' := F.agreement (t + 1) u p hT
    (global_smooth_to_initial_front ν (t + 1) a.val u p hu) t hmem
  have hv' := F.agreement (t + 1) v q hT
    (global_smooth_to_initial_front ν (t + 1) a.val v q hv) t hmem
  exact ⟨hu'.1.symm.trans hv'.1, hu'.2.symm.trans hv'.2⟩

#check ActionComparison.before
#print axioms ActionComparison.before
#check ActionComparison.escape
#print axioms ActionComparison.escape
#check ActionComparison.same_window
#print axioms ActionComparison.same_window
#check ActionComparison.cofinal_windows
#print axioms ActionComparison.cofinal_windows
#check ActionComparison.single_window
#print axioms ActionComparison.single_window
#check T3_ACTION_COMPARISON
#print axioms T3_ACTION_COMPARISON
#check T3_ACTION_EVENTUALLY_EXCEEDS
#print axioms T3_ACTION_EVENTUALLY_EXCEEDS
#check torusQFBWindow_eq
#print axioms torusQFBWindow_eq
#check T3_QFB_ACTION_IFF_REGULAR
#print axioms T3_QFB_ACTION_IFF_REGULAR
#check T3_MEM_X_IFF_QFB_ACTION
#print axioms T3_MEM_X_IFF_QFB_ACTION
#check DOMAIN_X_EQ_REGULAR_OF_COMPARISON
#print axioms DOMAIN_X_EQ_REGULAR_OF_COMPARISON
#check T3_ACTION_FINITE_IFF_BEFORE
#check T3_ACTION_TOP_IFF_AT_OR_AFTER
#check T3_X_EQ_REGULAR
#check T3_GLOBAL_PAIR_UNIQUE
#print axioms actionLimit_lt_top_iff_before_of_affine
#print axioms T3_ACTION_FINITE_IFF_BEFORE
#print axioms T3_ACTION_TOP_IFF_AT_OR_AFTER
#print axioms T3_X_EQ_REGULAR
#print axioms T3_GLOBAL_PAIR_UNIQUE

end
end AttackOnStokes.XRegular
