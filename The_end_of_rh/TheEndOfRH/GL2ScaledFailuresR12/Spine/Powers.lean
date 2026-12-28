import TheEndOfRH.GL2ScaledFailuresR12.Spine.Band
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Moments

/-! Localized large values (267), the shifted contour bound and (271).
The contour estimate and the lower moment estimates are separate inputs. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

variable {M X : Type*} [Monoid X]

def powers (J : ℕ) := Finset.Icc 1 J

def fixedR (J : ℕ) : ℝ → ℝ := logChart (100 * (J : ℝ)^2)

theorem fixedR_limit {J : ℕ} (hJ : 0 < J) :
    Tendsto (fixedR J) atTop atTop :=
  logChart_limit (rate := 100 * (J : ℝ)^2) (by positivity)

def lowerSize (C R : ℝ) : ℝ := Real.exp (R - C * R / Real.log R)

def signal (U : ℝ) : ℝ := Real.exp ((3 / 100000000 : ℝ) * Real.log U)

def narrow (D : Twists M X) (l : M) (C₀ R : ℝ) : Finset X :=
  (D.cap l).filter (fun x => D.freq x ≤ C₀ / R)

def keepsOrder (D : Twists M X) (l : M) (C R : ℝ) (x : X) : Prop :=
  lowerSize C R ≤ (D.orderSq l x : ℝ)

def powerValue (D : Twists M X) (l : M) (U : ℝ) (x : X) (j : ℕ) : ℝ :=
  D.magnitude U l (x ^ j)

def peaks (D : Twists M X) (J : ℕ) (l : M) (C C₀ R U : ℝ) : Finset X :=
  Moments.selected (narrow D l C₀ R) (powers J) (powerValue D l U)
    (signal U) (keepsOrder D l C R)

def crowded (D : Twists M X) (J : ℕ) (l : M) (R threshold : ℝ) : Finset X :=
  (D.generators l R).filter (fun x => D.freq x ≤ 1 ∧
    ∀ j ∈ powers J, threshold ≤ (D.counted l (x ^ j) : ℝ))

/-- Lower count (267) on the chart R = 100 J² log U. -/
def Product267 (D : Twists M X) (T : ℝ → ℝ) (J : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
    ∀ᶠ U : ℝ in atTop, Threat T c U → ∀ l, D.atMod (fixedR J U) l →
      lowerSize C (fixedR J U) ≤ ((peaks D J l C C₀ (fixedR J U) U).card : ℝ)

/-- The upper estimate from the shifted Gaussian integral following (270).
Only high-order generators with frequency at most one occur. -/
def Contour270 (D : Twists M X) (J : ℕ) : Prop :=
  ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ U : ℝ in atTop,
    ∀ l, D.atMod (fixedR J U) l → ∀ x ∈ D.generators l (fixedR J U),
      D.freq x ≤ 1 → ∀ j ∈ powers J,
        (D.counted l (x ^ j) : ℝ) < a * fixedR J U →
        D.magnitude U l (x ^ j) ≤ A * Real.exp ((13 / 1000000000 : ℝ) * Real.log U)

/-- Fixed J, counting the same generator once across all J powers. -/
def Concentration269 (D : Twists M X) (T : ℝ → ℝ) (J : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ U : ℝ in atTop, Threat T c U → ∀ l, D.atMod (fixedR J U) l →
      lowerSize C (fixedR J U) ≤
        ((crowded D J l (fixedR J U) (a * fixedR J U)).card : ℝ)

/-- The open one-modulus exclusion, in the variable R = log Q. -/
def Test271 (D : Twists M X) (J : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℝ in atTop, ∃ l, D.atMod R l ∧
    ((crowded D J l R (R / Real.log R)).card : ℝ) ≤ Real.exp ((1 - ε) * R)

theorem lowerSize_eventually (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, Real.exp ((1 - ε) * R) < lowerSize C R := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (C / ε))] with R hr hlog
  have hr' : 0 < R := by linarith
  have h : C < Real.log R * ε := (div_lt_iff₀ he).mp hlog
  have h' : C * R / Real.log R < ε * R := by
    apply (div_lt_iff₀ (Real.log_pos hr)).mpr
    calc
      C * R < (Real.log R * ε) * R := mul_lt_mul_of_pos_right h hr'
      _ = ε * R * Real.log R := by ring
  unfold lowerSize
  apply Real.exp_lt_exp.mpr
  linarith only [h']

theorem contour_lt_signal {A : ℝ} (hA : 0 < A) :
    ∀ᶠ U : ℝ in atTop, A * Real.exp ((13 / 1000000000 : ℝ) * Real.log U) < signal U := by
  have hp : (0 : ℝ) < 17 / 1000000000 := by norm_num
  filter_upwards [(logChart_limit hp).eventually
    (eventually_gt_atTop (Real.log A))] with U hU
  unfold logChart at hU
  unfold signal
  calc
    _ = Real.exp (Real.log A + 13 / 1000000000 * Real.log U) := by
      rw [Real.exp_add, Real.exp_log hA]
    _ < _ := Real.exp_lt_exp.mpr (by linarith only [hU])

/-- Each generator selected by (267) satisfies the zero bounds.
Keep the original order and frequency restrictions in the conclusion. -/
def PeakConcentration (D : Twists M X) (T : ℝ → ℝ) (J : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ c : ℝ, 0 < c → ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
    ∀ᶠ U : ℝ in atTop, Threat T c U → ∀ l, D.atMod (fixedR J U) l →
      lowerSize C (fixedR J U) ≤ ((peaks D J l C C₀ (fixedR J U) U).card : ℝ) ∧
      peaks D J l C C₀ (fixedR J U) U ⊆ crowded D J l (fixedR J U) (a * fixedR J U)

theorem peaks_of_product {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (hp : Product267 D T J) (hc : Contour270 D J) :
    PeakConcentration D T J := by
  obtain ⟨a, A, ha, hA, hu⟩ := hc
  refine ⟨a, ha, ?_⟩
  intro c hc'
  obtain ⟨C, C₀, hC, hC₀, hprod⟩ := hp c hc'
  refine ⟨C, C₀, hC, hC₀, ?_⟩
  have hsize : ∀ᶠ R : ℝ in atTop, Real.exp (99 / 100 * R) < lowerSize C R := by
    have e : (99 / 100 : ℝ) = 1 - 1 / 100 := by norm_num
    rw [e]
    exact lowerSize_eventually C (ε := 1 / 100) (by norm_num)
  have hlim := fixedR_limit hJ
  filter_upwards [hprod, hu, contour_lt_signal hA, hlim.eventually hsize,
    hlim.eventually (eventually_gt_atTop (0 : ℝ)),
    hlim.eventually (eventually_ge_atTop C₀)] with U hP hupper hsmall hs hr hb
  intro hth l hl
  refine ⟨hP hth l hl, ?_⟩
  intro x hx
  unfold peaks at hx
  obtain ⟨hn, hord, hpeak⟩ := Moments.selected_spec.mp hx
  obtain ⟨hcap, hfreq⟩ := Finset.mem_filter.mp hn
  unfold keepsOrder at hord
  have hg : x ∈ D.generators l (fixedR J U) :=
    Finset.mem_filter.mpr ⟨hcap, hs.trans_le hord⟩
  have hf : D.freq x ≤ 1 := hfreq.trans ((div_le_iff₀ hr).mpr (by simpa using hb))
  refine Finset.mem_filter.mpr ⟨hg, hf, ?_⟩
  intro j hj
  apply le_of_not_gt
  intro hz
  unfold powerValue at hpeak
  exact (not_lt_of_ge (hpeak j hj)) ((hupper l hl x hg hf j hj hz).trans_lt hsmall)

theorem concentration_of_product {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (hp : Product267 D T J) (hc : Contour270 D J) :
    Concentration269 D T J := by
  obtain ⟨a, ha, hcenter⟩ := peaks_of_product hJ hp hc
  refine ⟨a, ha, ?_⟩
  intro c hc'
  obtain ⟨C, _, hC, _, hm⟩ := hcenter c hc'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm] with U hU
  intro hth l hl
  obtain ⟨hcount, hsub⟩ := hU hth l hl
  exact hcount.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

theorem band_of_concentration {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (hn : Concentration269 D T J) (ht : Test271 D J) : Band77 T := by
  obtain ⟨a, ha, hcenter⟩ := hn
  obtain ⟨ε, he, htest⟩ := ht
  apply band_of_no_threat
  intro c hc
  obtain ⟨C, _, hlower⟩ := hcenter c hc
  have hlim := fixedR_limit hJ
  have hthreshold : ∀ᶠ R : ℝ in atTop, R / Real.log R ≤ a * R := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 / a))] with R hr hl
    have hi := (div_le_iff₀ ha).mp hl
    apply (div_le_iff₀ (Real.log_pos hr)).mpr
    calc
      R = 1 * R := (one_mul _).symm
      _ ≤ Real.log R * a * R := mul_le_mul_of_nonneg_right hi (by linarith)
      _ = a * R * Real.log R := by ring
  filter_upwards [hlower, hlim.eventually hthreshold,
    hlim.eventually (lowerSize_eventually C he), hlim.eventually htest]
    with U hU hcut hgap hw
  intro hth
  obtain ⟨l, hl, hle⟩ := hw
  refine (not_le_of_gt hgap) ((hU hth l hl).trans (le_trans ?_ hle))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hg, hf, hz⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hg, hf, fun j hj => hcut.trans (hz j hj)⟩

end R07GL2.Scaled.R12
end
