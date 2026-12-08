import MasterPackage.IndependentLiteralTestMaster_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace MasterPackage.IndependentLogGapWindows

open IndependentMovingWidthScalars
open IndependentCesaroWindowEdges

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
The existing moving-width estimate allows a vanishing normalized gap
(X-A)/(sqrt(A)*sqrt(log A)), rather than only a fixed square-root gap.
The following counting argument gives good bracketing cutoffs from
cumulative loss o(sqrt(X log X)). No diagonal selection is needed.
All assertions use eventual thresholds; the zero denominators at X=0,1
are irrelevant.
-/

def gapScale (X : ℕ) : ℝ := Real.sqrt (X:ℝ)*logRoot X

def scaledPrefix (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (X+1), f n)/gapScale X

def LogGapZero (f : ℕ → ℝ) : Prop :=
  Tendsto (scaledPrefix f) atTop (𝓝 0)

theorem gapScale_nonneg (X : ℕ) : 0 ≤ gapScale X :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem gapScale_pos (X : ℕ) (hX : 1≤X)
    (hl : 1≤Real.log (X:ℝ)) : 0<gapScale X := by
  have hs : 0<Real.sqrt (X:ℝ) := Real.sqrt_pos.2
    (by exact_mod_cast (show 0<X by omega))
  exact mul_pos hs (lt_of_lt_of_le zero_lt_one (logRoot_ge_one hl))

theorem gapScale_le_self (X : ℕ) : gapScale X ≤ (X:ℝ) := by
  by_cases h : X=0
  · subst X
    simp [gapScale,logRoot]
  have hx : 0<(X:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
  have hl : Real.log (X:ℝ) ≤ (X:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hx]
  calc
    gapScale X ≤ Real.sqrt (X:ℝ)*Real.sqrt (X:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.mul_self_sqrt hx.le]

theorem gapScale_comparable (A X : ℕ) (hA : 1≤A)
    (hl : 1≤Real.log (A:ℝ)) (hAX : A≤X) (hXA : X≤2*A) :
    gapScale X ≤ 4*gapScale A := by
  have hx : (X:ℝ) ≤ 4*(A:ℝ) := by
    have hh : (X:ℝ)≤2*(A:ℝ) := by exact_mod_cast hXA
    linarith [show 0≤(A:ℝ) by positivity]
  have hs := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at hs
  have h := (LOG_ROOT_COMPARISON A X hA hl hAX hXA).2
  calc
    gapScale X ≤ (2*Real.sqrt (A:ℝ))*(2*logRoot A) :=
      mul_le_mul hs h (Real.sqrt_nonneg _) (by positivity)
    _ = 4*gapScale A := by unfold gapScale; ring

theorem eventually_log_ge_one :
    ∃ R : ℕ, ∀ X : ℕ, R≤X → 1≤Real.log (X:ℝ) := by
  have h : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.1 ((tendsto_atTop.1 h) 1)

/-- Loss is small somewhere in every sufficiently late window whose
cardinality dominates a fixed positive multiple of the endpoint scale. -/
def ScaledWindowSmall (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ δ : ℝ, 0<δ →
    ∃ R : ℕ, ∀ A B : ℕ, R≤B → A≤B →
      δ*gapScale B ≤ (B:ℝ)+1-(A:ℝ) →
      ∃ n : ℕ, A≤n ∧ n≤B ∧ f n<ε

theorem LOG_GAP_ZERO_TO_SCALED_WINDOWS
    (f : ℕ → ℝ) (hf : ∀ n, 0≤f n) (h : LogGapZero f) :
    ScaledWindowSmall f := by
  intro ε hε δ hδ
  obtain ⟨J,hJ⟩ := (Metric.tendsto_atTop.mp h) (ε*δ) (mul_pos hε hδ)
  obtain ⟨L,hL⟩ := eventually_log_ge_one
  refine ⟨max 1 (max J L), ?_⟩
  intro A B hB hAB hsize
  have hB1 := (le_max_left 1 _).trans hB
  have hrest := (le_max_right 1 _).trans hB
  have hJB := (le_max_left J L).trans hrest
  have hLB := (le_max_right J L).trans hrest
  have hs := gapScale_pos B hB1 (hL B hLB)
  have ht := hJ B hJB
  rw [Real.dist_eq,sub_zero] at ht
  have hsmall : scaledPrefix f B<ε*δ := (le_abs_self _).trans_lt ht
  have hsum := (div_lt_iff₀ hs).mp hsmall
  by_contra hn
  have hbad : ∀ n : ℕ, A≤n → n≤B → ε≤f n := by
    intro n ha hb
    exact le_of_not_gt (fun he => hn ⟨n,ha,hb,he⟩)
  have hfloor := PREFIX_MEAN_GE_WINDOW_FLOOR f hf A B hAB ε hbad
  have hEq : prefixMean f B*((B:ℝ)+1)=∑ n ∈ Finset.range (B+1), f n := by
    unfold prefixMean
    exact div_mul_cancel₀ _ (by positivity)
  rw [hEq] at hfloor
  have hh := mul_le_mul_of_nonneg_left hsize hε.le
  nlinarith only [hfloor,hh,hsum]

/-- Brackets control the left gap at the left endpoint scale. The
right gap is also controlled at the center scale. -/
def LogGapGoodBrackets (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ δ : ℝ, 0<δ → ∀ J : ℕ,
    ∃ R : ℕ, ∀ X : ℕ, R≤X →
      ∃ A B : ℕ, J≤A ∧ 0<A ∧ A≤X ∧ X≤B ∧ X≤2*A ∧
        (X:ℝ)-(A:ℝ)≤δ*gapScale A ∧
        (B:ℝ)-(X:ℝ)≤δ*gapScale X ∧ f A<ε ∧ f B<ε

theorem SCALED_WINDOWS_TO_LOG_GAP_BRACKETS
    (f : ℕ → ℝ) (h : ScaledWindowSmall f) :
    LogGapGoodBrackets f := by
  intro ε hε δ hδ J
  let d : ℝ := min (1/2) (δ/4)
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  have hdhalf : d≤1/2 := min_le_left _ _
  have hdδ : 4*d≤δ := by
    have hh : d≤δ/4 := min_le_right _ _
    linarith
  obtain ⟨R,hR⟩ := h ε hε (d/4) (by positivity)
  obtain ⟨L0,hL0⟩ := eventually_log_ge_one
  let J0 := max J (max 1 L0)
  refine ⟨max R (2*J0), ?_⟩
  intro X hX
  have hRX := (le_max_left _ _).trans hX
  have hXJ := (le_max_right R (2*J0)).trans hX
  have hJ1 : 1≤J0 := (le_max_left 1 L0).trans (le_max_right J _)
  have hJL : L0≤J0 := (le_max_right 1 L0).trans (le_max_right J _)
  have hJJ : J≤J0 := le_max_left _ _
  have hX1 : 1≤X := by omega
  have hXlog : 1≤Real.log (X:ℝ) := hL0 X (by omega)
  let L : ℕ := Nat.floor (d*gapScale X)
  have hL : (L:ℝ)≤d*gapScale X := Nat.floor_le (mul_nonneg hd.le (gapScale_nonneg X))
  have hL' : d*gapScale X<(L:ℝ)+1 := Nat.lt_floor_add_one _
  have hLhalf : (L:ℝ)≤(X:ℝ)/2 := by
    calc
      _≤d*gapScale X := hL
      _≤(1/2)*(X:ℝ) := mul_le_mul hdhalf (gapScale_le_self X)
        (gapScale_nonneg X) (by norm_num)
      _=_ := by ring
  have hLX : L≤X := by exact_mod_cast (show (L:ℝ)≤X by linarith)
  have hXJreal : 2*(J0:ℝ)≤(X:ℝ) := by exact_mod_cast hXJ
  have hleft : J0≤X-L := by
    have hh : (J0:ℝ)≤((X-L:ℕ):ℝ) := by rw [Nat.cast_sub hLX]; linarith
    exact_mod_cast hh
  have hsL : (d/4)*gapScale X≤(X:ℝ)+1-((X-L:ℕ):ℝ) := by
    rw [Nat.cast_sub hLX]
    nlinarith only [hL',mul_nonneg hd.le (gapScale_nonneg X)]
  have hsR : (d/4)*gapScale (X+L)≤((X+L:ℕ):ℝ)+1-(X:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left
      (gapScale_comparable X (X+L) hX1 hXlog (by omega) (by omega))
      (show 0≤d/4 by positivity)
    push_cast
    nlinarith only [hh,hL']
  obtain ⟨A,hAlo,hAhi,hAgood⟩ := hR (X-L) X hRX (Nat.sub_le _ _) hsL
  obtain ⟨B,hBlo,hBhi,hBgood⟩ := hR X (X+L) (hRX.trans (by omega)) (by omega) hsR
  have hA0 : J0≤A := hleft.trans hAlo
  have hA1 : 1≤A := hJ1.trans hA0
  have hAlog := hL0 A (hJL.trans hA0)
  have hAr : ((X-L:ℕ):ℝ)≤(A:ℝ) := by exact_mod_cast hAlo
  rw [Nat.cast_sub hLX] at hAr
  have hXA : X≤2*A := by exact_mod_cast (show (X:ℝ)≤2*(A:ℝ) by linarith)
  have hBr : (B:ℝ)≤((X+L:ℕ):ℝ) := by exact_mod_cast hBhi
  push_cast at hBr
  have hgapA : (X:ℝ)-(A:ℝ)≤δ*gapScale A := by
    have hh := mul_le_mul_of_nonneg_left
      (gapScale_comparable A X hA1 hAlog hAhi hXA) hd.le
    have hh' := mul_le_mul_of_nonneg_right hdδ (gapScale_nonneg A)
    nlinarith only [hAr,hL,hh,hh']
  have hgapB : (B:ℝ)-(X:ℝ)≤δ*gapScale X := by
    have hd' : d≤δ := by linarith [hd.le]
    have hh := mul_le_mul_of_nonneg_right hd' (gapScale_nonneg X)
    linarith only [hBr,hL,hh]
  exact ⟨A,B,hJJ.trans hA0,by omega,hAhi,hBlo,hXA,hgapA,hgapB,hAgood,hBgood⟩

theorem LOG_GAP_ZERO_TO_BRACKETS (f : ℕ → ℝ) (hf : ∀ n,0≤f n)
    (h : LogGapZero f) : LogGapGoodBrackets f :=
  SCALED_WINDOWS_TO_LOG_GAP_BRACKETS f (LOG_GAP_ZERO_TO_SCALED_WINDOWS f hf h)

theorem LOG_GAP_BRACKETS_TO_RELATIVE (f : ℕ → ℝ) (h : LogGapGoodBrackets f) :
    RelativeGoodBrackets f := by
  intro ε hε δ hδ J
  obtain ⟨R,hR⟩ := h ε hε δ hδ J
  refine ⟨R,?_⟩
  intro X hX
  obtain ⟨A,B,hJ,hA,hAX,hXB,_,hgA,hgB,heA,heB⟩ := hR X hX
  have hAX' : (A:ℝ)≤X := by exact_mod_cast hAX
  have hl := mul_le_mul_of_nonneg_left ((gapScale_le_self A).trans hAX') hδ.le
  have hu := mul_le_mul_of_nonneg_left (gapScale_le_self X) hδ.le
  exact ⟨A,B,hJ,hA,hAX,hXB,by nlinarith only [hgA,hl],
    by nlinarith only [hgB,hu],heA,heB⟩

theorem FULL_ZERO_TO_LOG_GAP_BRACKETS (f : ℕ → ℝ)
    (h : Tendsto f atTop (𝓝 0)) : LogGapGoodBrackets f := by
  intro ε hε δ hδ J
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨max R (max J 1),?_⟩
  intro X hX
  have hRX := (le_max_left _ _).trans hX
  have hJX := (le_max_left J 1).trans ((le_max_right _ _).trans hX)
  have hX1 := (le_max_right J 1).trans ((le_max_right _ _).trans hX)
  have hh := hR X hRX
  rw [Real.dist_eq,sub_zero] at hh
  have hs := (le_abs_self _).trans_lt hh
  refine ⟨X,X,hJX,by omega,le_rfl,le_rfl,by omega,?_,?_,hs,hs⟩ <;>
    simpa only [sub_self] using mul_nonneg hδ.le (gapScale_nonneg X)

#print axioms LOG_GAP_ZERO_TO_SCALED_WINDOWS
#print axioms SCALED_WINDOWS_TO_LOG_GAP_BRACKETS
#print axioms LOG_GAP_BRACKETS_TO_RELATIVE

end MasterPackage.IndependentLogGapWindows
