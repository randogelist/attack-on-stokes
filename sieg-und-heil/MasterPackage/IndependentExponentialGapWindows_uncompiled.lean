import MasterPackage.IndependentExponentialGapScalars_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace MasterPackage.IndependentExponentialGapWindows

open IndependentExponentialGapScalars
open IndependentLogGapWindows IndependentCesaroWindowEdges

/-! SOURCE PREPARED / UNCOMPILED. No new axiom.
The prefix-window counting argument from IndependentLogGapWindows is
transferred to the exponentially enlarged scale. The comparison constant
on doubling blocks is 2*exp(1); small cutoffs are capped by their index. -/

def expScaledPrefix (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (X+1), f n)/expGapScale X

def ExpGapZero (f : ℕ → ℝ) : Prop :=
  Tendsto (expScaledPrefix f) atTop (𝓝 0)

/-- Loss is small somewhere in every sufficiently late window whose
cardinality dominates a fixed positive multiple of the endpoint scale. -/
def ExpScaledWindowSmall (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ δ : ℝ, 0<δ →
    ∃ R : ℕ, ∀ A B : ℕ, R≤B → A≤B →
      δ*expGapScale B ≤ (B:ℝ)+1-(A:ℝ) →
      ∃ n : ℕ, A≤n ∧ n≤B ∧ f n<ε

theorem EXP_GAP_ZERO_TO_SCALED_WINDOWS
    (f : ℕ → ℝ) (hf : ∀ n, 0≤f n) (h : ExpGapZero f) :
    ExpScaledWindowSmall f := by
  intro ε hε δ hδ
  obtain ⟨J,hJ⟩ := (Metric.tendsto_atTop.mp h) (ε*δ) (mul_pos hε hδ)
  obtain ⟨L,hL⟩ := eventually_log_ge_one
  refine ⟨max 1 (max J L), ?_⟩
  intro A B hB hAB hsize
  have hB1 := (le_max_left 1 _).trans hB
  have hrest := (le_max_right 1 _).trans hB
  have hJB := (le_max_left J L).trans hrest
  have hLB := (le_max_right J L).trans hrest
  have hs := expGapScale_pos B hB1
  have ht := hJ B hJB
  rw [Real.dist_eq,sub_zero] at ht
  have hsmall : expScaledPrefix f B<ε*δ := (le_abs_self _).trans_lt ht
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
def ExpGapGoodBrackets (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ δ : ℝ, 0<δ → ∀ J : ℕ,
    ∃ R : ℕ, ∀ X : ℕ, R≤X →
      ∃ A B : ℕ, J≤A ∧ 0<A ∧ A≤X ∧ X≤B ∧ X≤2*A ∧
        (X:ℝ)-(A:ℝ)≤δ*expGapScale A ∧
        (B:ℝ)-(X:ℝ)≤δ*expGapScale X ∧ f A<ε ∧ f B<ε

theorem SCALED_WINDOWS_TO_EXP_GAP_BRACKETS
    (f : ℕ → ℝ) (h : ExpScaledWindowSmall f) :
    ExpGapGoodBrackets f := by
  intro ε hε δ hδ J
  have hC2 := gapComparison_ge_two
  have hC : 0<gapComparison := by linarith
  let d : ℝ := min (1/2) (δ/gapComparison)
  have hd : 0<d := lt_min (by norm_num) (div_pos hδ hC)
  have hdhalf : d≤1/2 := min_le_left _ _
  have hdδ : gapComparison*d≤δ := by
    have hh : d≤δ/gapComparison := min_le_right _ _
    have he := (le_div_iff₀ hC).mp hh
    simpa only [mul_comm] using he
  obtain ⟨R,hR⟩ := h ε hε (d/gapComparison) (by positivity)
  obtain ⟨L0,hL0⟩ := eventually_log_ge_one
  let J0 := max J (max 1 L0)
  refine ⟨max R (2*J0), ?_⟩
  intro X hX
  have hRX := (le_max_left _ _).trans hX
  have hXJ := (le_max_right R (2*J0)).trans hX
  have hJ1 : 1≤J0 := (le_max_left 1 L0).trans (le_max_right J _)
  have hJL : L0≤J0 := (le_max_right 1 L0).trans (le_max_right J _)
  have hJJ : J≤J0 := le_max_left _ _
  have hJX : J0≤X := by omega
  have hX1 : 1≤X := hJ1.trans hJX
  have hXlog : 1≤Real.log (X:ℝ) := hL0 X (hJL.trans hJX)
  let L : ℕ := Nat.floor (d*expGapScale X)
  have hL : (L:ℝ)≤d*expGapScale X := Nat.floor_le (mul_nonneg hd.le (expGapScale_nonneg X))
  have hL' : d*expGapScale X<(L:ℝ)+1 := Nat.lt_floor_add_one _
  have hLhalf : (L:ℝ)≤(X:ℝ)/2 := by
    calc
      _≤d*expGapScale X := hL
      _≤(1/2)*(X:ℝ) := mul_le_mul hdhalf (expGapScale_le_self X)
        (expGapScale_nonneg X) (by norm_num)
      _=_ := by ring
  have hLX : L≤X := by exact_mod_cast (show (L:ℝ)≤X by linarith)
  have hXJreal : 2*(J0:ℝ)≤(X:ℝ) := by exact_mod_cast hXJ
  have hleft : J0≤X-L := by
    have hh : (J0:ℝ)≤((X-L:ℕ):ℝ) := by rw [Nat.cast_sub hLX]; linarith
    exact_mod_cast hh
  have hsL : (d/gapComparison)*expGapScale X≤(X:ℝ)+1-((X-L:ℕ):ℝ) := by
    rw [Nat.cast_sub hLX]
    have hd' : d/gapComparison≤d := by
      apply (div_le_iff₀ hC).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hC2 hd.le,hd.le]
    exact (mul_le_mul_of_nonneg_right hd' (expGapScale_nonneg X)).trans (by linarith only [hL'])
  have hsR : (d/gapComparison)*expGapScale (X+L)≤((X+L:ℕ):ℝ)+1-(X:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left
      (expGapScale_comparable X (X+L) hX1 hXlog (by omega) (by omega))
      (show 0≤d/gapComparison from div_nonneg hd.le hC.le)
    have he : (d/gapComparison)*(gapComparison*expGapScale X)=d*expGapScale X := by
      field_simp [hC.ne']
    rw [he] at hh
    push_cast
    linarith only [hh,hL']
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
  have hgapA : (X:ℝ)-(A:ℝ)≤δ*expGapScale A := by
    have hh := mul_le_mul_of_nonneg_left
      (expGapScale_comparable A X hA1 hAlog hAhi hXA) hd.le
    have hh' := mul_le_mul_of_nonneg_right hdδ (expGapScale_nonneg A)
    nlinarith only [hAr,hL,hh,hh']
  have hgapB : (B:ℝ)-(X:ℝ)≤δ*expGapScale X := by
    have hd' : d≤δ := by
      have hh := mul_le_mul_of_nonneg_right hC2 hd.le
      nlinarith only [hh,hdδ,hd.le]
    have hh := mul_le_mul_of_nonneg_right hd' (expGapScale_nonneg X)
    linarith only [hBr,hL,hh]
  exact ⟨A,B,hJJ.trans hA0,by omega,hAhi,hBlo,hXA,hgapA,hgapB,hAgood,hBgood⟩

theorem EXP_GAP_ZERO_TO_BRACKETS (f : ℕ → ℝ) (hf : ∀ n,0≤f n)
    (h : ExpGapZero f) : ExpGapGoodBrackets f :=
  SCALED_WINDOWS_TO_EXP_GAP_BRACKETS f (EXP_GAP_ZERO_TO_SCALED_WINDOWS f hf h)

theorem EXP_GAP_BRACKETS_TO_RELATIVE (f : ℕ → ℝ) (h : ExpGapGoodBrackets f) :
    RelativeGoodBrackets f := by
  intro ε hε δ hδ J
  obtain ⟨R,hR⟩ := h ε hε δ hδ J
  refine ⟨R,?_⟩
  intro X hX
  obtain ⟨A,B,hJ,hA,hAX,hXB,_,hgA,hgB,heA,heB⟩ := hR X hX
  have hAX' : (A:ℝ)≤X := by exact_mod_cast hAX
  have hl := mul_le_mul_of_nonneg_left ((expGapScale_le_self A).trans hAX') hδ.le
  have hu := mul_le_mul_of_nonneg_left (expGapScale_le_self X) hδ.le
  exact ⟨A,B,hJ,hA,hAX,hXB,by nlinarith only [hgA,hl],
    by nlinarith only [hgB,hu],heA,heB⟩

theorem FULL_ZERO_TO_EXP_GAP_BRACKETS (f : ℕ → ℝ)
    (h : Tendsto f atTop (𝓝 0)) : ExpGapGoodBrackets f := by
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
    simpa only [sub_self] using mul_nonneg hδ.le (expGapScale_nonneg X)

#print axioms EXP_GAP_ZERO_TO_SCALED_WINDOWS
#print axioms SCALED_WINDOWS_TO_EXP_GAP_BRACKETS
#print axioms EXP_GAP_BRACKETS_TO_RELATIVE

end MasterPackage.IndependentExponentialGapWindows
