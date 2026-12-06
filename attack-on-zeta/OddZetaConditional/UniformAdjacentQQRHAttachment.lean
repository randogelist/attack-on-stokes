import OddZetaConditional.UniformAdjacentSaturation
import OddZetaConditional.Donors.NativeEndpoints

/-!
# Exact arithmetic slopes and explicit native QQRH sampling

PREPARED_SOURCE: static inspection only; this module has not been executed.
The donor definitions were read at attack-on-stokes commit
de8442bbac502ec146b73e3309c649074ebcdbeb.

The rational squared slope is the reciprocal of the adjacent arithmetic
cost. Its finite threshold and Cayley cutoff are exact algebraic identities.
The real slope is its nonnegative square root. Cofinality of these slopes
is equivalent to adjacent admission when every arithmetic cost is positive.

Every assertion of the actual zeta predicate LanglandsAssembly.QQRH remains
an ordinary hypothesis. In particular, QQRH-certified admission is exactly
the conjunction of adjacent admission and all-slope QQRH. It is not asserted
to be equivalent to adjacent admission alone. This file imports the donor
definitions, not HistoricalNativeAxioms or an inhabitant of QQRHIdentification.
No research axiom or omitted proof is introduced.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.UniformAdjacentQQRHAttachment

open UniformAdjacentAdmission UniformAdjacentSaturation

/-- The reciprocal arithmetic cost, kept rational for exact finite checks. -/
def slopeSquared (r : ℕ → ℕ → ℚ) (J n : ℕ) : ℚ :=
  1 / cost r J n

/-- The same Cayley cutoff written as a function of the squared slope. -/
def cutoffSquared (x : ℚ) : ℚ :=
  (1 - x) / (1 + x)

theorem slopeSquared_pos
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    0 < slopeSquared r J n :=
  one_div_pos.mpr hcost

/-- No square root or approximation enters this finite rational equivalence. -/
theorem adjacentCheck_iff_squaredSlope
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) (hcost : 0 < cost r J n) :
    AdjacentCheck r B J n ↔ (B : ℚ) < slopeSquared r J n := by
  rw [adjacentCheck_iff_cost]
  exact (lt_div_iff₀ hcost).symm

theorem cutoffSquared_reciprocal (gamma : ℚ) (hgamma : 0 < gamma) :
    cutoffSquared (1 / gamma) = 1 - 2 * (1 / (1 + gamma)) := by
  have hg : gamma ≠ 0 := ne_of_gt hgamma
  have hd : 1 + gamma ≠ 0 := by linarith only [hgamma]
  unfold cutoffSquared
  field_simp [hg, hd] <;> ring

/-- The arithmetic score and the actual QQRH cutoff use opposite endpoints. -/
theorem cutoffSquared_slopeSquared
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    cutoffSquared (slopeSquared r J n) = 1 - 2 * score r J n :=
  cutoffSquared_reciprocal (cost r J n) hcost

def SquaredSlopeAdmission (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J n : ℕ, (B : ℚ) < slopeSquared r J n

theorem ADJACENT_ADMISSION_IFF_SQUARED_SLOPE_ADMISSION
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n) :
    AdjacentAdmission r ↔ SquaredSlopeAdmission r := by
  constructor
  · intro h B hB
    obtain ⟨J, n, hc⟩ := h B hB
    exact ⟨J, n, (adjacentCheck_iff_squaredSlope r B J n (hcost J n)).mp hc⟩
  · intro h B hB
    obtain ⟨J, n, hs⟩ := h B hB
    exact ⟨J, n, (adjacentCheck_iff_squaredSlope r B J n (hcost J n)).mpr hs⟩

/-- A positive real slope with the exact rational square above. -/
def arithmeticSlope (r : ℕ → ℕ → ℚ) (J n : ℕ) : ℝ :=
  Real.sqrt (slopeSquared r J n : ℝ)

theorem arithmeticSlope_pos
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    0 < arithmeticSlope r J n := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast slopeSquared_pos r J n hcost

theorem arithmeticSlope_sq
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    arithmeticSlope r J n ^ 2 = (slopeSquared r J n : ℝ) := by
  apply Real.sq_sqrt
  exact_mod_cast (slopeSquared_pos r J n hcost).le

/-- A supplied real square root gives the native QQRH cutoff exactly. -/
theorem native_slopeCutoff_of_squaredSlope
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n)
    (m : ℝ) (hm : m ^ 2 = (slopeSquared r J n : ℝ)) :
    LanglandsAssembly.slopeCutoff m = 1 - 2 * (score r J n : ℝ) := by
  have hrat := cutoffSquared_slopeSquared r J n hcost
  unfold cutoffSquared at hrat
  rw [LanglandsAssembly.slopeCutoff, hm]
  exact_mod_cast hrat

theorem native_slopeCutoff_arithmeticSlope
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    LanglandsAssembly.slopeCutoff (arithmeticSlope r J n) =
      1 - 2 * (score r J n : ℝ) :=
  native_slopeCutoff_of_squaredSlope r J n hcost
    (arithmeticSlope r J n) (arithmeticSlope_sq r J n hcost)

theorem adjacentCheck_iff_arithmeticSlope_sq
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) (hcost : 0 < cost r J n) :
    AdjacentCheck r B J n ↔ (B : ℝ) < arithmeticSlope r J n ^ 2 := by
  rw [adjacentCheck_iff_squaredSlope r B J n hcost,
    arithmeticSlope_sq r J n hcost]
  constructor <;> intro h <;> exact_mod_cast h

/-- A finite certificate above M squared gives an arithmetic slope above M. -/
theorem arithmeticSlope_gt_of_adjacentCheck
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) (hcost : 0 < cost r J n)
    (M : ℝ) (hM : 0 ≤ M) (hB : M ^ 2 ≤ (B : ℝ))
    (hc : AdjacentCheck r B J n) : M < arithmeticSlope r J n := by
  have hsq := (adjacentCheck_iff_arithmeticSlope_sq r B J n hcost).mp hc
  have hpos := arithmeticSlope_pos r J n hcost
  by_contra hn
  have hle : arithmeticSlope r J n ≤ M := le_of_not_gt hn
  have hprod : 0 ≤ (M - arithmeticSlope r J n) * (M + arithmeticSlope r J n) :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hM hpos.le)
  nlinarith only [hsq, hB, hprod]

def CofinalArithmeticSlopes (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ J n : ℕ, M < arithmeticSlope r J n

theorem cofinalArithmeticSlopes_of_adjacentAdmission
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n)
    (h : AdjacentAdmission r) : CofinalArithmeticSlopes r := by
  intro M hM
  obtain ⟨B, hB⟩ := exists_nat_gt (M ^ 2)
  have hBposR : (0 : ℝ) < (B : ℝ) := lt_of_le_of_lt (sq_nonneg M) hB
  have hBpos : 0 < B := by exact_mod_cast hBposR
  obtain ⟨J, n, hc⟩ := h B (by omega)
  exact ⟨J, n, arithmeticSlope_gt_of_adjacentCheck
    r B J n (hcost J n) M hM.le hB.le hc⟩

theorem adjacentAdmission_of_cofinalArithmeticSlopes
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n)
    (h : CofinalArithmeticSlopes r) : AdjacentAdmission r := by
  intro B hB
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hM : (0 : ℝ) < (B : ℝ) + 1 := by linarith only [hB0]
  obtain ⟨J, n, hs⟩ := h ((B : ℝ) + 1) hM
  refine ⟨J, n, (adjacentCheck_iff_arithmeticSlope_sq r B J n (hcost J n)).mpr ?_⟩
  have hpos := arithmeticSlope_pos r J n (hcost J n)
  have hs1 : 1 < arithmeticSlope r J n := by linarith only [hB0, hs]
  have hprod : 0 < arithmeticSlope r J n * (arithmeticSlope r J n - 1) :=
    mul_pos hpos (sub_pos.mpr hs1)
  nlinarith only [hs, hprod]

theorem ADJACENT_ADMISSION_IFF_COFINAL_ARITHMETIC_SLOPES
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n) :
    AdjacentAdmission r ↔ CofinalArithmeticSlopes r :=
  ⟨cofinalArithmeticSlopes_of_adjacentAdmission r hcost,
    adjacentAdmission_of_cofinalArithmeticSlopes r hcost⟩

/-- Native QQRH is downward closed in the slope; this uses its literal wedge. -/
theorem nativeQQRH_mono {m M : ℝ} (hmM : m ≤ M)
    (h : LanglandsAssembly.QQRH M) : LanglandsAssembly.QQRH m := by
  intro s hs0 hs1 hwedge
  exact h s hs0 hs1 (lt_of_lt_of_le hwedge
    (mul_le_mul_of_nonneg_right hmM (abs_nonneg _)))

/-- Explicit cofinal sampling receiver for the actual native QQRH predicate. -/
theorem allSlopeQQRH_of_cofinalSlopeQQRH
    (h : LanglandsAssembly.CofinalSlopeQQRH) : LanglandsAssembly.AllSlopeQQRH := by
  intro M hM
  obtain ⟨m, hMm, hm⟩ := h M hM
  exact nativeQQRH_mono hMm hm

/-- A certificate must include both the arithmetic check and native QQRH
at the associated slope; neither field is supplied by the other. -/
def QQRHCertifiedAdmission (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J n : ℕ,
    AdjacentCheck r B J n ∧ LanglandsAssembly.QQRH (arithmeticSlope r J n)

theorem adjacentAdmission_of_qqrhCertifiedAdmission
    (r : ℕ → ℕ → ℚ) (h : QQRHCertifiedAdmission r) : AdjacentAdmission r := by
  intro B hB
  obtain ⟨J, n, hc, hq⟩ := h B hB
  exact ⟨J, n, hc⟩

theorem cofinalSlopeQQRH_of_qqrhCertifiedAdmission
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n)
    (h : QQRHCertifiedAdmission r) : LanglandsAssembly.CofinalSlopeQQRH := by
  intro M hM
  obtain ⟨B, hB⟩ := exists_nat_gt (M ^ 2)
  have hBposR : (0 : ℝ) < (B : ℝ) := lt_of_le_of_lt (sq_nonneg M) hB
  have hBpos : 0 < B := by exact_mod_cast hBposR
  obtain ⟨J, n, hc, hq⟩ := h B (by omega)
  have hMs := arithmeticSlope_gt_of_adjacentCheck
    r B J n (hcost J n) M hM.le hB.le hc
  exact ⟨arithmeticSlope r J n, hMs.le, hq⟩

theorem allSlopeQQRH_of_qqrhCertifiedAdmission
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n)
    (h : QQRHCertifiedAdmission r) : LanglandsAssembly.AllSlopeQQRH :=
  allSlopeQQRH_of_cofinalSlopeQQRH
    (cofinalSlopeQQRH_of_qqrhCertifiedAdmission r hcost h)

/-- This is a conjunction identity, not an arithmetic-admission/RH equivalence. -/
theorem QQRH_CERTIFIED_ADMISSION_IFF_ADMISSION_AND_ALL_SLOPE_QQRH
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n) :
    QQRHCertifiedAdmission r ↔
      AdjacentAdmission r ∧ LanglandsAssembly.AllSlopeQQRH := by
  constructor
  · intro h
    exact ⟨adjacentAdmission_of_qqrhCertifiedAdmission r h,
      allSlopeQQRH_of_qqrhCertifiedAdmission r hcost h⟩
  · rintro ⟨ha, hq⟩ B hB
    obtain ⟨J, n, hc⟩ := ha B hB
    exact ⟨J, n, hc, hq (arithmeticSlope r J n) (arithmeticSlope_pos r J n (hcost J n))⟩

/-- Optional transport to literal RH takes only an equivalence proof.
Unlike QQRHIdentification, this argument does not assert all-slope QQRH. -/
theorem QQRH_CERTIFIED_ADMISSION_IFF_ADMISSION_AND_RH
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n)
    (hident : _root_.RiemannHypothesis ↔ LanglandsAssembly.AllSlopeQQRH) :
    QQRHCertifiedAdmission r ↔ AdjacentAdmission r ∧ _root_.RiemannHypothesis := by
  rw [QQRH_CERTIFIED_ADMISSION_IFF_ADMISSION_AND_ALL_SLOPE_QQRH r hcost]
  constructor
  · rintro ⟨ha, hq⟩
    exact ⟨ha, hident.mpr hq⟩
  · rintro ⟨ha, hRH⟩
    exact ⟨ha, hident.mp hRH⟩

def NativeQQRHOnArithmeticSlopes (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ J n : ℕ, LanglandsAssembly.QQRH (arithmeticSlope r J n)

/-- Under arithmetic admission, native QQRH on these cofinal samples is
equivalent to native QQRH at every positive real slope. -/
theorem NATIVE_QQRH_ON_ARITHMETIC_SLOPES_IFF_ALL_SLOPE_QQRH
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n)
    (ha : AdjacentAdmission r) :
    NativeQQRHOnArithmeticSlopes r ↔ LanglandsAssembly.AllSlopeQQRH := by
  constructor
  · intro hq
    apply allSlopeQQRH_of_qqrhCertifiedAdmission r hcost
    intro B hB
    obtain ⟨J, n, hc⟩ := ha B hB
    exact ⟨J, n, hc, hq J n⟩
  · intro hq J n
    exact hq (arithmeticSlope r J n) (arithmeticSlope_pos r J n (hcost J n))

/-- The two conclusions retain their two explicit sources: arithmetic
admission gives irrationality; native QQRH sampling gives all-slope QQRH. -/
theorem irrational_and_allSlopeQQRH_of_qqrhCertifiedAdmission
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (h : QQRHCertifiedAdmission r) :
    Irrational alpha ∧ LanglandsAssembly.AllSlopeQQRH := by
  have hc : ∀ J n : ℕ, 0 < cost r J n :=
    fun J n => cost_pos alpha r hpos hhalf J n
  obtain ⟨ha, hq⟩ :=
    (QQRH_CERTIFIED_ADMISSION_IFF_ADMISSION_AND_ALL_SLOPE_QQRH r hc).mp h
  exact ⟨irrational_of_adjacent_admission alpha r hpos hhalf ha, hq⟩

/-- Uniform odd-zeta receiver. The native conclusion is shared, while the
arithmetic certificate provider is supplied separately at every weight. -/
theorem ALL_ODD_ZETA_IRRATIONAL_AND_ALL_SLOPE_QQRH_OF_UNIFORM_CERTIFIED_ADMISSION
    (r : ℕ → ℕ → ℕ → ℚ)
    (hpos : ∀ k : ℕ, 1 ≤ k → PositiveErrors (oddZeta k) (r k))
    (hhalf : ∀ k : ℕ, 1 ≤ k → HalfContraction (oddZeta k) (r k))
    (hcert : ∀ k : ℕ, 1 ≤ k → QQRHCertifiedAdmission (r k)) :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ∧ LanglandsAssembly.AllSlopeQQRH := by
  constructor
  · intro k hk
    exact (irrational_and_allSlopeQQRH_of_qqrhCertifiedAdmission
      (oddZeta k) (r k) (hpos k hk) (hhalf k hk) (hcert k hk)).1
  · exact (irrational_and_allSlopeQQRH_of_qqrhCertifiedAdmission
      (oddZeta 1) (r 1) (hpos 1 (by omega)) (hhalf 1 (by omega))
      (hcert 1 (by omega))).2

end AttackOnZeta.UniformAdjacentQQRHAttachment
