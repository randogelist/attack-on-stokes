import FRONTIER_PRIME.Spine.Aggregate
import DedekindRH.Statement

/-! Literal Dedekind hypothesis and the effective estimate needed in the split sieve.
No research axiom module is imported. The open implication is separated from
the line law, and the density 1/φ(lcm(d,e)) is fixed in advance. -/
noncomputable section
namespace FrontierPrime

/-- The project statement includes existence of the continuation. -/
abbrev CX_DedekindGRH : Prop := TheEndOfRH.ALL_FIELD_DEDEKIND_RH

/-- Its splitting field is Q(ζ_m, 2^(1/m), ζ_d). -/
def kummerPolynomial (m d : ℕ) : Polynomial ℚ :=
  (Polynomial.X ^ m - Polynomial.C 2) * (Polynomial.X ^ d - 1)

/-- The smaller family of fields used in the paper proof. -/
def KummerLaw : Prop :=
  ∀ m d : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ d → Squarefree d → Nat.Coprime d m →
    ∀ (K : Type) [Field K] [NumberField K],
      Polynomial.IsSplittingField ℚ K (kummerPolynomial m d) →
      TheEndOfRH.DedekindFieldRH K

theorem kummer_of_dedekind (h : CX_DedekindGRH) : KummerLaw := by
  intro m d hm he hd hs hc K instF instN hsplit
  exact h K

def eligible (X m : ℕ) : Prop := 2 ≤ m ∧ m ≤ topM X ∧ 2 ∣ m

def splitDensity (d e : ℕ) : ℝ := ((Nat.lcm d e).totient : ℝ)⁻¹

def splitScale (X m : ℕ) : ℝ :=
  (X : ℝ) / (Real.log (X : ℝ) * (m.totient : ℝ))

def splitSize (X m : ℕ) : ℝ := ((splitRange X m).card : ℝ)

def goodIndex (m J d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ J ∧ Squarefree d ∧ Nat.Coprime d m

/-- Distribution of candidate primes q=mr+1 before sieving r for primality.
The residual uses the actual candidate count as its normalizing mass. -/
def SplitProgressions : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m →
      splitSize X m ≤ B * splitScale X m ∧
      ∀ J : ℕ, 1 ≤ J → J^20 ≤ X →
      ∀ d e : ℕ, goodIndex m J d → goodIndex m J e →
      (J : ℝ)^4 * |residual (splitRange X m) id (splitSize X m)
        splitDensity d e| ≤ B * splitCost X m

/-- Finite one-dimensional weight construction. Independent of the zero law. -/
def SplitWeights : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m → ∃ p : Plan X,
      (∀ d ∈ p.D, goodIndex m p.level d) ∧
      splitScale X m * sieveForm p.D p.w splitDensity ≤ A * splitCost X m

theorem split_rows_of_progressions (hs : SplitWeights) (hd : SplitProgressions) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → 4 ≤ Real.log (X : ℝ) →
      ∀ m : ℕ, eligible X m → ((splitRow X m).card : ℝ) ≤ C * splitCost X m := by
  obtain ⟨A,hA,N,h⟩ := hs
  obtain ⟨B,hB,M,k⟩ := hd
  have ha : 0 < A := by linarith
  refine ⟨2 * (B*A), by positivity, max N M, ?_⟩
  intro X hx hl m hmem
  obtain ⟨p,hgood,hm⟩ := h X ((le_max_left _ _).trans hx) m hmem
  obtain ⟨hy,he⟩ := k X ((le_max_right _ _).trans hx) m hmem
  have hc : 0 ≤ splitCost X m :=
    mul_nonneg (unitCost_nonneg hl _) (price_nonneg _)
  have hy0 : 0 ≤ splitSize X m := Nat.cast_nonneg _
  have hb : B * splitCost X m ≤ B*A * splitCost X m :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hA) hc
  have hmain : splitSize X m * sieveForm p.D p.w splitDensity ≤
      B * A * splitCost X m := by
    rcases le_total 0 (sieveForm p.D p.w splitDensity) with hsg | hsg
    · calc
        _ ≤ (B * splitScale X m) * sieveForm p.D p.w splitDensity :=
          mul_le_mul_of_nonneg_right hy hsg
        _ = B * (splitScale X m * sieveForm p.D p.w splitDensity) := mul_assoc _ _ _
        _ ≤ B * (A * splitCost X m) := mul_le_mul_of_nonneg_left hm hB.le
        _ = _ := (mul_assoc _ _ _).symm
    · exact (mul_nonpos_of_nonneg_of_nonpos hy0 hsg).trans
        ((mul_nonneg hB.le hc).trans hb)
  rw [mul_assoc (2 : ℝ) (B*A)]
  apply p.upper (split_subset X m) (fun _ ht => split_survives p ht) hy0 hmain
  apply p.error ((mul_nonneg hB.le hc).trans hb)
  intro d hd' e he'
  exact (he p.level p.level_pos p.size d e (hgood d hd') (hgood e he')).trans hb

end FrontierPrime
end
