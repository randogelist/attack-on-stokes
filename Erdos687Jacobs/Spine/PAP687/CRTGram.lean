import Mathlib

/-!
PAP-687 prelean: exact centered CRT Gram entry.

The finite population and residue-hit predicates are abstract.
This module proves the algebraic four-term centering identity;
the arithmetic estimate for the simultaneous CRT class is
separate.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {S : Type*} [Fintype S]

/-- Indicator of a proposition, viewed as a complex number. -/
noncomputable def cIndicator (P : Prop) [Decidable P] : ℂ :=
  if P then 1 else 0

/-- Centered indicator associated with one residue condition. -/
noncomputable def centeredHit
    (P : Prop) [Decidable P] (density : ℝ) : ℂ :=
  cIndicator P - (density : ℂ)

/-- Sum of a centered indicator over a finite population. -/
def centeredHitSum
    (hit : S → Prop) [DecidablePred hit] (density : ℝ) : ℂ :=
  ∑ n : S, centeredHit (hit n) density

/-- Exact expansion of the product of two centered hit indicators. -/
theorem centeredHit_product_expand
    (P Q : Prop) [Decidable P] [Decidable Q]
    (a b : ℝ) :
    centeredHit P a * centeredHit Q b =
      cIndicator P * cIndicator Q
        - (a : ℂ) * cIndicator Q
        - (b : ℂ) * cIndicator P
        + (a : ℂ) * (b : ℂ) := by
  unfold centeredHit
  push_cast
  ring

/-- Exact finite Gram entry in terms of joint and marginal hit counts. -/
def centeredGramEntry
    (hitP hitQ : S → Prop) [DecidablePred hitP] [DecidablePred hitQ]
    (a b : ℝ) : ℂ :=
  ∑ n : S, centeredHit (hitP n) a * centeredHit (hitQ n) b

/-- The Gram entry is the joint count minus both centered marginals
plus the independent-density term. -/
theorem centeredGramEntry_expand
    (hitP hitQ : S → Prop) [DecidablePred hitP] [DecidablePred hitQ]
    (a b : ℝ) :
    centeredGramEntry hitP hitQ a b =
      (∑ n : S, cIndicator (hitP n) * cIndicator (hitQ n))
      - (a : ℂ) * (∑ n : S, cIndicator (hitQ n))
      - (b : ℂ) * (∑ n : S, cIndicator (hitP n))
      + (Fintype.card S : ℂ) * (a : ℂ) * (b : ℂ) := by
  classical
  unfold centeredGramEntry
  simp_rw [centeredHit_product_expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp [mul_assoc, mul_left_comm, mul_comm]

end Erdos687Jacobs.Spine.PAP687
