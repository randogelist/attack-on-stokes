import PreLean.Spine.Admission.PAHVRBRThirdTerm
import PreLean.Spine.Admission.PAHVRBRExactRow
import PreLean.Spine.Admission.PAHVRBRDiagonalTest

/-!
# Exact and finite observations along a moving sequence of multipliers

The product rule separates the original gradient and the new partial.
The exact and finite binomial responses then have the same main term
with an absolute difference tending to zero.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

/-- The exact prime-power sum with the original gradient. -/
def brExact (p : Poly) (N : ℕ) : ℂ := ahvrBinomial p.vars p N

/-- Use the same stage for the multiplier index selection and the response. -/
def brTrace (k : ℕ → ℕ) (p : Poly) (N : ℕ) : ℂ :=
  brExact (brCentered (k N) * p) N

theorem brExact_mul (A p : Poly) (N : ℕ) :
    brExact (A * p) N = evalP A * brExact p N + evalP p * brExact A N := by
  let I := (A * p).vars ∪ (p.vars ∪ A.vars)
  have h₁ : (A * p).vars ⊆ I := Finset.subset_union_left
  have h₂ : p.vars ⊆ I := Finset.subset_union_left.trans Finset.subset_union_right
  have h₃ : A.vars ⊆ I := Finset.subset_union_right.trans Finset.subset_union_right
  simp only [brExact, ahvrBinomial, ahvrResponseSeq_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [← PFunctional_eq_vars I _ h₁, ← PFunctional_eq_vars I _ h₂,
    ← PFunctional_eq_vars I _ h₃, PFunctional_mul]
  ring

theorem brTrace_of_relation {p : Poly} (hp : Relation p) (k : ℕ → ℕ) (N : ℕ) :
    brTrace k p N = evalP (brCentered (k N)) * brExact p N :=
  ahvrBinomial_mul_vars _ p hp N

/-- Exact recovery on the moving support, with absolute error tending to zero. -/
theorem brTrace_error (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => brTrace k p N - (Real.log 2 : ℂ) * evalP p * (5 / 4 : ℂ) ^ N)
      atTop (𝓝 0) := by
  have hold := (brCentered_two_pow k hk).mul (ahvrBinomial_div_two_pow p.vars p)
  have ht := hold.add ((brExactRow_limit k hk).const_mul (evalP p))
  rw [zero_mul, mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  rw [brTrace, brExact_mul]
  unfold brExact
  rw [mul_comm ((2 : ℂ) ^ N), mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0))]
  ring

theorem brTrace_finite_error (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => brTrace k p N - brRead (brCentered (k N) * p) N) atTop (𝓝 0) := by
  have ht := (brTrace_error p k hk).sub (brRead_diagonal_error p k hk)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  ring

/-- A limit criterion with no relation hypothesis in the observation. -/
theorem brTrace_zero_iff (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (brTrace k p) atTop (𝓝 0) ↔ Relation p := by
  constructor
  · intro ht
    by_contra hp
    have hz := (ht.sub (brTrace_finite_error p k hk)).norm
    simp only [sub_sub_cancel, sub_zero, norm_zero] at hz
    obtain ⟨N, hb, hs⟩ := (((brRead_diagonal_atTop p hp k hk).eventually_gt_atTop 1).and
      (hz.eventually (gt_mem_nhds zero_lt_one))).exists
    exact (not_lt.mpr hb.le) hs
  · intro hp
    simpa only [(relation_iff_eval_eq_zero p).mp hp, mul_zero, zero_mul, sub_zero] using
      brTrace_error p k hk

/-- On a transverse relation the first surviving prime power and the term
at 3 of the centered value jointly determine the leading coefficient. -/
theorem brTrace_leading {p : Poly} (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ n : ℕ, IsPrimePow (n + 1) ∧ mangoldtBeta p.vars p n ≠ 0 ∧
      Tendsto (fun N => brTrace k p N /
        ((4 / 9 : ℂ) ^ (k N) * ((1 + point n : ℝ) : ℂ) ^ N))
        atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p n)) := by
  obtain ⟨n, hn, hb, ht⟩ := ahvrBinomial_growth p.vars p hg
  refine ⟨n, hn, hb, ((brCentered_third_term.comp hk.tendsto_atTop).mul ht).congr' ?_⟩
  filter_upwards with N
  rw [brTrace_of_relation hp, brExact, Function.comp_apply, div_mul_div_comm]

end Secondgen.Admission
