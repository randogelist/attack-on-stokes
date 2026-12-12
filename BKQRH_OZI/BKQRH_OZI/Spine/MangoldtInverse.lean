import BKQRH_OZI.Spine.VonMangoldt

/-!
A sufficient inverse estimate for the prime cancellation step. The estimate
is an explicit proof obligation. No conjecture is declared here.

For a fixed degree and mass threshold, a large twisted sum must put a
bounded positive multiple of the leading coefficient within K/X of an
integer. The rate K/X is enough at all degrees. An irrational coefficient
stays a positive distance from every integer for each of those finitely
many multiples.
-/

noncomputable section
namespace BKQ
open Filter
open ArithmeticFunction hiding log id
open scoped Topology

def twistedMangoldt (Q : Polynomial ℝ) (X : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 0 X, (Λ n : ℂ) * phaseChar 1 (Q.eval (n : ℝ))) / (X : ℂ)

def multipleGap (α : ℝ) (q : ℕ) : ℝ :=
  |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|

def MangoldtInverse : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
    ∀ᶠ X : ℕ in atTop, ∀ Q : Polynomial ℝ, Q.natDegree = d →
      ε ≤ ‖twistedMangoldt Q X‖ →
        ∃ q ∈ Finset.Icc 1 K, multipleGap Q.leadingCoeff q ≤ (K : ℝ) / X

theorem irrational_excludes_bounded_multiples (α : ℝ) (ha : Irrational α) (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ Finset.Icc 1 K, (K : ℝ) / X < multipleGap α q := by
  have ht : Tendsto (fun X : ℕ => (K : ℝ) / X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (show Tendsto (fun X : ℕ => (X : ℝ)⁻¹) atTop (𝓝 0) from
        tendsto_inv_atTop_nhds_zero_nat).const_mul (K : ℝ)
  refine (eventually_all_finset (Finset.Icc 1 K)).mpr ?_
  intro q hq
  have hpos : 0 < q := (Finset.mem_Icc.mp hq).1
  have hg : 0 < multipleGap α q :=
    abs_pos.mpr (sub_ne_zero.mpr ((ha.natCast_mul hpos.ne').ne_int _))
  exact ht.eventually (gt_mem_nhds hg)

/-- The lower coefficients can even vary with the cutoff. -/
theorem twistedMangoldt_uniform (hi : MangoldtInverse)
    (Q : ℕ → Polynomial ℝ) (d : ℕ) (hd : 0 < d) (α : ℝ) (ha : Irrational α)
    (hdeg : ∀ X, (Q X).natDegree = d) (hlc : ∀ X, (Q X).leadingCoeff = α) :
    Tendsto (fun X => twistedMangoldt (Q X) X) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, hK⟩ := hi d hd ε hε
  filter_upwards [hK, irrational_excludes_bounded_multiples α ha K] with X hb hx
  rw [dist_zero_right]
  by_contra! h
  obtain ⟨q, hq, hg⟩ := hb (Q X) (hdeg X) h
  rw [hlc X] at hg
  exact (not_lt.mpr hg) (hx q hq)

theorem mangoldtPolynomialWeyl_of_inverse (hi : MangoldtInverse) :
    MangoldtPolynomialWeyl := by
  intro Q hd ha
  exact twistedMangoldt_uniform hi (fun _ => Q) Q.natDegree hd Q.leadingCoeff ha
    (fun _ => rfl) (fun _ => rfl)

end BKQ
end
