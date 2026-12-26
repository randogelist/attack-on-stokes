import Spine.SunOddTest
import Spine.SunOddTrial

/-! Approximation by odd polynomial trials lets us use the first eigenvalue
of a single interval to prove a bound for the logarithmic potential. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def sunLogEnergy (d a : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ x in sunOddDomain d a, sunOddTest d a w x * sunOddPotential d a w x

/-- Only convergence of the two scalar pairings with the potential is needed. -/
def SunOddApprox (d a : ℝ) (w : ℝ → ℝ) : Prop :=
  ∃ P : ℕ → TrigPoly,
    (∀ n x, trigEval (P n) (-x) = -trigEval (P n) x) ∧
    (∀ n, IntegrableOn (fun x => sunOddTest d a w x * trigEval (P n) x)
      (sunOddDomain d a)) ∧
    Tendsto (fun n => ∫ x in sunOddDomain d a, sunOddTest d a w x * trigEval (P n) x)
      atTop (𝓝 (sunLogEnergy d a w)) ∧
    Tendsto (fun n => dirichletEnergy (P n)) atTop (𝓝 (Real.pi * sunLogEnergy d a w))

private theorem sunDual_young {S : Set ℝ} {w v : ℝ → ℝ}
    (hw : IntegrableOn (fun x => w x ^ 2) S)
    (hv : IntegrableOn (fun x => v x ^ 2) S)
    (hi : IntegrableOn (fun x => w x * v x) S) (k : ℝ) :
    2*k * (∫ x in S, w x * v x) ≤
      k^2 * (∫ x in S, w x ^ 2) + ∫ x in S, v x ^ 2 := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hw.const_mul (k^2)) hv]
  refine integral_mono (hi.const_mul (2*k)) ((hw.const_mul (k^2)).add hv) ?_
  intro x
  change 2*k * (w x * v x) ≤ k^2 * w x ^ 2 + v x ^ 2
  linarith only [sq_nonneg (k * w x - v x)]

theorem sun_odd_trial_bound {d a s k : ℝ} (hd : 0 ≤ d)
    (hs : 0 < s) (ha : a ≤ s) (hπ : s < Real.pi) (hk : 0 < k)
    (hl : Real.pi ≤ k * steklovEig 1 (Ioo (Real.pi-s) (Real.pi+s)))
    {w : ℝ → ℝ} (hi : SunOddIntegrable d a w)
    (p : TrigPoly) (ho : ∀ x : ℝ, trigEval p (-x) = -trigEval p x)
    (hp : IntegrableOn (fun x => sunOddTest d a w x * trigEval p x) (sunOddDomain d a)) :
    Real.pi * (2*k * (∫ x in sunOddDomain d a, sunOddTest d a w x * trigEval p x)) ≤
      Real.pi * (k^2 * ∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2) +
      k * dirichletEnergy p := by
  have hsub : sunOddDomain d a ⊆ Ioo (-s) s := by
    rintro x (hx | hx)
    · exact ⟨by linarith [hx.1], hx.2.trans_le ha⟩
    · exact ⟨(neg_le_neg ha).trans_lt hx.1, by linarith [hx.2]⟩
  let W := sunOddTest d a w
  let V := trigEval p
  have hv : IntegrableOn (fun x => V x ^ 2) (Ioo (-s) s) :=
    ((analyticOnNhd_trigEval p).continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm := setIntegral_mono_set hv
    (Eventually.of_forall (fun x => sq_nonneg (V x))) (Eventually.of_forall (fun _ hx => hsub hx))
  have hb := sun_odd_trial_lower hs hπ p ho
  have hn : 0 ≤ ∫ x in Ioo (-s) s, V x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hl' := mul_le_mul_of_nonneg_right hl hn
  rw [mul_assoc] at hl'
  have hlast := hl'.trans (mul_le_mul_of_nonneg_left hb hk.le)
  have hy := sunDual_young (w := W) (v := V) hi.square (hv.mono_set hsub) hp k
  refine (mul_le_mul_of_nonneg_left hy Real.pi_pos.le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm Real.pi_pos.le).trans hlast)

theorem sun_odd_bound_of_approx {d a s k : ℝ} (hd : 0 ≤ d)
    (hs : 0 < s) (ha : a ≤ s) (hπ : s < Real.pi) (hk : 0 < k)
    (hl : Real.pi ≤ k * steklovEig 1 (Ioo (Real.pi-s) (Real.pi+s)))
    {w : ℝ → ℝ} (hi : SunOddIntegrable d a w) (hA : SunOddApprox d a w) :
    SunOddBound d a w k := by
  obtain ⟨P, ho, hp, hL, hE⟩ := hA
  let B := ∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2
  have hub (n : ℕ) := sun_odd_trial_bound hd hs ha hπ hk hl hi (P n) (ho n) (hp n)
  have hc : Tendsto (fun _ : ℕ => Real.pi * (k^2 * B)) atTop (𝓝 (Real.pi * (k^2 * B))) :=
    tendsto_const_nhds
  have hlim := le_of_tendsto_of_tendsto ((hL.const_mul (2*k)).const_mul Real.pi)
    (hc.add (hE.const_mul k)) (Eventually.of_forall hub)
  change sunLogEnergy d a w ≤ k * B
  apply le_of_mul_le_mul_left _ (mul_pos Real.pi_pos hk)
  linarith only [hlim]

#print axioms sun_odd_bound_of_approx

end SteklovOdd
