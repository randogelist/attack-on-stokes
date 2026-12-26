import Spine.SunDual
import Mathlib.Tactic.FieldSimp

/-! The partial sine expansion of the odd potential is an admissible
polynomial. Its energy and its pairing with the signed density are
exact multiples of the same scalar partial sum. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def sunSineMoment (S : Set ℝ) (W : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in S, W x * Real.sin (((i+1 : ℕ) : ℝ) * x)

noncomputable def sunSineSum (S : Set ℝ) (W : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (sunSineMoment S W i)^2 / ((i+1 : ℕ) : ℝ)

theorem sun_sine_polynomial {S : Set ℝ} {W : ℝ → ℝ}
    (hi : IntegrableOn W S) (N : ℕ) :
    ∃ p : TrigPoly, (∀ x, trigEval p (-x) = -trigEval p x) ∧
      IntegrableOn (fun x => W x * trigEval p x) S ∧
      (∫ x in S, W x * trigEval p x) = sunSineSum S W N ∧
      dirichletEnergy p = Real.pi * sunSineSum S W N := by
  let c (i : ℕ) := sunSineMoment S W i / ((i+1 : ℕ) : ℝ)
  let a : ℕ →₀ ℝ := Finsupp.onFinset (Finset.range N) (fun i => if i < N then c i else 0)
    (fun i h => Finset.mem_range.mpr (by by_contra hn; simp [hn] at h))
  have hs : a.support ⊆ Finset.range N := by
    intro i hi'
    have hh := Finsupp.mem_support_iff.mp hi'
    by_contra hn
    have hn' : ¬ i < N := fun h => hn (Finset.mem_range.mpr h)
    simp [a, Finsupp.onFinset_apply, hn'] at hh
  have ha (i : ℕ) (h : i ∈ Finset.range N) : a i = c i := by
    simp only [a, Finsupp.onFinset_apply, if_pos (Finset.mem_range.mp h)]
  let p : TrigPoly := (0, a)
  have he (x : ℝ) : trigEval p x =
      ∑ i ∈ Finset.range N, a i * Real.sin (((i+1 : ℕ) : ℝ) * x) := by
    simp only [p, trigEval, Finsupp.sum_zero_index, zero_add]
    exact Finsupp.sum_of_support_subset a hs
      (fun i b => b * Real.sin (((i+1 : ℕ) : ℝ) * x)) (by simp)
  have hw (i : ℕ) : IntegrableOn (fun x => W x * Real.sin (((i+1 : ℕ) : ℝ)*x)) S := by
    have hc : Continuous (fun x : ℝ => Real.sin (((i+1 : ℕ) : ℝ)*x)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact Integrable.mul_bdd (c := 1) hi hc.aestronglyMeasurable
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))
  have hf (x : ℝ) : W x * trigEval p x =
      ∑ i ∈ Finset.range N, a i * (W x * Real.sin (((i+1 : ℕ) : ℝ)*x)) := by
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [he, mul_neg, Real.sin_neg, Finset.sum_neg_distrib]
  · simp only [hf]
    exact integrable_finsetSum _ (fun i _ => (hw i).const_mul (a i))
  · simp only [hf]
    rw [integral_finsetSum _ (fun i _ => (hw i).const_mul (a i))]
    refine Finset.sum_congr rfl ?_
    intro i h
    rw [integral_const_mul, ha i h]
    change sunSineMoment S W i / ((i+1 : ℕ) : ℝ) * sunSineMoment S W i =
      sunSineMoment S W i ^ 2 / ((i+1 : ℕ) : ℝ)
    ring
  · simp only [p, dirichletEnergy, Finsupp.sum_zero_index, zero_add]
    rw [Finsupp.sum_of_support_subset a hs (fun i b => ((i+1 : ℕ) : ℝ) * b ^ 2) (by simp)]
    refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
    intro i h
    rw [ha i h]
    unfold c
    have hpos : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    field_simp

theorem sun_approx_of_sine_limit {d a : ℝ} {w : ℝ → ℝ}
    (hi : IntegrableOn (sunOddTest d a w) (sunOddDomain d a))
    (ht : Tendsto (sunSineSum (sunOddDomain d a) (sunOddTest d a w)) atTop
      (𝓝 (sunLogEnergy d a w))) : SunOddApprox d a w := by
  choose P ho hP h₁ h₂ using fun N => sun_sine_polynomial hi N
  exact ⟨P, ho, hP, ht.congr' (Eventually.of_forall fun n => (h₁ n).symm),
    (ht.const_mul Real.pi).congr' (Eventually.of_forall fun n => (h₂ n).symm)⟩

/-- Only one-sided approximation of the scalar logarithmic energy is used. -/
def SunSineExhaustion (d a : ℝ) (w : ℝ → ℝ) : Prop :=
  IntegrableOn (sunOddTest d a w) (sunOddDomain d a) ∧
  ∀ r : ℝ, r < sunLogEnergy d a w →
    ∃ N : ℕ, r < sunSineSum (sunOddDomain d a) (sunOddTest d a w) N

theorem sun_exhaustion_of_sine_limit {d a : ℝ} {w : ℝ → ℝ}
    (hi : IntegrableOn (sunOddTest d a w) (sunOddDomain d a))
    (ht : Tendsto (sunSineSum (sunOddDomain d a) (sunOddTest d a w)) atTop
      (𝓝 (sunLogEnergy d a w))) : SunSineExhaustion d a w :=
  ⟨hi, fun _ hr => (ht.eventually (eventually_gt_nhds hr)).exists⟩

theorem sun_odd_bound_of_sine {d a s k : ℝ} (hd : 0 ≤ d)
    (hs : 0 < s) (ha : a ≤ s) (hπ : s < Real.pi) (hk : 0 < k)
    (hl : Real.pi ≤ k * steklovEig 1 (Ioo (Real.pi-s) (Real.pi+s)))
    {w : ℝ → ℝ} (hi : SunOddIntegrable d a w) (hA : SunSineExhaustion d a w) :
    SunOddBound d a w k := by
  change sunLogEnergy d a w ≤ k * ∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2
  by_contra! h
  obtain ⟨N, hN⟩ := hA.2 _ h
  obtain ⟨p, ho, hp, h₁, h₂⟩ := sun_sine_polynomial hA.1 N
  have hb := sun_odd_trial_bound hd hs ha hπ hk hl hi p ho hp
  rw [h₁, h₂] at hb
  have hlt := mul_lt_mul_of_pos_left hN (mul_pos Real.pi_pos hk)
  linarith only [hb, hlt]

#print axioms sun_odd_bound_of_sine
#print axioms sun_sine_polynomial
#print axioms sun_approx_of_sine_limit

end SteklovOdd
