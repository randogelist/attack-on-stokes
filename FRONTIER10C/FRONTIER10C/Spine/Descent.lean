import FRONTIER10C.Spine.Gap
import FRONTIER10C.Spine.Dominance

/-! E08. A dominant variable in a putative relation gives a lower-degree relation. -/
set_option autoImplicit false
open Filter Topology
namespace FRONTIER10C
namespace Descent
open MvPolynomial
open Dominance

variable {s : ℕ}

theorem derivative_nonzero (P : MvPolynomial (Fin s) ℚ) (i : Fin s) (hi : i ∈ P.vars) :
    pderiv i P ≠ 0 := by
  obtain ⟨d,hd,hdi⟩ := (mem_vars_iff_mem_support i).mp hi
  have he : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdi))
  let m := d - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = d := tsub_add_cancel_of_le he
  intro hz
  have h := coeff_pderiv (i := i) P m
  rw [hz, coeff_zero, hm] at h
  have hp : (m i : ℚ) + 1 ≠ 0 := by positivity
  apply mul_ne_zero (mem_support_iff.mp hd) hp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using h.symm

theorem derivative_lt (P : MvPolynomial (Fin s) ℚ) (i : Fin s) (hi : i ∈ P.vars) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hpos : 0 < P.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have hv := vars_eq_empty_iff_eq_C.mpr hc
    rw [hv] at hi
    exact Finset.notMem_empty _ hi
  refine lt_of_le_of_lt (b := P.totalDegree - 1) ?_ (by omega)
  rw [totalDegree]
  refine Finset.sup_le ?_
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single i 1 ∈ P.support :=
    mem_support_iff.mpr (fun h => hc (by rw [h, zero_mul]))
  have ht := le_totalDegree hm'
  have he : (m + Finsupp.single i 1).sum (fun _ e => e) =
      m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)]
  rw [he] at ht
  exact Nat.le_sub_one_of_lt ht

/-- Prove the normalized polynomial difference formula by the product rule. -/
theorem first_variation (x : Fin s → ℝ) (y : ℕ → Fin s → ℝ)
    (r : ℕ → ℝ) (i : Fin s)
    (hy : ∀ j, Tendsto (fun n => y n j) atTop (𝓝 (x j)))
    (hr : ∀ j, Tendsto (fun n => (x j - y n j) / r n) atTop
      (𝓝 (if j = i then 1 else 0)))
    (P : MvPolynomial (Fin s) ℚ) :
    Tendsto (fun n => (aeval x P - aeval (y n) P) / r n) atTop
      (𝓝 (aeval x (pderiv i P))) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, sub_self, zero_div, pderiv_C, map_zero]
    exact tendsto_const_nhds
  | add p q hp hq =>
    simp only [map_add]
    apply (hp.add hq).congr'
    filter_upwards with n
    ring
  | mul_X p j hp =>
    have hj : Tendsto (fun n => (x j - y n j) / r n) atTop
        (𝓝 (aeval x (pderiv i (X j : MvPolynomial (Fin s) ℚ)))) := by
      by_cases he : j = i
      · subst j
        have hi := hr i
        rw [if_pos (rfl : i = i)] at hi
        rw [pderiv_X_self, map_one]
        exact hi
      · simpa only [pderiv_X_of_ne he, map_zero, if_neg he] using hr j
    simp only [pderiv_mul, map_add, map_mul, aeval_X]
    apply ((hp.mul (hy j)).add (hj.const_mul (aeval x p))).congr'
    filter_upwards with n
    ring

/-- Only coordinates used by P vary. Freezing the others is essential if
the finite ambient tuple contains a faster or slower unused coordinate. -/
theorem derivative_relation (hb : PrefixLowerBound) (u : Fin s → Label)
    (hu : Function.Injective u) (P : MvPolynomial (Fin s) ℚ)
    (hn : P.vars.Nonempty)
    (hz : aeval (fun i => value (u i).2.val (u i).1) P = 0) :
    ∃ i ∈ P.vars, aeval (fun j => value (u j).2.val (u j).1) (pderiv i P) = 0 := by
  obtain ⟨i,hi,hlead⟩ := leader u hu P.vars hn
  let x (j : Fin s) := value (u j).2.val (u j).1
  let b (n : ℕ) (j : Fin s) := prefixValue n (u j).2.val (u j).1
  let y (n : ℕ) (j : Fin s) := if j ∈ P.vars then b n j else x j
  have he (n : ℕ) : aeval (y n) P = aeval (b n) P := by
    refine hom_congr_vars (p₁ := P) (p₂ := P)
      (f₁ := (aeval (y n) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℝ).toRingHom)
      (f₂ := (aeval (b n) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℝ).toRingHom) ?_ ?_ rfl
    · refine RingHom.ext fun a => ?_
      change aeval (y n) (C (a : ℚ)) = aeval (b n) (C a)
      exact (aeval_C (y n) (a : ℚ)).trans (aeval_C (b n) a).symm
    · intro j hj _
      change aeval (y n) (X j : MvPolynomial (Fin s) ℚ) =
        aeval (b n) (X j : MvPolynomial (Fin s) ℚ)
      rw [aeval_X, aeval_X]
      exact if_pos hj
  have hy (j : Fin s) : Tendsto (fun n => y n j) atTop (𝓝 (x j)) := by
    by_cases hj : j ∈ P.vars
    · simpa only [y, if_pos hj, b, x] using prefix_tends (u j).2 (u j).1
    · simp only [y, if_neg hj]
      exact tendsto_const_nhds
  have hr (j : Fin s) : Tendsto (fun n => (x j - y n j) / R (u i) n) atTop
      (𝓝 (if j = i then 1 else 0)) := by
    by_cases hj : j ∈ P.vars
    · have hq : Tendsto (fun n => R (u j) n / R (u i) n) atTop
          (𝓝 (if j = i then 1 else 0)) := by
        by_cases hji : j = i
        · subst j
          rw [if_pos rfl]
          refine tendsto_const_nhds.congr' (Eventually.of_forall ?_)
          intro n
          exact (div_self (pos (u i) n).ne').symm
        · rw [if_neg hji]
          exact hlead j hj hji
      apply hq.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn'
      have hsum : b n j + R (u j) n = x j :=
        Gap.prefix_add_tail (u j).2 (u j).1 hn'
      have hdiff : x j - y n j = R (u j) n := by
        change x j - (if j ∈ P.vars then b n j else x j) = _
        rw [if_pos hj, ← hsum, add_sub_cancel_left]
      exact congrArg (fun z : ℝ => z / R (u i) n) hdiff.symm
    · have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp only [y, if_neg hj, if_neg hji, sub_self, zero_div]
      exact tendsto_const_nhds
  have hg : ∀ᶠ n in atTop, aeval (b n) P = 0 :=
    gap_vanish hb s P (fun j => (u j).1) (fun j => (u j).2) hz
  have hx : aeval x P = 0 := hz
  have hlim := first_variation x y (R (u i)) i hy hr P
  refine ⟨i, hi, tendsto_nhds_unique hlim ?_⟩
  apply (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds).congr'
  filter_upwards [hg] with n h
  change (0 : ℝ) = (aeval x P - aeval (y n) P) / R (u i) n
  rw [hx, he n, h, sub_self, zero_div]

theorem finite_independence (hb : PrefixLowerBound) (u : Fin s → Label)
    (hu : Function.Injective u) :
    AlgebraicIndependent ℚ (fun i => value (u i).2.val (u i).1) := by
  apply algebraicIndependent_iff.mpr
  intro P
  refine (measure (fun Q : MvPolynomial (Fin s) ℚ => Q.totalDegree)).wf.induction
    (C := fun Q => aeval (fun j => value (u j).2.val (u j).1) Q = 0 → Q = 0) P ?_
  · intro P ih hz
    by_cases hn : P.vars.Nonempty
    · obtain ⟨i,hi,hz'⟩ := derivative_relation hb u hu P hn hz
      exact False.elim (derivative_nonzero P i hi
        (ih (pderiv i P) (derivative_lt P i hi) hz'))
    · have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
      rw [he, aeval_C] at hz
      have h0 : coeff 0 P = 0 := (algebraMap ℚ ℝ).injective (hz.trans (map_zero (algebraMap ℚ ℝ)).symm)
      rw [he, h0, map_zero]

end Descent

theorem e08_of_lower_bound (hb : PrefixLowerBound) : E08 := by
  unfold E08
  apply algebraicIndependent_iff.mpr
  intro P hp
  obtain ⟨s,u,hu,Q,hQ⟩ := MvPolynomial.exists_fin_rename P
  rw [hQ, MvPolynomial.aeval_rename] at hp
  have hz : Q = 0 := (Descent.finite_independence hb u hu).eq_zero_of_aeval_eq_zero Q hp
  rw [hQ, hz, map_zero]

end FRONTIER10C
