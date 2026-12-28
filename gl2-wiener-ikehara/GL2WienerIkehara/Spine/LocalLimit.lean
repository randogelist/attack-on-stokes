import KTheta6N.Spine.PNTA_Wiener

/-!
The real summand and complex cast calculation adapt the Apache-2.0
PrimeNumberTheoremAnd argument in KTheta6N.Spine.PNTA_Wiener
(auto_cheby_fourier_summable). Here an eventual bound suffices.
Taking limits of finite sums keeps the same bound at the edge.
-/

set_option autoImplicit false
noncomputable section

namespace GL2WienerIkehara
open Filter FourierTransform
open scoped Topology

/-- A positive Fourier weight passes a uniform bound to the edge of convergence. -/
theorem filtered_bound_at_one {f : ℕ → ℝ} {x B : ℝ} (ψ : CS 2 ℂ)
    (hpos : 0 ≤ f)
    (hf : ∀ σ : ℝ, 1 < σ → Summable (nterm (fun n => (f n : ℂ)) σ))
    (hψpos : ∀ y, 0 ≤ (𝓕 ψ.toFun y).re ∧ (𝓕 ψ.toFun y).im = 0)
    (hb : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      ‖∑' n : ℕ, LSeries.term (fun n => (f n : ℂ)) σ n *
        𝓕 ψ.toFun (1 / (2 * Real.pi) * Real.log (n / x))‖ ≤ B) :
    Summable (fun n : ℕ => f n / (n : ℝ) *
      (𝓕 ψ.toFun (1 / (2 * Real.pi) * Real.log (n / x))).re) ∧
    (∑' n : ℕ, f n / (n : ℝ) *
      (𝓕 ψ.toFun (1 / (2 * Real.pi) * Real.log (n / x))).re) ≤ B := by
  let y (n : ℕ) := 1 / (2 * Real.pi) * Real.log (n / x)
  let w (n : ℕ) := (𝓕 ψ.toFun (y n)).re
  let rt (σ : ℝ) (n : ℕ) := (if n = 0 then 0 else f n / (n : ℝ) ^ σ) * w n
  have hnn (σ : ℝ) (n : ℕ) : 0 ≤ rt σ n := by
    unfold rt
    apply mul_nonneg _ (hψpos (y n)).1
    split
    · exact le_rfl
    · exact div_nonneg (hpos n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have hsum (σ : ℝ) (hσ : 1 < σ) : Summable (rt σ) :=
    limiting_fourier_variant_lim1_aux (f := f) (x := x) ψ hpos hf hψpos σ hσ
  have hreal (σ : ℝ) :
      (∑' n : ℕ, LSeries.term (fun n => (f n : ℂ)) σ n * 𝓕 ψ.toFun (y n)) =
        Complex.ofReal (∑' n : ℕ, rt σ n) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    have hw : 𝓕 ψ.toFun (y n) = (w n : ℂ) := Complex.ext rfl (hψpos _).2
    by_cases hn : n = 0
    · simp [LSeries.term, rt, hn]
    have hp : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow (Nat.cast_nonneg n) σ).symm
    simp only [LSeries.term, rt, if_neg hn, hw, hp, Complex.ofReal_mul, Complex.ofReal_div]
  have hlim (n : ℕ) : Tendsto (fun σ => rt σ n) (𝓝[>] 1) (𝓝 (rt 1 n)) := by
    by_cases hn : n = 0
    · simp only [rt, if_pos hn]
      exact tendsto_const_nhds
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hi : Tendsto (fun σ : ℝ => σ) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun σ : ℝ => (n : ℝ) ^ σ) (𝓝[>] 1) (𝓝 ((n : ℝ) ^ (1 : ℝ))) :=
      tendsto_const_nhds.rpow hi (Or.inl hn'.ne')
    have hc : Tendsto (fun _ : ℝ => f n) (𝓝[>] 1) (𝓝 (f n)) := tendsto_const_nhds
    simp only [rt, if_neg hn]
    exact (hc.div hp (Real.rpow_pos_of_pos hn' _).ne').mul_const (w n)
  have hfinite (N : ℕ) : ∑ n ∈ Finset.range N, rt 1 n ≤ B := by
    refine le_of_tendsto (tendsto_finsetSum (Finset.range N) fun n _ => hlim n) ?_
    filter_upwards [hb, self_mem_nhdsWithin] with σ hσ hgt
    rw [hreal σ] at hσ
    calc
      _ ≤ ∑' n : ℕ, rt σ n := (hsum σ hgt).sum_le_tsum _ (fun n _ => hnn σ n)
      _ = (Complex.ofReal (∑' n : ℕ, rt σ n)).re := rfl
      _ ≤ B := (Complex.re_le_norm _).trans hσ
  have hs : Summable (rt 1) := summable_of_sum_range_le (c := B) (hnn 1) hfinite
  have edge : (fun n : ℕ => f n / (n : ℝ) *
      (𝓕 ψ.toFun (1 / (2 * Real.pi) * Real.log (n / x))).re) = rt 1 := by
    funext n
    by_cases hn : n = 0 <;> simp [rt, w, y, hn]
  rw [edge]
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hfinite)⟩

end GL2WienerIkehara
end
