import GL2WienerIkehara.Applications

/-! Recover the exact coefficients indexed by prime-power norms from the
eventual cutoff identity. A finite Dirichlet polynomial corrects the
initial coefficients and preserves all boundary residues. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Boundary GL2PairingData Filter

private theorem tail_eq {c d : ℕ → ℝ}
    (h : ∀ᶠ X in atTop, partialMean c X = partialMean d X) :
    ∃ N : ℕ, ∀ n ≥ N, c n = d n := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (max X 0)
  have sums (n : ℕ) (hn : N ≤ n) :
      (∑ j ∈ Finset.range n, c j) = ∑ j ∈ Finset.range n, d j := by
    have hbound : max X 0 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have hp : 0 < (n : ℝ) := (le_max_right X 0).trans_lt hbound
    have he := hX (n : ℝ) ((le_max_left X 0).trans hbound.le)
    have hf : ⌊(n : ℝ)⌋₊ = n :=
      le_antisymm (Nat.cast_le.mp (Nat.floor_le hp.le)) (Nat.le_floor le_rfl)
    simp only [partialMean, hf] at he
    simpa only [div_mul_cancel₀ _ hp.ne'] using congrArg (fun u : ℝ => u * (n : ℝ)) he
  refine ⟨N, fun n hn => ?_⟩
  have he := sums (n + 1) (hn.trans (Nat.le_succ n))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, sums n hn] at he
  exact add_left_cancel he

private def correction (c d : ℕ → ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, ((d n : ℂ) - (c n : ℂ)) *
    Complex.exp (-s * (Real.log ((n : ℝ) + 1) : ℂ))

private theorem correct_expansion {c d : ℕ → ℝ} {H : ℂ → ℂ} {N : ℕ}
    (hexp : Expansion c H) (he : ∀ n ≥ N, c n = d n) :
    Expansion d (fun s => H s + correction c d N s) := by
  intro s hs
  have h : HasSum (fun n : ℕ => ((d n : ℂ) - (c n : ℂ)) *
      Complex.exp (-s * (Real.log ((n : ℝ) + 1) : ℂ))) (correction c d N s) := by
    unfold correction
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hge : N ≤ n := le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt))
    rw [he n hge, sub_self, zero_mul]
  refine ((hexp s hs).add h).congr_fun ?_
  intro n
  ring

private theorem correction_pole (c d : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    PoleAt (correction c d N) t 0 := by
  have hd : Differentiable ℂ (correction c d N) := by
    unfold correction
    fun_prop
  refine ⟨correction c d N, hd.analyticAt (edge t), Eventually.of_forall ?_⟩
  intro z _
  simp

variable {V : Type*} {R : Places V} {f : V × ℕ → ℝ} {m : ℕ}

/-- Every eventual quadratic cutoff can be made exact without changing
the order function, even before proving any boundary nonvanishing. -/
theorem repair_preserving_order (S : SeriesFor R.mean f m) :
    ∃ A : GL2PairingData.Record R f m, A.order = S.order := by
  have h : ∀ᶠ X in atTop, partialMean S.coeff X = partialMean (grouped R f f) X := by
    filter_upwards [S.cutoff, eventually_ge_atTop (0 : ℝ)] with X he hX
    exact he.trans (grouped_cutoff R f f X hX).symm
  obtain ⟨N, he⟩ := tail_eq h
  refine ⟨⟨fun s => S.H s + correction S.coeff (grouped R f f) N s,
    S.order, correct_expansion S.expansion he, ?_, ?_⟩, rfl⟩
  · simpa only [add_zero] using
      pole_add S.origin (correction_pole S.coeff (grouped R f f) N 0)
  · intro t ht
    simpa only [add_zero] using
      pole_add (S.other t ht) (correction_pole S.coeff (grouped R f f) N t)

theorem repair (S : SeriesFor R.mean f m)
    (hz : ∀ t : ℝ, t ≠ 0 → S.order t = 0) :
    ∃ A : GL2PairingData.Record R f m, ∀ t : ℝ, t ≠ 0 → A.order t = 0 := by
  obtain ⟨A, hA⟩ := repair_preserving_order S
  exact ⟨A, by rw [hA]; exact hz⟩

end GL2RankinSelbergProducts
end
