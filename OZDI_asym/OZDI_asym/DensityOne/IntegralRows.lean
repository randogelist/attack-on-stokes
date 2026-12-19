import OZDI_asym.DensityOne.WeightRows
import OZDI_asym.DensityOne.Monomials

/-! Integral monomial rows on a finite set of offsets. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- Use the integral coefficient before passage to complex jet values. -/
theorem integral_weight_rows {A : Finset ℕ} {t s T : ℕ} {U : ℝ} (P : ℕ → IntTest)
    (hs : 8 ≤ s) (hu : 1 ≤ U) (ht : (T : ℝ) ≤ U)
    (hc : (monoCols t).card ≤ s) (hA : A.card = s ^ s)
    (u : ℕ → ℕ) (hinj : Set.InjOn u (↑A : Set ℕ)) (huT : ∀ i ∈ A, u i ≤ T)
    (hne : ∀ i ∈ A, ∃ j ∈ monoCols t, monoRow (P i) j ≠ 0)
    (hh : ∀ i ∈ A, complexHeight (liftTest (P i)) ≤ Real.exp U) :
    ∃ (w : ℕ → ℂ) (z : ℕ → ℕ → ℂ), (∃ j ∈ monoCols t, ‖w j‖ = 1) ∧
      (∀ n < s, ∀ l ∈ Finset.range (n + 1), ∀ j ∈ monoCols t,
        (∑ i ∈ A, z n i * ((point l : ℂ) ^ u i * monoRow (P i) j)) =
          if l = n then w j else 0) ∧
      ∀ n < s, (∑ i ∈ A, ‖z n i‖) ≤ Real.exp (U * (s : ℝ) ^ 4) := by
  classical
  choose c hcast using fun (i j : ℕ) => monoRow_int (P i) j
  let a (i : A) (j : monoCols t) : ℝ := c i.val j.val
  have he (i : A) (j : monoCols t) : monoRow (P i.val) j.val = (a i j : ℂ) := by
    rw [hcast, show a i j = (c i.val j.val : ℝ) from rfl, Complex.ofReal_intCast]
  have hι : Fintype.card ↥(monoCols t) ≤ s := by simpa using hc
  have hsize : s ^ Fintype.card ↥(monoCols t) ≤ Fintype.card ↥A := by
    rw [Fintype.card_coe, Fintype.card_coe, hA]
    exact pow_le_pow_right₀ (by omega : 1 ≤ s) hc
  have hn (i : A) : ∃ j : monoCols t, a i j ≠ 0 := by
    obtain ⟨j, hj, hj'⟩ := hne i i.property
    refine ⟨⟨j,hj⟩, ?_⟩
    intro hz
    apply hj'
    exact (he i ⟨j,hj⟩).trans (by rw [hz, Complex.ofReal_zero])
  have ha (i : A) (j : monoCols t) : |a i j| ≤ Real.exp U := by
    have h := (monoRow_bound (P i.val) j.val).trans (hh i i.property)
    rw [he i j, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  obtain ⟨w, hw, hrows⟩ := real_weight_rows hs hu ht hι hsize
    (fun i : A => u i.val)
    (fun i j h => Subtype.ext (hinj i.property j.property h)) (fun i => huT i i.property)
    a hn ha (fun i j => ⟨c i.val j.val,rfl⟩)
  choose z hz hb using hrows
  let w' (j : ℕ) : ℂ := if h : j ∈ monoCols t then (w ⟨j,h⟩ : ℂ) else 0
  let z' (n i : ℕ) : ℂ :=
    if h : n < s then if k : i ∈ A then (z ⟨n,h⟩ ⟨i,k⟩ : ℂ) else 0 else 0
  have hez (n : ℕ) (hn : n < s) (i : A) :
      z' n i.val = (z ⟨n,hn⟩ i : ℂ) := by simp [z', hn, i.property]
  refine ⟨w', z', ?_, ?_, ?_⟩
  · obtain ⟨j,hj⟩ := hw
    exact ⟨j.val, j.property, by simp [w', j.property, hj]⟩
  · intro n hn' l hl j hj
    let l' : Fin (n+1) := ⟨l,Finset.mem_range.mp hl⟩
    rw [← Finset.sum_attach]
    change (∑ i : A, z' n i.val * ((point l : ℂ) ^ u i.val * monoRow (P i.val) j)) = _
    have hv (i : A) : monoRow (P i.val) j = (a i ⟨j,hj⟩ : ℂ) := he i ⟨j,hj⟩
    have hz' := congrArg (fun x : ℝ => (x : ℂ)) (hz ⟨n,hn'⟩ l' ⟨j,hj⟩)
    simp only [hez n hn', hv, w', dif_pos hj]
    simpa only [l', Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero] using hz'
  · intro n hn'
    rw [← Finset.sum_attach]
    change (∑ i : A, ‖z' n i.val‖) ≤ _
    simp only [hez n hn', Complex.norm_real, Real.norm_eq_abs]
    exact hb ⟨n,hn'⟩

end Secondgen.Admission.OZDIAsym.DensityOne

end
