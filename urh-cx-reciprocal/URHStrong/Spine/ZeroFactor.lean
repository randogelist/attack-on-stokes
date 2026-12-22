import URHStrong.Spine.AnalyticRow

/-!
Remove the full multiplicity of the proposed zero from the paired row.
The identity is local at w. Away from w ordinary division extends the factor.
-/
set_option autoImplicit false
noncomputable section
namespace URHStrong.Exclusion
open Filter
open scoped Topology

private theorem factor {r : Row} (hr : Regular r) {w : ℂ}
    (hw : w ∈ rightDomain) (hzero : r.G w = 0) :
    ∃ (n : ℕ) (L : ℂ → ℂ), DifferentiableOn ℂ L rightDomain ∧
      L w ≠ 0 ∧ ∀ z, paired r z = (z-w)^(n+1) * L z := by
  classical
  have hf := paired_diff hr
  have ha := hf.analyticOnNhd right_open
  have hnot : ¬ ∀ᶠ z in 𝓝 w, paired r z = 0 := by
    intro he
    have hc : IsPreconnected rightDomain :=
      (Complex.convex_halfSpace_re_gt (1/2)).isPreconnected
    have ht := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hw he
    exact paired_ne hr (node_far 0) (ht (far_right (node_far 0)))
  have hw0 : paired r w = 0 := by simp [paired, hzero]
  obtain ⟨m, g, hg, hne, he⟩ :=
    (ha w hw).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  simp only [smul_eq_mul] at he
  cases m with
  | zero =>
    have h := he.self_of_nhds
    rw [hw0, pow_zero, one_mul] at h
    exact (hne h.symm).elim
  | succ n =>
    let L : ℂ → ℂ := fun z => if z = w then g w else paired r z / (z-w)^(n+1)
    have hL : L =ᶠ[𝓝 w] g := by
      filter_upwards [he] with z hz
      by_cases h : z = w
      · subst z
        simp [L]
      · simp only [L, if_neg h, hz]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))
    refine ⟨n, L, ?_, by rw [hL.self_of_nhds]; exact hne, ?_⟩
    · intro z hz
      by_cases h : z = w
      · subst z
        exact (hg.differentiableAt.hasDerivAt.congr_of_eventuallyEq hL).differentiableAt.differentiableWithinAt
      · have heq : L =ᶠ[𝓝 z] fun t => paired r t / (t-w)^(n+1) := by
          filter_upwards [isOpen_compl_singleton.mem_nhds
            (show z ∈ ({w} : Set ℂ)ᶜ from h)] with t ht
          exact if_neg (show t ≠ w from ht)
        have hd : DifferentiableAt ℂ (fun t => paired r t / (t-w)^(n+1)) z :=
          (hf.differentiableAt (right_open.mem_nhds hz)).div
            (((hasDerivAt_id' z).differentiableAt.sub_const w).pow (n+1))
            (pow_ne_zero _ (sub_ne_zero.mpr h))
        exact (hd.hasDerivAt.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
    · intro z
      by_cases h : z = w
      · subst z
        simp [hw0]
      · simp only [L, if_neg h]
        rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero (n+1) (sub_ne_zero.mpr h))]

/-- A and B are holomorphic on the entire right half-plane. -/
theorem zero_factor {r : Row} (hr : Regular r) {w : ℂ}
    (hw : w ∈ rightDomain) (hzero : r.G w = 0) :
    ∃ A B : ℂ → ℂ, DifferentiableOn ℂ A rightDomain ∧
      DifferentiableOn ℂ B rightDomain ∧ A w ≠ 0 ∧ B w = 0 ∧
      ∀ z ∈ far, A z = B z * (q r z / (z+5)^2) := by
  obtain ⟨n, L, hL, hne, heq⟩ := factor hr hw hzero
  let A : ℂ → ℂ := fun z => ((n+1 : ℕ) : ℂ) * L z + (z-w) * deriv L z
  let B : ℂ → ℂ := fun z => 2 * (z-w) * L z * (z+5)^2
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) rightDomain := differentiableOn_id
  have hs : DifferentiableOn ℂ (fun z : ℂ => z-w) rightDomain :=
    hid.sub (differentiableOn_const w)
  have ht : DifferentiableOn ℂ (fun z : ℂ => z+5) rightDomain :=
    hid.add (differentiableOn_const (5:ℂ))
  refine ⟨A, B, ?_, ?_, ?_, by simp [B], ?_⟩
  · exact ((differentiableOn_const ((n+1 : ℕ) : ℂ)).mul hL).add (hs.mul (hL.deriv right_open))
  · exact (((differentiableOn_const (2:ℂ)).mul hs).mul hL).mul (ht.pow 2)
  · have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa only [A, sub_self, zero_mul, add_zero] using mul_ne_zero hn hne
  · intro z hz
    have hx : HasDerivAt (fun t : ℂ => t-w) 1 z := (hasDerivAt_id' z).sub_const w
    have hl := (hL.differentiableAt (right_open.mem_nhds (far_right hz))).hasDerivAt
    have hprod : paired r =ᶠ[𝓝 z] (fun t => (t-w)^(n+1)) * L :=
      Eventually.of_forall heq
    have hd : deriv (paired r) z = (z-w)^n * A z := by
      rw [(((hx.fun_pow (n+1)).mul hl).congr_of_eventuallyEq hprod).deriv]
      simp only [A, Nat.add_sub_cancel]
      ring
    have hp := paired_ne hr hz
    have h5 : z+5 ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      change 4 < z.re at hz
      norm_num at hh
      linarith
    unfold B q
    rw [mul_assoc (2 * (z-w) * L z), mul_comm ((z+5)^2),
      div_mul_cancel₀ _ (pow_ne_zero 2 h5), ← mul_div_assoc]
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hp)).mpr
    rw [hd, heq z]
    ring

end URHStrong.Exclusion
end
