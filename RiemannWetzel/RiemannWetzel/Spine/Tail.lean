import RiemannWetzel.Spine.Products

/-! BX04. Extracting a finite block leaves a holomorphic nonvanishing tail on the band. -/
noncomputable section
namespace RiemannWetzel.Spectrum
open Filter Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D : Spectrum} {b : Config}

private theorem restore_tail (x : ℂ) : 1 + (x - 1) = x := by ring

theorem subproduct (hb : D.Box b) (S : Set ℕ) (z : ℂ) :
    Multipliable (fun i : S => D.factor b z i) := by
  simpa only [restore_tail] using
    (multipliable_one_add_of_summable (f := fun i : S => D.factor b z i - 1)
      ((D.factor_summable hb z).subtype S))

theorem subproduct_entire (hb : D.Box b) (S : Set ℕ) :
    Differentiable ℂ (fun z => ∏' i : S, D.factor b z i) := by
  intro z
  let R := ‖z-half‖ + 1
  have hm : z ∈ Metric.ball half R := by simp [Metric.mem_ball, R, dist_eq_norm]
  have h := Summable.hasProdLocallyUniformlyOn_one_add (K := Metric.ball half R)
    (f := fun (i : S) z => D.factor b z i - 1) Metric.isOpen_ball ((D.majorant R).subtype S)
    (Filter.Eventually.of_forall fun i z hz => by
      have hz' : ‖z-half‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (D.factor_estimate hb z i).trans
        (mul_le_mul_of_nonneg_right
          (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz'.le 2) le_rfl)
          (inv_nonneg.mpr (D.a_pos i).le)))
    (fun i => by unfold factor; fun_prop)
  simp only [restore_tail] at h
  have hprod : DifferentiableOn ℂ (fun y => ∏' i : S, D.factor b y i) (Metric.ball half R) :=
    h.differentiableOn
      (.of_forall fun I => by
        simpa [Finset.prod_fn] using
          (show DifferentiableOn ℂ (fun y => ∏ i ∈ I, D.factor b y i) (Metric.ball half R) from
            DifferentiableOn.fun_finsetProd (f := fun (i : S) y => D.factor b y i) (u := I)
              (fun i _ => by unfold factor; fun_prop)))
      Metric.isOpen_ball
  exact hprod.differentiableAt (Metric.isOpen_ball.mem_nhds hm)

theorem subproduct_ne (hb : D.Box b) (S : Set ℕ) (z : ℂ)
    (hn : ∀ i ∈ S, D.factor b z i ≠ 0) : (∏' i : S, D.factor b z i) ≠ 0 := by
  have hh (i : S) : 1 + (D.factor b z i - 1) ≠ 0 := by
    rw [restore_tail]
    exact hn i i.property
  simpa only [restore_tail] using
    tprod_one_add_ne_zero_of_summable hh ((D.factor_summable hb z).subtype S)

theorem extract_block (hb : D.Box b) (B : Finset ℕ) (s : ℂ) :
    D.curve b s = (xi half * ∏' i : ↥((↑B : Set ℕ)ᶜ), D.factor b s i) *
      ∏ i ∈ B, D.factor b s i := by
  have h := Multipliable.tprod_mul_tprod_compl (f := D.factor b s) (s := (↑B : Set ℕ))
    (subproduct hb _ s) (subproduct hb _ s)
  rw [Finset.tprod_subtype'] at h
  rw [curve, ← h]
  ring

theorem split_prefix (hb : D.Box b) {T : ℝ} {k : ℕ} (ht : T < D.g k) :
    ∃ A : Fn, Differentiable ℂ A ∧ (∀ s : ℂ, 0 < s.im → s.im ≤ T → A s ≠ 0) ∧
      D.curve b = (fun s => A s * ∏ i ∈ Finset.range k, D.factor b s i) := by
  let S := (↑(Finset.range k) : Set ℕ)ᶜ
  refine ⟨fun s => xi half * ∏' i : S, D.factor b s i,
    (differentiable_const _).mul (subproduct_entire hb S), ?_,
    funext (extract_block hb (Finset.range k))⟩
  intro s hpos hs
  refine mul_ne_zero xi_half_ne (subproduct_ne hb S s ?_)
  intro i hi
  have hki : k ≤ i := le_of_not_gt fun hl => hi (Finset.mem_range.mpr hl)
  have hlt : s.im < D.g i := hs.trans_lt (ht.trans_le (D.sorted hki))
  have hsq : s.im ^ 2 < b i := by
    apply lt_of_lt_of_le _ (hb i).1
    unfold a
    nlinarith
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (D.den_pos i).ne')
  intro hz
  have hr := congrArg Complex.re hz
  simp [half, pow_two, Complex.mul_re] at hr
  nlinarith [sq_nonneg (s.re - 1/2)]

end RiemannWetzel.Spectrum
end
