import MMSMPhysical.LocalNative.Deterministic.main

/-!
Differentiation of a covariant bilinear map, with separate frequency
cutoffs for the inputs and output. Only finite-band orbits are differentiated.
-/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift
open Band Translation
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

/-- Iterating the bounded Bessel multiplier on one band gives every order. -/
theorem band_core (M : Chart d Ω) (n : ℕ) (x : M.X) : E M n x ∈ M.smoothCore := by
  intro m
  induction m generalizing x with
  | zero =>
    refine ⟨E M n x, ?_⟩
    exact .of_forall fun k => by simp [Chart.higherRaw]
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih (B M n x)
    rw [nested M (le_refl n)] at hy
    refine ⟨y, ?_⟩
    filter_upwards [hy,b_ae M n x,e_ae M n x] with k hk hb he
    rw [hk]
    simp only [Chart.higherRaw,hb,he,pow_succ,mul_smul]
    by_cases h : M.bessel k ≤ n <;> simp [cut,weight,h]

private theorem lower_cut (n : ℕ) (x : M.X) :
    M.lower (E M n x) = E M n (M.lower x) := lower_comm M (cut M n) x

private theorem band_first (n : ℕ) (x : M.X) :
    M.higher 1 (E M n (M.lower x)) = E M n x := by
  rw [← lower_cut n x]
  refine M.encode_eq (M.higherRaw 1 (M.lower (E M n x))) (E M n x) ?_
  filter_upwards [M.lower_ae (E M n x)] with k hk
  rw [Chart.higherRaw,hk,pow_one,smul_smul,mul_inv_cancel₀ (M.bessel_pos k).ne',one_smul]

private theorem op_origin (P : ProductFacts M) (x : M.X) : op P 0 x = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [op_ae P 0 x] with k hk
  rw [hk]
  simp [χ]

private theorem op_cut_lower (P : ProductFacts M) (n : ℕ) (a : Fin d → ℝ) (x : M.X) :
    op P a (E M n (M.lower x)) = E M n (M.lower (op P a x)) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [op_ae P a (E M n (M.lower x)),e_ae M n (M.lower x),M.lower_ae x,
    e_ae M n (M.lower (op P a x)),M.lower_ae (op P a x),op_ae P a x]
    with k h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆,smul_comm (χ M a k) ((cut M n).g k),
    smul_comm (χ M a k) ((M.bessel k)⁻¹)]

private theorem band_deriv (P : ProductFacts M) (n : ℕ) (h : Fin d → ℝ) (x : M.X) :
    HasDerivAt (fun t : ℝ => op P (t • h) (E M n (M.lower x)))
      (reducedOp P h (E M n x)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  have hd := orbit_deriv P (band_core M n (M.lower x)) 0
  apply (hd.comp_hasDerivAt_of_eq 0 ht (by simp)).congr_deriv
  change op P 0 (reducedOp P h (M.higher 1 (E M n (M.lower x)))) = _
  rw [op_origin,band_first]

/-- Check the product rule and derivative uniqueness before specializing
to the Fourier carrier. The two outer operators stay separate. -/
private theorem bilinear_curve_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →L[ℝ] X →L[ℝ] X) (A J : X →L[ℝ] X) (x y : X)
    {u v w : ℝ → X} {du dv dw : X}
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0) (hw : HasDerivAt w dw 0)
    (hx : u 0 = x) (hy : v 0 = y) (he : ∀ t, w t = A (J (F (u t) (v t)))) :
    dw = A (J (F du y + F x dv)) := by
  have hf : HasDerivAt (fun t => F (u t) (v t)) (F du (v 0) + F (u 0) dv) 0 :=
    (F.hasFDerivAt.comp_hasDerivAt 0 hu).clm_apply hv
  rw [hx, hy] at hf
  have eq : w = fun t => A (J (F (u t) (v t))) := funext he
  rw [eq] at hw
  exact hw.unique (A.hasFDerivAt.comp_hasDerivAt 0 (J.hasFDerivAt.comp_hasDerivAt 0 hf))

private theorem band_covariance (P : ProductFacts M)
    (F : M.X →L[ℝ] M.X →L[ℝ] M.X)
    (hF : ∀ a x y, F (op P a x) (op P a y) = op P a (F x y))
    (h : Fin d → ℝ) (x y : M.X) (m n : ℕ) :
    reducedOp P h (E M n (F (E M m (M.lower x)) (E M m (M.lower y)))) =
      E M n (M.lower (F (reducedOp P h (E M m x)) (E M m (M.lower y)) +
        F (E M m (M.lower x)) (reducedOp P h (E M m y)))) := by
  refine bilinear_curve_unique F (E M n) M.lower
    (E M m (M.lower x)) (E M m (M.lower y))
    (band_deriv P m h x) (band_deriv P m h y)
    (band_deriv P n h (F (E M m (M.lower x)) (E M m (M.lower y)))) ?_ ?_ ?_
  · simp only [zero_smul, op_origin]
  · simp only [zero_smul, op_origin]
  · intro t
    exact (op_cut_lower P n (t • h) (F (E M m (M.lower x)) (E M m (M.lower y)))).trans
      (congrArg (fun z => E M n (M.lower z))
        (hF (t • h) (E M m (M.lower x)) (E M m (M.lower y))).symm)

/-- Bounded first-order identity (18). First remove the output cutoff,
then the two input cutoffs. No smoothness of the output is assumed. -/
theorem reduced_covariance (P : ProductFacts M) (F : M.X →L[ℝ] M.X →L[ℝ] M.X)
    (hF : ∀ a x y, F (op P a x) (op P a y) = op P a (F x y))
    (h : Fin d → ℝ) (x y : M.X) :
    reducedOp P h (F (M.lower x) (M.lower y)) =
      M.lower (F (reducedOp P h x) (M.lower y) + F (M.lower x) (reducedOp P h y)) := by
  let R := reducedOp P h
  let f (p : M.X × M.X) := R (F (M.lower p.1) (M.lower p.2))
  let g (p : M.X × M.X) := M.lower (F (R p.1) (M.lower p.2) + F (M.lower p.1) (R p.2))
  have he (m : ℕ) : f (E M m x,E M m y) = g (E M m x,E M m y) := by
    let z := F (E M m (M.lower x)) (E M m (M.lower y))
    let w := M.lower (F (R (E M m x)) (E M m (M.lower y)) +
      F (E M m (M.lower x)) (R (E M m y)))
    have eq : R z = w := by
      apply tendsto_nhds_unique ((R.continuous.tendsto z).comp (Band.strong M z))
      exact (Band.strong M w).congr (fun n => (band_covariance P F hF h x y m n).symm)
    dsimp only [f,g]
    rw [lower_cut m x,lower_cut m y]
    exact eq
  have j₁ : Continuous (fun p : M.X × M.X => M.lower p.1) :=
    M.lower.continuous.comp continuous_fst
  have j₂ : Continuous (fun p : M.X × M.X => M.lower p.2) :=
    M.lower.continuous.comp continuous_snd
  have r₁ : Continuous (fun p : M.X × M.X => R p.1) := R.continuous.comp continuous_fst
  have r₂ : Continuous (fun p : M.X × M.X => R p.2) := R.continuous.comp continuous_snd
  have cf : Continuous f :=
    R.continuous.comp ((F.continuous.comp j₁).clm_apply j₂)
  have cg : Continuous g := M.lower.continuous.comp
    (((F.continuous.comp r₁).clm_apply j₂).add ((F.continuous.comp j₁).clm_apply r₂))
  have ht := (Band.strong M x).prodMk_nhds (Band.strong M y)
  exact tendsto_nhds_unique ((cf.tendsto (x,y)).comp ht)
    (((cg.tendsto (x,y)).comp ht).congr (fun m => (he m).symm))

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
