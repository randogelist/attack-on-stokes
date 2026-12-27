import MMSMPhysical.LocalNative.Deterministic.main

/-!
BX01–02. Lift the ordered graph product by bounded operations on its two
arguments. Work with actual carrier representatives, even before proving
that the force belongs to the domain of every positive Bessel power.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open Deterministic Deterministic.Band
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

namespace Flux

/-- The output map is fixed at each output frequency. -/
private def out (M : Chart d Ω) (z : Ω) : Fiber d →L[ℝ] Fiber d :=
  outputWeight d M.bessel z • (productProjection (wave M z)).restrictScalars ℝ

private abbrev tr (M : Chart d Ω) := productTransport M M.bessel M.bessel

/-- Record integrability before combining the unprojected integrands. -/
private abbrev Rep (M : Chart d Ω) (x : M.X) (f : Ω → Ω → Fiber d) : Prop :=
  ∀ᵐ z ∂M.μ, Integrable (f z) M.μ ∧ x.val z = out M z (∫ w, f z w ∂M.μ)

private theorem rep_graph (P : ProductFacts M) (x y : M.X) :
    Rep M (graphFlux P x y) (tr M x y) := by
  filter_upwards [P.graphCase.integrable x y, graphFlux_ae P x y] with z hi he
  exact ⟨hi,he⟩

private theorem rep_add {x y : M.X} {f g : Ω → Ω → Fiber d}
    (hx : Rep M x f) (hy : Rep M y g) :
    Rep M (x+y) (fun z w => f z w + g z w) := by
  filter_upwards [hx,hy,Lp.coeFn_add x.val y.val] with z hf hg he
  refine ⟨hf.1.add hg.1,?_⟩
  change (x.val + y.val) z = _
  rw [he,Pi.add_apply,hf.2,hg.2,integral_add hf.1 hg.1,map_add]

private theorem rep_sub {x y : M.X} {f g : Ω → Ω → Fiber d}
    (hx : Rep M x f) (hy : Rep M y g) :
    Rep M (x-y) (fun z w => f z w - g z w) := by
  filter_upwards [hx,hy,Lp.coeFn_sub x.val y.val] with z hf hg he
  refine ⟨hf.1.sub hg.1,?_⟩
  change (x.val - y.val) z = _
  rw [he,Pi.sub_apply,hf.2,hg.2,integral_sub hf.1 hg.1,map_sub]

private theorem rep_sum {x : Fin d → M.X} {f : Fin d → Ω → Ω → Fiber d}
    (h : ∀ i, Rep M (x i) (f i)) (s : Finset (Fin d)) :
    Rep M (∑ i ∈ s, x i) (fun z w => ∑ i ∈ s, f i z w) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (E := Fiber d) (p := 2) (μ := M.μ)] with z hz
    refine ⟨integrable_zero Ω (Fiber d) M.μ,?_⟩
    change (0 : M.Full) z = _
    change (0 : M.Full) z = (0 : Fiber d) at hz
    rw [hz,integral_zero,map_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact rep_add (h i) ih

private theorem undo (M : Chart d Ω) (x : M.X) :
    ∀ᵐ z ∂M.μ, M.bessel z ^ 2 • (twice M x).val z = x.val z := by
  filter_upwards [M.lower_ae (M.lower x), M.lower_ae x] with z hu hv
  change M.bessel z ^ 2 • (M.lower (M.lower x)).val z = _
  rw [hu,hv,smul_smul (M.bessel z)⁻¹ (M.bessel z)⁻¹,smul_smul,← pow_two,← mul_pow,
    mul_inv_cancel₀ (M.bessel_pos z).ne',one_pow,one_smul]

private theorem cancel (M : Chart d Ω) (k : Ω) {x y : Fiber d}
    (h : M.bessel k ^ 2 • x = M.bessel k ^ 2 • y) : x = y := by
  have e := congrArg (fun v : Fiber d => (M.bessel k ^ 2)⁻¹ • v) h
  simpa only [smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 (M.bessel_pos k).ne'),one_smul]
    using e

private theorem rep_lift {x y : M.X} {f g : Ω → Ω → Fiber d}
    (hx : Rep M x f) (hy : Rep M y g)
    (h : ∀ z, ∀ᵐ w ∂M.μ, f z w = M.bessel z ^ 2 • g z w) :
    twice M x = y := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hx,hy,undo M x] with z hf hg he
  have e : x.val z = M.bessel z ^ 2 • y.val z := by
    rw [hf.2,hg.2,integral_congr_ae (h z),integral_smul,map_smul]
  exact cancel M z (he.trans e)

/-- Each translation multiplier is used after a lowering. -/
def axis (P : ProductFacts M) (i : Fin d) : M.X →L[ℝ] M.X :=
  (Translation.reducedOp P (Pi.single i 1)).comp M.lower

private theorem axis_ae (P : ProductFacts M) (i : Fin d) (x : M.X) :
    ∀ᵐ k ∂M.μ, (axis P i x).val k =
      (Complex.I * (M.k k i : ℂ)) • (twice M x).val k := by
  have h : ∀ᵐ k ∂M.μ, (axis P i x).val k =
      Translation.reduced M (Pi.single i 1) k • (M.lower x).val k :=
    Translation.reducedRaw_ae P (Pi.single i 1) (M.lower x).val
  filter_upwards [h,M.lower_ae (M.lower x)] with k ha hb
  have he : (∑ j, M.k k j * (Pi.single i (1 : ℝ) : Fin d → ℝ) j) = M.k k i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  change (axis P i x).val k = (Complex.I * (M.k k i : ℂ)) • (M.lower (M.lower x)).val k
  rw [ha,hb,← Complex.coe_smul,smul_smul,Translation.reduced,Translation.exponent,
    he,div_eq_mul_inv,Complex.ofReal_inv]

private theorem axis_comm (P : ProductFacts M) (i : Fin d) (x : M.X) :
    twice M (axis P i x) = axis P i (twice M x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [axis_ae P i x,axis_ae P i (twice M x),undo M (axis P i x),
    undo M (twice M x)] with k h₁ h₂ h₃ h₄
  apply cancel M k
  rw [h₃,h₁,h₂,smul_comm (M.bessel k ^ 2),h₄]

private theorem split_weight (P : ProductFacts M) (hw : Translation.AdditiveWave M)
    (z w : Ω) :
    M.bessel w ^ 2 + M.bessel (z-w) ^ 2 - 1 -
      ((∑ i, -(M.k w i * M.k (z-w) i)) + (∑ i, -(M.k w i * M.k (z-w) i))) =
      M.bessel z ^ 2 := by
  have e (k : Ω) : M.bessel k ^ 2 = 1 + ∑ j, M.k k j ^ 2 := by
    rw [Chart.bessel,Real.sq_sqrt (show 0 ≤ 1 + M.ρ k ^ 2 by positivity),
      ← P.radius,EuclideanSpace.norm_sq_eq]
    simp only [wave,PiLp.toLp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h : (∑ i, M.k z i ^ 2) =
      ∑ i, (M.k w i ^ 2 + M.k (z-w) i ^ 2 -
        (-(M.k w i * M.k (z-w) i) + -(M.k w i * M.k (z-w) i))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hw z w i]
    ring
  rw [e w,e (z-w),e z,h,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  ring

private theorem transport_scale {x y x' y' : M.X} {z w : Ω} {a b : ℂ}
    (ha : x'.val w = a • x.val w) (hb : y'.val (z-w) = b • y.val (z-w)) :
    tr M x' y' z w = (a*b) • tr M x y z w := by
  unfold tr productTransport
  rw [ha,hb,smul_comm (inputWeight d M.bessel w) a,
    smul_comm (inputWeight d M.bessel (z-w)) b,inner_smul_right,smul_smul,smul_smul]
  congr 1
  ring

private theorem transport_step (P : ProductFacts M) (hw : Translation.AdditiveWave M)
    (x y : M.X) (z : Ω) :
    ∀ᵐ w ∂M.μ,
      tr M x (twice M y) z w + tr M (twice M x) y z w - tr M (twice M x) (twice M y) z w -
        ((∑ i, tr M (axis P i x) (axis P i y) z w) +
         (∑ i, tr M (axis P i x) (axis P i y) z w)) =
       M.bessel z ^ 2 • tr M (twice M x) (twice M y) z w := by
  filter_upwards [undo M x,P.translates z _ (undo M y),
    ae_all_iff.mpr (fun i => axis_ae P i x),
    P.translates z _ (ae_all_iff.mpr (fun i => axis_ae P i y))] with w hx hy h₁ h₂
  let v := tr M (twice M x) (twice M y) z w
  have ha : tr M x (twice M y) z w = M.bessel w ^ 2 • v := by
    have hu : x.val w = ((M.bessel w ^ 2 : ℝ) : ℂ) • (twice M x).val w := by
      rw [Complex.coe_smul]; exact hx.symm
    simpa only [mul_one,Complex.coe_smul,v] using
      (transport_scale (M := M) (z := z) (w := w) (x := twice M x) (y := twice M y)
        (x' := x) (y' := twice M y) hu (one_smul ℂ ((twice M y).val (z-w))).symm)
  have hb : tr M (twice M x) y z w = M.bessel (z-w) ^ 2 • v := by
    have hv : y.val (z-w) = ((M.bessel (z-w) ^ 2 : ℝ) : ℂ) • (twice M y).val (z-w) := by
      rw [Complex.coe_smul]; exact hy.symm
    simpa only [one_mul,Complex.coe_smul,v] using
      (transport_scale (M := M) (z := z) (w := w) (x := twice M x) (y := twice M y)
        (x' := twice M x) (y' := y) (one_smul ℂ ((twice M x).val w)).symm hv)
  have hc (i : Fin d) : tr M (axis P i x) (axis P i y) z w =
      (-(M.k w i * M.k (z-w) i)) • v := by
    have eq : Complex.I * (M.k w i : ℂ) * (Complex.I * (M.k (z-w) i : ℂ)) =
        ((-(M.k w i * M.k (z-w) i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg,Complex.ofReal_mul,
        mul_mul_mul_comm,Complex.I_mul_I,neg_one_mul]
    rw [transport_scale (M := M) (z := z) (w := w) (x := twice M x) (y := twice M y)
      (x' := axis P i x) (y' := axis P i y) (h₁ i) (h₂ i),eq,Complex.coe_smul]
  change _ + _ - v - _ = M.bessel z ^ 2 • v
  simp only [ha,hb,hc,← Finset.sum_smul,← add_smul]
  rw [← split_weight P hw z w,sub_smul,sub_smul,one_smul]

/-- The expanded version of F(Ax,Cy)+F(Cx,Ay)−2∑ F(Tᵢx,Tᵢy),
where C = twice and A = 1−C/2. Keep the two copies of the sum explicit. -/
private def step (P : ProductFacts M) (F : M.X → M.X → M.X) (x y : M.X) : M.X :=
  F x (twice M y) + F (twice M x) y - F (twice M x) (twice M y) -
    ((∑ i, F (axis P i x) (axis P i y)) + (∑ i, F (axis P i x) (axis P i y)))

def lifted (P : ProductFacts M) : ℕ → M.X → M.X → M.X
  | 0 => fun x y => graphFlux P x y
  | m+1 => step P (lifted P m)

theorem one_step (P : ProductFacts M) (hw : Translation.AdditiveWave M) (x y : M.X) :
    twice M (lifted P 1 x y) = graphFlux P (twice M x) (twice M y) := by
  have hs := rep_sum (M := M)
    (x := fun i => graphFlux P (axis P i x) (axis P i y))
    (f := fun i => tr M (axis P i x) (axis P i y))
    (fun i => rep_graph P (axis P i x) (axis P i y)) Finset.univ
  have hu := rep_sub (rep_add (rep_graph P x (twice M y)) (rep_graph P (twice M x) y))
    (rep_graph P (twice M x) (twice M y))
  exact rep_lift (rep_sub hu (rep_add hs hs)) (rep_graph P (twice M x) (twice M y))
    (transport_step P hw x y)

theorem lower_lifted (P : ProductFacts M) (hw : Translation.AdditiveWave M)
    (m : ℕ) (x y : M.X) :
    twice M (lifted P (m+1) x y) = lifted P m (twice M x) (twice M y) := by
  induction m generalizing x y with
  | zero => exact one_step P hw x y
  | succ m ih =>
    change twice M (step P (lifted P (m+1)) x y) =
      step P (lifted P m) (twice M x) (twice M y)
    simp only [step,map_add,map_sub,map_sum,ih,axis_comm]

private theorem diff_sum {I : Set ℝ} {j : ℕ} (f : Fin d → ℝ → M.X)
    (h : ∀ i, ContDiffOn ℝ j (f i) I) (s : Finset (Fin d)) :
    ContDiffOn ℝ j (fun t => ∑ i ∈ s, f i t) I := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem lifted_smooth (P : ProductFacts M) {I : Set ℝ} {j : ℕ}
    (m : ℕ) {x y : ℝ → M.X} (hx : ContDiffOn ℝ j x I) (hy : ContDiffOn ℝ j y I) :
    ContDiffOn ℝ j (fun t => lifted P m (x t) (y t)) I := by
  induction m generalizing x y with
  | zero => exact ((graphFlux P).contDiff.comp_contDiffOn hx).clm_apply hy
  | succ m ih =>
    have cx := (twice M).contDiff.comp_contDiffOn hx
    have cy := (twice M).contDiff.comp_contDiffOn hy
    have hi := diff_sum (M := M) (I := I) (j := j)
      (fun i t => lifted P m (axis P i (x t)) (axis P i (y t)))
      (fun i => @ih _ _ ((axis P i).contDiff.comp_contDiffOn hx)
        ((axis P i).contDiff.comp_contDiffOn hy)) Finset.univ
    exact (((@ih _ _ hx cy).add (@ih _ _ cx hy)).sub (@ih _ _ cx cy)).sub (hi.add hi)

private theorem lower_order {x : M.X} (hx : x ∈ M.smoothCore) (m : ℕ) :
    twice M (M.higher (m+2) x) = M.higher m x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [undo M (M.higher (m+2) x),higher_spec M hx (m+2),higher_spec M hx m]
    with k h h₁ h₂
  apply cancel M k
  rw [h,h₁,h₂,Chart.higherRaw,Chart.higherRaw,smul_smul,pow_add,mul_comm]

/-- Supply each even representative directly. This definition has no
dependence on the graph equation or the time variable. -/
def rateOrder (P : ProductFacts M) (ν : MMSM.RealViscosity) (m : ℕ) (x : M.X) : M.X :=
  (-ν.val) • (M.higher (2*m+2) x - M.higher (2*m) x) -
    lifted P (m+1) (M.half (M.higher (2*m+2) x)) (M.half (M.higher (2*m+2) x))

theorem rate_zero (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hw : Translation.AdditiveWave M) {x : M.X} (hx : x ∈ M.smoothCore) :
    twice M (rateOrder P ν 0 x) = timeRHS P ν x := by
  have h : twice M (M.higher 2 x) = x := by
    simpa only [Chart.higher_zero] using lower_order hx 0
  have hs : twice M (M.half (M.higher 2 x)) = M.half x :=
    congrArg M.half h
  change twice M ((-ν.val) • (M.higher 2 x - M.higher 0 x) -
    lifted P 1 (M.half (M.higher 2 x)) (M.half (M.higher 2 x))) = _
  rw [map_sub,map_smul,map_sub,M.higher_zero,h,one_step P hw,hs,timeRHS]

theorem rate_next (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hw : Translation.AdditiveWave M) {x : M.X} (hx : x ∈ M.smoothCore) (m : ℕ) :
    twice M (rateOrder P ν (m+1) x) = rateOrder P ν m x := by
  have hs : twice M (M.half (M.higher (2*m+2+2) x)) =
      M.half (M.higher (2*m+2) x) := congrArg M.half (lower_order hx (2*m+2))
  unfold rateOrder
  rw [show 2*(m+1) = 2*m+2 by omega,map_sub,map_smul,map_sub,lower_order hx,
    lower_order hx,lower_lifted P hw,hs]

private theorem order_witness (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hw : Translation.AdditiveWave M) {x : M.X} (hx : x ∈ M.smoothCore) (m : ℕ) :
    (rateOrder P ν m x).val =ᵐ[M.μ] M.higherRaw (2*m) (rateOrder P ν 0 x) := by
  induction m with
  | zero =>
    filter_upwards with k
    simp [Chart.higherRaw]
  | succ m ih =>
    have e := undo M (rateOrder P ν (m+1) x)
    rw [rate_next P ν hw hx m] at e
    filter_upwards [e,ih] with k he hk
    rw [← he,hk,Chart.higherRaw,Chart.higherRaw,smul_smul,
      show 2*(m+1) = 2 + 2*m by omega,pow_add]

/-- An odd order is a bounded lowering of the next even witness. -/
def witness (P : ProductFacts M) (ν : MMSM.RealViscosity) (n : ℕ) (x : M.X) : M.X :=
  let m := (n+1)/2
  if 2*m = n then rateOrder P ν m x else M.lower (rateOrder P ν m x)

private theorem witness_spec (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hw : Translation.AdditiveWave M) {x : M.X} (hx : x ∈ M.smoothCore) (n : ℕ) :
    (witness P ν n x).val =ᵐ[M.μ] M.higherRaw n (rateOrder P ν 0 x) := by
  have h := order_witness P ν hw hx ((n+1)/2)
  by_cases hn : 2*((n+1)/2) = n
  · rw [hn] at h
    simpa only [witness,if_pos hn] using h
  have hn' : 2*((n+1)/2) = n+1 := by omega
  rw [hn'] at h
  simp only [witness,if_neg hn]
  filter_upwards [M.lower_ae (rateOrder P ν ((n+1)/2) x),h] with k he hk
  rw [he,hk,Chart.higherRaw,Chart.higherRaw,smul_smul,pow_succ',
    ← mul_assoc,inv_mul_cancel₀ (M.bessel_pos k).ne',one_mul]

theorem rate_core (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hw : Translation.AdditiveWave M) {x : M.X} (hx : x ∈ M.smoothCore) :
    rateOrder P ν 0 x ∈ M.smoothCore :=
  fun n => ⟨witness P ν n x,witness_spec P ν hw hx n⟩

theorem rate_smooth (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hw : Translation.AdditiveWave M) {I : Set ℝ} {z : ℝ → M.X}
    (hz : ∀ t ∈ I, z t ∈ M.smoothCore) {j : ℕ}
    (hj : ∀ n : ℕ, ContDiffOn ℝ j (fun t => M.higher n (z t)) I) (n : ℕ) :
    ContDiffOn ℝ j (fun t => M.higher n (rateOrder P ν 0 (z t))) I := by
  have hd (m : ℕ) : ContDiffOn ℝ j (fun t => rateOrder P ν m (z t)) I := by
    have h := M.half.contDiff.comp_contDiffOn (hj (2*m+2))
    let L : M.X →L[ℝ] M.X := (-ν.val) • ContinuousLinearMap.id ℝ M.X
    exact (L.contDiff.comp_contDiffOn ((hj (2*m+2)).sub (hj (2*m)))).sub
      (lifted_smooth P (m+1) h h)
  have he : ContDiffOn ℝ j (fun t => witness P ν n (z t)) I := by
    by_cases hn : 2*((n+1)/2) = n
    · simp only [witness,if_pos hn]
      exact hd _
    · simp only [witness,if_neg hn]
      exact M.lower.contDiff.comp_contDiffOn (hd _)
  apply he.congr
  intro t ht
  exact M.encode_eq _ _ (witness_spec P ν hw (hz t ht) n)

end Flux

/-- Both charts use this rate under their respective additive-wave laws.
The same result can be used on a compact prefix in the pressure argument. -/
theorem spatial_rate (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (wave : Translation.AdditiveWave M) {s T : ℝ} {z : ℝ → M.X}
    (hz : ∀ t ∈ Icc s T, z t ∈ M.smoothCore) :
    ∃ w : ℝ → M.X,
    (∀ t ∈ Icc s T, w t ∈ M.smoothCore) ∧
    (∀ t ∈ Icc s T, ∀ n : ℕ, B M n (twice M (w t)) = B M n (timeRHS P ν (z t))) ∧
    ∀ j : ℕ, (∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (z t)) (Icc s T)) →
      ∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (w t)) (Icc s T) := by
  refine ⟨fun t => Flux.rateOrder P ν 0 (z t),
    fun t ht => Flux.rate_core P ν wave (hz t ht),?_,?_⟩
  · intro t ht n
    rw [Flux.rate_zero P ν wave (hz t ht)]
  · intro j hj m
    exact Flux.rate_smooth P ν wave hz hj m

end MMSMPhysical.LocalNative.PWBridges
end
