import MMSMPhysical.LocalNative.Deterministic.main

/-!
P07 and P15. A spatial estimate on arbitrary core-valued paths.
Use covariance once per spatial derivative. Every graph product arising
after differentiation has two possibly different inputs, both in the
original class. No differentiability of a solution is used here.
-/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore CXCore.HeatKernel Band Translation
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

namespace RateProof

/-- The spatial induction needs only closure under bounded linear and
bilinear operations. The two applications use time differentiability
and uniform bounds, respectively. -/
structure Regularity (M : Chart d Ω) (I : Set ℝ) where
  valid : (ℝ → M.X) → Prop
  congr : ∀ {u v : ℝ → M.X}, valid u → (∀ t ∈ I, v t = u t) → valid v
  add : ∀ {u v : ℝ → M.X}, valid u → valid v → valid (fun t => u t + v t)
  sub : ∀ {u v : ℝ → M.X}, valid u → valid v → valid (fun t => u t - v t)
  scale : ∀ (c : ℝ) {u}, valid u → valid (fun t => c • u t)
  linear : ∀ (A : M.X →L[ℝ] M.X) {u}, valid u → valid (fun t => A (u t))
  bilinear : ∀ (A : M.X →L[ℝ] M.X →L[ℝ] M.X) {u v},
    valid u → valid v → valid (fun t => A (u t) (v t))

def smoothClass (M : Chart d Ω) (I : Set ℝ) (n : ℕ) : Regularity M I where
  valid u := ContDiffOn ℝ n u I
  congr := by
    intro u v h he
    exact h.congr he
  add := by
    intro u v h k
    exact h.add k
  sub := by
    intro u v h k
    exact h.sub k
  scale := by
    intro c u h
    exact (c • ContinuousLinearMap.id ℝ M.X).contDiff.comp_contDiffOn h
  linear := by
    intro A u h
    exact A.contDiff.comp_contDiffOn h
  bilinear := by
    intro A u v h k
    exact (A.contDiff.comp_contDiffOn h).clm_apply k

variable {I : Set ℝ} {j : Regularity M I} {u v : ℝ → M.X}

/-- The representative is chosen separately at each fixed time. -/
def Layer (M : Chart d Ω) (I : Set ℝ) (j : Regularity M I) (f : ℝ → Ω → Fiber d) : Prop :=
  ∃ w : ℝ → M.X, j.valid w ∧ ∀ t ∈ I, (w t).val =ᵐ[M.μ] f t

variable {f g : ℝ → Ω → Fiber d}

theorem Layer.congr (hf : Layer M I j f) (h : ∀ t ∈ I, f t =ᵐ[M.μ] g t) :
    Layer M I j g := by
  obtain ⟨w, hw, he⟩ := hf
  exact ⟨w, hw, fun t ht => (he t ht).trans (h t ht)⟩

theorem Layer.add (hf : Layer M I j f) (hg : Layer M I j g) :
    Layer M I j (fun t k => f t k + g t k) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine ⟨fun t => a t + b t, j.add ha hb, ?_⟩
  intro t ht
  change ((a t).val + (b t).val : M.Full) =ᵐ[M.μ] _
  filter_upwards [Lp.coeFn_add (a t).val (b t).val, ea t ht, eb t ht] with k hk h₁ h₂
  rw [hk, Pi.add_apply, h₁, h₂]

theorem Layer.sub (hf : Layer M I j f) (hg : Layer M I j g) :
    Layer M I j (fun t k => f t k - g t k) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine ⟨fun t => a t - b t, j.sub ha hb, ?_⟩
  intro t ht
  change ((a t).val - (b t).val : M.Full) =ᵐ[M.μ] _
  filter_upwards [Lp.coeFn_sub (a t).val (b t).val, ea t ht, eb t ht] with k hk h₁ h₂
  rw [hk, Pi.sub_apply, h₁, h₂]

theorem Layer.scale (hf : Layer M I j f) (a : ℝ) :
    Layer M I j (fun t k => a • f t k) := by
  obtain ⟨w, hw, he⟩ := hf
  refine ⟨fun t => a • w t, j.scale a hw, ?_⟩
  intro t ht
  change (a • (w t).val : M.Full) =ᵐ[M.μ] _
  filter_upwards [Lp.coeFn_smul a (w t).val, he t ht] with k hk h
  rw [hk, Pi.smul_apply, h]

def Jets (M : Chart d Ω) (I : Set ℝ) (j : Regularity M I) (u : ℝ → M.X) : Prop :=
  ∀ m : ℕ, Layer M I j (fun t => M.higherRaw m (u t))

theorem Jets.core (hu : Jets M I j u) {t : ℝ} (ht : t ∈ I) : u t ∈ M.smoothCore := by
  intro m
  obtain ⟨w, _, he⟩ := hu m
  exact ⟨w t, he t ht⟩

theorem Jets.order (hu : Jets M I j u) (m : ℕ) :
    j.valid (fun t => M.higher m (u t)) := by
  obtain ⟨w, hw, he⟩ := hu m
  exact j.congr hw (fun t ht => M.encode_eq _ _ (he t ht))

theorem Jets.base (hu : Jets M I j u) : j.valid u := by
  simpa only [Chart.higher_zero] using hu.order 0

theorem Jets.sub (hu : Jets M I j u) (hv : Jets M I j v) :
    Jets M I j (fun t => u t - v t) := by
  intro m
  apply ((hu m).sub (hv m)).congr
  intro t _
  filter_upwards [Lp.coeFn_sub (u t).val (v t).val] with k h
  change M.bessel k ^ m • (u t).val k - M.bessel k ^ m • (v t).val k =
    M.bessel k ^ m • (((u t).val - (v t).val : M.Full) k)
  rw [h, Pi.sub_apply, smul_sub]

theorem Jets.scale (hu : Jets M I j u) (a : ℝ) :
    Jets M I j (fun t => a • u t) := by
  intro m
  apply ((hu m).scale a).congr
  intro t _
  filter_upwards [Lp.coeFn_smul a (u t).val] with k h
  change a • (M.bessel k ^ m • (u t).val k) = M.bessel k ^ m • ((a • (u t).val : M.Full) k)
  rw [h, Pi.smul_apply, smul_comm a]

theorem Jets.half (hu : Jets M I j u) : Jets M I j (fun t => M.half (u t)) := by
  intro m
  refine ⟨fun t => M.half (M.higher m (u t)), j.linear M.half (hu.order m), ?_⟩
  intro t ht
  filter_upwards [M.half_ae (M.higher m (u t)), higher_spec M (hu.core ht) m,
    M.half_ae (u t)] with k h₁ h₂ h₃
  rw [h₁, h₂, Chart.higherRaw, Chart.higherRaw, h₃, smul_comm]

def D (P : ProductFacts M) (a : Fin d → ℝ) (x : M.X) : M.X :=
  reducedOp P a (M.higher 1 x)

theorem Jets.D (hu : Jets M I j u) (P : ProductFacts M) (a : Fin d → ℝ) :
    Jets M I j (fun t => RateProof.D P a (u t)) := by
  intro m
  refine ⟨fun t => reducedOp P a (M.higher (m+1) (u t)),
    j.linear (reducedOp P a) (hu.order (m+1)), ?_⟩
  intro t ht
  filter_upwards [order_ae P (hu.core ht) a m, first_ae P (hu.core ht) a] with k h₁ h₂
  rw [h₁, Chart.higherRaw, RateProof.D, h₂]

private def constPath (M : Chart d Ω) : M.X →L[ℝ] Paths M :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ⟨fun _ => x, continuous_const⟩
       map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
       map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
      : M.X →ₗ[ℝ] Paths M) 1 (by
        intro x
        rw [one_mul]
        apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
        exact fun _ => le_rfl)

theorem fluxCore (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (hw : AdditiveWave M) {x y : M.X}
    (hx : x ∈ M.smoothCore) (hy : y ∈ M.smoothCore) :
    graphFlux P x y ∈ M.smoothCore := by
  let p := facts P hw hd (smoothSeed P) ν 1 zero_lt_one
  have hc : ContDiff ℝ ∞ (fun a => op P a (graphFlux P x y)) := by
    simp_rw [← covariance P hw]
    exact ((graphFlux P).contDiff.comp (smoothSeed P x hx)).clm_apply (smoothSeed P y hy)
  have ho : Orbit p (constPath M (graphFlux P x y)) :=
    (constPath M).contDiff.comp hc
  intro m
  obtain ⟨w, he⟩ := tower_of_orbit (laplace_rule p) ho m
  let t : UnitTime := ⟨0, le_rfl, zero_le_one⟩
  exact ⟨w t, he t⟩

private theorem op_zero (P : ProductFacts M) (x : M.X) : op P 0 x = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [op_ae P 0 x] with k h
  simp [h, χ]

private theorem at_zero (P : ProductFacts M) {x : M.X} (hx : x ∈ M.smoothCore)
    (a : Fin d → ℝ) :
    HasDerivAt (fun r : ℝ => op P (r • a) x) (D P a x) 0 := by
  have h : HasDerivAt (fun r : ℝ => r • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
  apply ((orbit_deriv P hx 0).comp_hasDerivAt_of_eq 0 h (by simp)).congr_deriv
  change op P 0 (D P a x) = D P a x
  exact op_zero P _

/- Differentiate before specializing to the Fourier carrier. -/
private theorem bilinear_curve_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →L[ℝ] X →L[ℝ] X) (x y : X)
    {u v w : ℝ → X} {du dv dw : X}
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0) (hw : HasDerivAt w dw 0)
    (hx : u 0 = x) (hy : v 0 = y) (he : ∀ t, w t = F (u t) (v t)) :
    dw = F du y + F x dv := by
  have hf : HasDerivAt (fun t => F (u t) (v t)) (F du (v 0) + F (u 0) dv) 0 :=
    (F.hasFDerivAt.comp_hasDerivAt 0 hu).clm_apply hv
  rw [hx, hy] at hf
  have eq : w = fun t => F (u t) (v t) := funext he
  rw [eq] at hw
  exact hw.unique hf

theorem fluxD (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (hw : AdditiveWave M) {x y : M.X}
    (hx : x ∈ M.smoothCore) (hy : y ∈ M.smoothCore) (a : Fin d → ℝ) :
    D P a (graphFlux P x y) = graphFlux P (D P a x) y + graphFlux P x (D P a y) := by
  refine bilinear_curve_unique (graphFlux P) x y
    (at_zero P hx a) (at_zero P hy a) (at_zero P (fluxCore P ν hd hw hx hy) a) ?_ ?_ ?_
  · simp only [zero_smul, op_zero]
  · simp only [zero_smul, op_zero]
  · exact fun t => (covariance P hw (t • a) x y).symm

/-- A fibre multiplier which can be applied to every graph product. -/
def Mask (P : ProductFacts M) (I : Set ℝ) (j : Regularity M I) (g : Ω → ℂ) : Prop :=
  ∀ u v : ℝ → M.X, Jets M I j u → Jets M I j v →
    Layer M I j (fun t k => g k • (graphFlux P (u t) (v t)).val k)

variable {P : ProductFacts M}

theorem Mask.step {g : Ω → ℂ} (hg : Mask P I j g)
    (ν : MMSM.RealViscosity) (hd : 2 ≤ d) (hw : AdditiveWave M) (a : Fin d → ℝ) :
    Mask P I j (fun k => g k * exponent M a k) := by
  intro u v hu hv
  apply ((hg _ _ (hu.D P a) hv).add (hg _ _ hu (hv.D P a))).congr
  intro t ht
  let x := graphFlux P (D P a (u t)) (v t)
  let y := graphFlux P (u t) (D P a (v t))
  have he : ∀ᵐ k ∂M.μ, (x.val + y.val) k =
      exponent M a k • (graphFlux P (u t) (v t)).val k := by
    have hh := first_ae P (fluxCore P ν hd hw (hu.core ht) (hv.core ht)) a
    change ∀ᵐ k ∂M.μ, (D P a (graphFlux P (u t) (v t))).val k = _ at hh
    rw [fluxD P ν hd hw (hu.core ht) (hv.core ht) a] at hh
    exact hh
  filter_upwards [he, Lp.coeFn_add x.val y.val] with k h hk
  change g k • x.val k + g k • y.val k = _
  rw [hk, Pi.add_apply] at h
  rw [← smul_add, h, smul_smul]

theorem Mask.sub {g h : Ω → ℂ} (hg : Mask P I j g) (hh : Mask P I j h) :
    Mask P I j (fun k => g k - h k) := by
  intro u v hu hv
  apply ((hg _ _ hu hv).sub (hh _ _ hu hv)).congr
  intro t _
  exact .of_forall fun _ => (sub_smul _ _ _).symm

private theorem axis_sq (M : Chart d Ω) (k : Ω) (i : Fin d) :
    exponent M (Phase.direction i) k ^ 2 = -((M.k k i : ℂ) ^ 2) := by
  have he : (∑ j, M.k k j * Phase.direction i j) = M.k k i := by
    rw [Finset.sum_eq_single i]
    · simp [Phase.direction]
    · intro l _ hl
      simp [Phase.direction, Pi.single_eq_of_ne hl]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [exponent, he, mul_pow, Complex.I_sq, neg_one_mul]

theorem Mask.laplace {g : Ω → ℂ} (hg : Mask P I j g)
    (ν : MMSM.RealViscosity) (hd : 2 ≤ d) (hw : AdditiveWave M) :
    Mask P I j (fun k => g k * (M.bessel k : ℂ) ^ 2) := by
  have H (S : Finset (Fin d)) :
      Mask P I j (fun k => g k * (1 + ∑ i ∈ S, (M.k k i : ℂ) ^ 2)) := by
    induction S using Finset.induction_on with
    | empty => simpa using hg
    | @insert i S hi ih =>
      have e (k : Ω) : g k * (1 + ∑ l ∈ insert i S, (M.k k l : ℂ) ^ 2) =
          g k * (1 + ∑ l ∈ S, (M.k k l : ℂ) ^ 2) -
            g k * exponent M (Phase.direction i) k * exponent M (Phase.direction i) k := by
        rw [Finset.sum_insert hi, mul_assoc (g k) (exponent M (Phase.direction i) k),
          ← pow_two, axis_sq]
        ring
      simp_rw [e]
      exact ih.sub ((hg.step ν hd hw (Phase.direction i)).step ν hd hw (Phase.direction i))
  have eq (k : Ω) : (M.bessel k : ℂ) ^ 2 = 1 + ∑ i, (M.k k i : ℂ) ^ 2 := by
    have hr : M.ρ k ^ 2 = ∑ i, M.k k i ^ 2 := by
      rw [← P.radius, EuclideanSpace.norm_sq_eq]
      simp only [wave, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Complex.ofReal_pow, Chart.bessel,
      Real.sq_sqrt (show 0 ≤ 1 + M.ρ k ^ 2 by positivity), hr]
    simp
  simp_rw [eq]
  exact H Finset.univ

theorem Jets.flux (hu : Jets M I j u) (hv : Jets M I j v) (P : ProductFacts M)
    (ν : MMSM.RealViscosity) (hd : 2 ≤ d) (hw : AdditiveWave M) :
    Jets M I j (fun t => graphFlux P (u t) (v t)) := by
  have H (m : ℕ) : Mask P I j (fun k => (M.bessel k : ℂ) ^ (2*m)) := by
    induction m with
    | zero =>
      intro u v a b
      refine ⟨fun t => graphFlux P (u t) (v t),
        j.bilinear (graphFlux P) a.base b.base, ?_⟩
      intro t _
      exact .of_forall fun k => by simp
    | succ m ih =>
      simp_rw [Nat.mul_succ, pow_add]
      exact ih.laplace ν hd hw
  have even (m : ℕ) :
      Layer M I j (fun t => M.higherRaw (2*m) (graphFlux P (u t) (v t))) := by
    apply (H m _ _ hu hv).congr
    intro t _
    apply Filter.Eventually.of_forall
    intro k
    change (M.bessel k : ℂ) ^ (2*m) • (graphFlux P (u t) (v t)).val k =
      M.bessel k ^ (2*m) • (graphFlux P (u t) (v t)).val k
    rw [← Complex.ofReal_pow, Complex.coe_smul]
  intro n
  by_cases hn : 2*((n+1)/2) = n
  · simpa only [hn] using even ((n+1)/2)
  have he := even ((n+1)/2)
  rw [show 2*((n+1)/2) = n+1 by omega] at he
  obtain ⟨w, c, e⟩ := he
  refine ⟨fun t => M.lower (w t), j.linear M.lower c, ?_⟩
  intro t ht
  filter_upwards [M.lower_ae (w t), e t ht] with k hk hl
  rw [hk, hl, Chart.higherRaw, Chart.higherRaw, smul_smul, pow_succ',
    ← mul_assoc, inv_mul_cancel₀ (M.bessel_pos k).ne', one_mul]

theorem Jets.rhs (h : Jets M I j u) (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (hw : AdditiveWave M) :
    Jets M I j (fun t => timeRHS P ν (u t)) := by
  have h₂ : Jets M I j (fun t => twice M (u t)) := h.half.half.half.half
  exact ((h.sub h₂).scale (-ν.val)).sub (h.half.flux h.half P ν hd hw)

theorem twice_higher {x : M.X} (hx : x ∈ M.smoothCore) :
    twice M (M.higher 2 x) = x := by
  apply Subtype.ext
  apply Lp.ext
  let y := M.higher 2 x
  change (M.lower (M.lower y)).val =ᵐ[M.μ] x.val
  have e : y.val =ᵐ[M.μ] M.higherRaw 2 x := higher_spec M hx 2
  filter_upwards [M.lower_ae (M.lower y), M.lower_ae y, e] with k h₁ h₂ h₃
  rw [h₁, h₂, h₃, Chart.higherRaw, smul_smul, smul_smul, ← pow_two, ← mul_pow,
    inv_mul_cancel₀ (M.bessel_pos k).ne', one_pow, one_smul]

end RateProof

open RateProof

def TimeRate (P : ProductFacts M) (ν : MMSM.RealViscosity) (s T : ℝ)
    (z : ℝ → M.X) : Prop :=
  ∃ w : ℝ → M.X,
    (∀ t ∈ Icc s T, w t ∈ M.smoothCore) ∧
    (∀ t ∈ Icc s T, ∀ n : ℕ, B M n (twice M (w t)) = B M n (timeRHS P ν (z t))) ∧
    ∀ j : ℕ, (∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (z t)) (Icc s T)) →
      ∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (w t)) (Icc s T)

theorem spatialRate (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (hw : AdditiveWave M) {s T : ℝ} {z : ℝ → M.X}
    (hz : ∀ t ∈ Icc s T, z t ∈ M.smoothCore) : TimeRate P ν s T z := by
  let f := fun t => timeRHS P ν (z t)
  have hf (t : ℝ) (ht : t ∈ Icc s T) : f t ∈ M.smoothCore := by
    have a : Jets M (Icc s T) (smoothClass M (Icc s T) 0) (fun _ => z t) := fun m =>
      ⟨fun _ => M.higher m (z t), contDiffOn_const, fun _ _ => higher_spec M (hz t ht) m⟩
    exact (a.rhs P ν hd hw).core ht
  let w := fun t => M.higher 2 (f t)
  have up (m : ℕ) (t : ℝ) (ht : t ∈ Icc s T) :
      (M.higher (m+2) (f t)).val =ᵐ[M.μ] M.higherRaw m (w t) := by
    filter_upwards [higher_spec M (hf t ht) (m+2), higher_spec M (hf t ht) 2] with k h hl
    unfold w
    rw [h, Chart.higherRaw, Chart.higherRaw, hl, Chart.higherRaw, smul_smul, pow_add]
  refine ⟨w, fun t ht m => ⟨_, up m t ht⟩, ?_, ?_⟩
  · intro t ht n
    exact congrArg (B M n) (twice_higher (hf t ht))
  · intro j h m
    let J := smoothClass M (Icc s T) j
    have h₀ : Jets M (Icc s T) J z :=
      fun l => ⟨fun t => M.higher l (z t), h l, fun t ht => higher_spec M (hz t ht) l⟩
    exact J.congr ((h₀.rhs P ν hd hw).order (m+2))
      (v := fun t => M.higher m (w t)) (fun t ht => M.encode_eq _ _ (up m t ht))

end MMSMPhysical.LocalNative.Deterministic.PW
end
