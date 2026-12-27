import MMSMPhysical.LocalNative.Spine.Spectrum

/-!
LA-BX05. Signed multipliers in the native r5 trajectory space. The
remaining spatial input is a static estimate and realization of the
ordered convolution. It is independent of viscosity and of time.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace MMSMPhysical.LocalNative

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

def unpack (M : Chart d Ω) (x : M.X) (z : Ω) : Fiber d :=
  (Real.sqrt (M.ρ z ^ (d - 1)))⁻¹ • x.val z

def transport (M : Chart d Ω) (x y : M.X) (z w : Ω) (j : Fin d) : ℂ :=
  Complex.I * (∑ l, (M.k z l : ℂ) * unpack M x w l) * unpack M y (z - w) j

def flux (M : Chart d Ω) (x y : M.X) (z : Ω) (j : Fin d) : ℂ :=
  ∫ w, transport M x y z w j ∂M.μ

/-- Positive projected divergence, weighted by ρ^((d-2)/2)/ρ.
The heat symbol below supplies the negative sign and ρ^(3/2). -/
def tensorCoeff (M : Chart d Ω) (x y : M.X) (z : Ω) : Fiber d :=
  (Real.sqrt (M.ρ z ^ (d - 2)) / M.ρ z) •
    (WithLp.toLp 2 (fun j => flux M x y z j -
      (M.k z j : ℂ) * (∑ l, (M.k z l : ℂ) * flux M x y z l) /
        ((M.ρ z ^ 2 : ℝ) : ℂ)) : Fiber d)

/-- Static LA4 obligation. Integrability rules out a spurious default
value of the Bochner integral. -/
structure Tensor (M : Chart d Ω) where
  N : M.X →ₗ[ℝ] M.X →ₗ[ℝ] M.X
  integrable : ∀ x y, ∀ᵐ z ∂M.μ, ∀ j, Integrable (fun w => transport M x y z w j) M.μ
  coeff : ∀ x y, (N x y).val =ᵐ[M.μ] tensorCoeff M x y
  D : ℝ
  pos : 0 < D
  estimate : ∀ x y, ‖N x y‖ ≤ D * ‖x‖ * ‖y‖

def fourthRoot (a : ℝ) := Real.sqrt (Real.sqrt a)

private theorem fourthRoot_pow {a : ℝ} (ha : 0 ≤ a) : fourthRoot a ^ 4 = a := by
  rw [fourthRoot, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha]

private theorem le_root {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b) : a ≤ fourthRoot b := by
  rw [← fourthRoot_pow hb] at h
  exact le_of_not_gt fun h' => (not_lt_of_ge h)
    (pow_lt_pow_left₀ h' (show 0 ≤ fourthRoot b from Real.sqrt_nonneg _) (by decide : (4 : ℕ) ≠ 0))

variable (ν : MMSM.RealViscosity)

def decay (t r : ℝ) := Real.exp (-(ν.val * t * r))
def amplitude (t r : ℝ) := t * fourthRoot (r ^ 3) * decay ν t r

private theorem decay_one {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) : decay ν t r ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg ν.property.le ht) hr))

private theorem decay_anti {s t r : ℝ} (hst : s ≤ t) (hr : 0 ≤ r) :
    decay ν t r ≤ decay ν s r :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst ν.property.le) hr))

private theorem amplitude_pos {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : 0 ≤ amplitude ν t r :=
  mul_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)) (Real.exp_pos _).le

theorem amplitude_fourth (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    amplitude ν t r ^ 4 = t ^ 4 * r ^ 3 * Real.exp (-(ν.val * t * r)) ^ 4 := by
  rw [amplitude, mul_pow, mul_pow, fourthRoot_pow (pow_nonneg hr 3)]; rfl

private theorem amp_le {t h r : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) (hr : 0 ≤ r) :
    amplitude ν t r ≤ fourthRoot (h / ν.val ^ 3) := by
  apply le_root (div_nonneg (ht.trans hth) (pow_nonneg ν.property.le _))
  rw [amplitude_fourth ν t hr]
  exact (CXCore.heat_symbol ν.property ht hr).trans
    (div_le_div_of_nonneg_right hth (pow_nonneg ν.property.le _))

/-- Uniform across all frequencies. No differentiation of an
operator-valued symbol is needed. -/
private theorem amp_ordered {s t r : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 ≤ r) :
    |amplitude ν t r - amplitude ν s r| ≤ 4 * fourthRoot ((t - s) / ν.val ^ 3) := by
  let h := t - s
  let R := fourthRoot (h / ν.val ^ 3)
  let a := fourthRoot (r ^ 3)
  have hh : 0 ≤ h := sub_nonneg.mpr hst
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hs' : 0 ≤ decay ν s r := (Real.exp_pos _).le
  have ht' : 0 ≤ decay ν t r := (Real.exp_pos _).le
  have e : amplitude ν t r - amplitude ν s r =
      h * a * decay ν t r - s * a * (decay ν s r - decay ν t r) := by
    dsimp only [amplitude, h, a]
    ring
  rw [e]
  apply abs_le.mpr
  constructor
  · have H : s * a * (decay ν s r - decay ν t r) ≤ 4 * R := by
      by_cases hsh : s ≤ h
      · have hb : s * a * decay ν s r ≤ R := amp_le ν hs hsh hr
        exact (mul_le_mul_of_nonneg_left (sub_le_self _ ht') (mul_nonneg hs ha)).trans
          (hb.trans (by linarith))
      have hh' : h ≤ s := le_of_not_ge hsh
      have hd : decay ν t r = decay ν s r * decay ν h r := by
        unfold decay
        rw [← Real.exp_add]
        congr 1
        dsimp only [h]
        ring
      have hy : 1 - decay ν h r ≤ ν.val * h * r := by
        unfold decay
        linarith only [Real.add_one_le_exp (-(ν.val * h * r))]
      have he : ν.val * (s / 2) * r * decay ν (s / 2) r ≤ 1 :=
        (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
      have hd2 : decay ν s r = decay ν (s / 2) r * decay ν (s / 2) r := by
        unfold decay
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = s * a * (decay ν s r * (1 - decay ν h r)) := by rw [hd]; ring
        _ ≤ s * a * (decay ν s r * (ν.val * h * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hs') (mul_nonneg hs ha)
        _ = 4 * (ν.val * (s / 2) * r * decay ν (s / 2) r) *
            (h / 2 * a * decay ν (s / 2) r) := by rw [hd2]; ring
        _ ≤ 4 * 1 * (h / 2 * a * decay ν (h / 2) r) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
            (mul_le_mul_of_nonneg_left (decay_anti ν (by linarith : h / 2 ≤ s / 2) hr)
              (by positivity)) (mul_nonneg (by positivity) (Real.exp_pos _).le) (by norm_num)
        _ ≤ 4 * R := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (amp_le ν (by positivity : 0 ≤ h / 2)
            (by linarith : h / 2 ≤ h) hr) (by norm_num)
    have h0 := mul_nonneg (mul_nonneg hh ha) ht'
    change -(4 * R) ≤ _
    linarith only [H, h0]
  · have h0 := mul_nonneg (mul_nonneg hs ha) (sub_nonneg.mpr (decay_anti ν hst hr))
    have hb : h * a * decay ν t r ≤ R :=
      (mul_le_mul_of_nonneg_left (decay_anti ν (by dsimp [h]; linarith : h ≤ t) hr)
        (mul_nonneg hh ha)).trans (amp_le ν hh le_rfl hr)
    change _ ≤ 4 * R
    linarith only [h0, hb, hR]

theorem amp_modulus (s t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |amplitude ν (max t 0) r - amplitude ν (max s 0) r| ≤
      4 * fourthRoot (|max t 0 - max s 0| / ν.val ^ 3) := by
  rcases le_total (max s 0) (max t 0) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact amp_ordered ν (le_max_right _ _) h hr
  · rw [abs_sub_comm, abs_sub_comm (max t 0), abs_of_nonneg (sub_nonneg.mpr h)]
    exact amp_ordered ν (le_max_right _ _) h hr

namespace Chart

variable (M : Chart d Ω)

def freeSymbol (t : ℝ) : M.Symbol where
  g z := decay ν (max t 0) (M.ρ z ^ 2)
  mem := by
    have hm := M.meas
    have h : Measurable (fun z => decay ν (max t 0) (M.ρ z ^ 2)) := by
      unfold decay
      fun_prop
    apply memLp_top_of_bound h.aestronglyMeasurable 1
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ decay ν (max t 0) (M.ρ z ^ 2) from (Real.exp_pos _).le)]
      exact decay_one ν (le_max_right _ _) (sq_nonneg _)
  even z := by rw [M.even]

def signedSymbol (t : ℝ) : M.Symbol where
  g z := -amplitude ν (max t 0) (M.ρ z ^ 2)
  mem := by
    have hm := M.meas
    have h : Measurable (fun z => -amplitude ν (max t 0) (M.ρ z ^ 2)) := by
      unfold amplitude fourthRoot decay
      fun_prop
    apply memLp_top_of_bound h.aestronglyMeasurable
      (fourthRoot (max t 0 / ν.val ^ 3))
    exact .of_forall fun z => by
      rw [norm_neg, Real.norm_of_nonneg (amplitude_pos ν (le_max_right _ _) _)]
      exact amp_le ν (le_max_right _ _) le_rfl (sq_nonneg _)
  even z := by rw [M.even]

def S (t : ℝ) : M.X →L[ℝ] M.X := M.act (M.freeSymbol ν t)

theorem S_ae (t : ℝ) (x : M.X) : ∀ᵐ z ∂M.μ,
    (M.S ν t x).val z = Real.exp (-(ν.val * max t 0 * M.ρ z ^ 2)) • x.val z :=
  M.act_ae (M.freeSymbol ν t) x

theorem S_zero (x : M.X) : M.S ν 0 x = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.act_ae (M.freeSymbol ν 0) x] with z h
  exact h.trans (by simp [freeSymbol, decay])

theorem S_bound (t : ℝ) (x : M.X) : ‖M.S ν t x‖ ≤ ‖x‖ := by
  apply le_trans _ (one_mul ‖x‖).le
  apply M.act_bound (M.freeSymbol ν t) zero_le_one
  intro z
  change ‖Real.exp (-(ν.val * max t 0 * M.ρ z ^ 2))‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact decay_one ν (le_max_right _ _) (sq_nonneg _)

theorem S_strong (x : M.X) : Continuous (fun t => M.S ν t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let g (s : ℝ) (z : Ω) := decay ν (max s 0) (M.ρ z ^ 2)
  let err (s : ℝ) (z : Ω) := (g s z - g t z) ^ 2 * ‖x.val z‖ ^ 2
  have he (s : ℝ) : ‖M.S ν s x - M.S ν t x‖ ^ 2 = ∫ z, err s z ∂M.μ := by
    change ‖(M.S ν s x).val - (M.S ν t x).val‖ ^ 2 = _
    rw [M.norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (M.S ν s x).val (M.S ν t x).val,
      M.act_ae (M.freeSymbol ν s) x, M.act_ae (M.freeSymbol ν t) x] with z h hs ht
    rw [h, Pi.sub_apply]
    change ‖(M.act (M.freeSymbol ν s) x).val z - (M.act (M.freeSymbol ν t) x).val z‖ ^ 2 = _
    rw [hs, ht, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; rfl
  have hm (s : ℝ) : AEStronglyMeasurable (err s) M.μ := by
    have hmρ := M.meas
    have hmx := (Lp.stronglyMeasurable x.val).measurable
    exact (show Measurable (err s) from by unfold err g decay; fun_prop).aestronglyMeasurable
  have hb (s : ℝ) : ∀ᵐ z ∂M.μ, ‖err s z‖ ≤ ‖x.val z‖ ^ 2 := by
    apply Filter.Eventually.of_forall
    intro z
    have h₁ (u : ℝ) : 0 ≤ g u z := (Real.exp_pos _).le
    have h₂ (u : ℝ) : g u z ≤ 1 := decay_one ν (le_max_right _ _) (sq_nonneg _)
    have h : |g s z - g t z| ≤ 1 := abs_le.mpr
      ⟨by linarith [h₁ s, h₂ t], by linarith [h₁ t, h₂ s]⟩
    rw [Real.norm_of_nonneg (show 0 ≤ err s z by unfold err; positivity)]
    unfold err
    rw [← sq_abs (g s z - g t z)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) h)
  have hc : ∀ᵐ z ∂M.μ, Tendsto (fun s => err s z) (𝓝 t) (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro z
    have c : Continuous (fun s => err s z) := by unfold err g decay; fun_prop
    simpa only [err, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using c.tendsto t
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := M.μ)
    (F := err) (f := fun _ => 0) (fun z => ‖x.val z‖ ^ 2)
    (.of_forall hm) (.of_forall hb) ((Lp.memLp x.val).integrable_norm_pow (p := 2) (by decide)) hc
  change Tendsto (fun s => M.S ν s x) (𝓝 t) (𝓝 (M.S ν t x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  simpa only [integral_zero, Real.sqrt_zero, ← he, Real.sqrt_sq (norm_nonneg _), Function.comp_def] using hs

end Chart

namespace Tensor

variable {M : Chart d Ω} (A : Tensor M)

def bilinear (t : ℝ) : M.X →ₗ[ℝ] M.X →ₗ[ℝ] M.X :=
  LinearMap.mk₂ ℝ (fun x y => M.act (M.signedSymbol ν t) (A.N x y))
    (by
      intro x y z
      rw [map_add A.N x y]
      exact map_add (M.act (M.signedSymbol ν t)) (A.N x z) (A.N y z))
    (by
      intro c x y
      rw [map_smul A.N c x]
      exact map_smul (M.act (M.signedSymbol ν t)) c (A.N x y))
    (by intro x y z; simp only [map_add])
    (by intro c x y; simp only [map_smul])

theorem bilinear_le (t : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z, ‖(M.signedSymbol ν t).g z‖ ≤ C) (x y : M.X) :
    ‖A.bilinear ν t x y‖ ≤ C * A.D * ‖x‖ * ‖y‖ := by
  apply (M.act_bound _ hc hb (A.N x y)).trans
  exact (mul_le_mul_of_nonneg_left (A.estimate x y) hc).trans_eq (by ring)

def P (t : ℝ) : M.X →L[ℝ] M.X →L[ℝ] M.X :=
  (A.bilinear ν t).mkContinuous₂ (fourthRoot (max t 0 / ν.val ^ 3) * A.D)
    (A.bilinear_le ν t (Real.sqrt_nonneg _) (by
      intro z
      change ‖-amplitude ν (max t 0) (M.ρ z ^ 2)‖ ≤ _
      rw [norm_neg, Real.norm_of_nonneg (amplitude_pos ν (le_max_right _ _) _)]
      exact amp_le ν (le_max_right _ _) le_rfl (sq_nonneg _)))

theorem P_ae (t : ℝ) (x y : M.X) :
    ∀ᵐ z ∂M.μ, (A.P ν t x y).val z =
      (-amplitude ν (max t 0) (M.ρ z ^ 2)) • tensorCoeff M x y z := by
  filter_upwards [M.act_ae (M.signedSymbol ν t) (A.N x y), A.coeff x y] with z hz h
  exact hz.trans (by rw [h]; rfl)

theorem P_nonpos {t : ℝ} (ht : t ≤ 0) : A.P ν t = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  change A.P ν t x y = 0
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [A.P_ae ν t x y, Lp.coeFn_zero (E := Fiber d) (p := 2) (μ := M.μ)] with z hz h
  change (A.P ν t x y).val z = (0 : M.Full) z
  rw [hz, h]
  simp [amplitude, max_eq_right ht]

/-- Use the same normed-space instances as the r5 kernel. The underlying
bilinear map and its action on Fourier coefficients are unchanged. -/
def windowP (t : ℝ) : M.window.X →L[ℝ] M.window.X →L[ℝ] M.window.X := A.P ν t

theorem P_majorant (t C : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (h : ∀ r : ℝ, 0 ≤ r → t ^ 4 * r ^ 3 * Real.exp (-(ν.val * t * r)) ^ 4 ≤ C) :
    ‖A.windowP ν t‖ ^ 4 ≤ A.D ^ 4 * C := by
  have hb : ∀ z, ‖(M.signedSymbol ν t).g z‖ ≤ fourthRoot C := by
    intro z
    change ‖-amplitude ν (max t 0) (M.ρ z ^ 2)‖ ≤ _
    rw [max_eq_left ht, norm_neg, Real.norm_of_nonneg (amplitude_pos ν ht _)]
    apply le_root hc
    rw [amplitude_fourth ν t (sq_nonneg _)]
    exact h _ (sq_nonneg _)
  have hh : ‖A.windowP ν t‖ ≤ fourthRoot C * A.D :=
    (A.windowP ν t).opNorm_le_bound₂ (mul_nonneg (Real.sqrt_nonneg _) A.pos.le)
      (A.bilinear_le ν t (Real.sqrt_nonneg _) hb)
  exact (pow_le_pow_left₀ (A.windowP ν t).opNorm_nonneg hh 4).trans_eq
    (by rw [mul_pow, fourthRoot_pow hc, mul_comm])

-- Use one normed group for the norm and the neighborhood filter.
private theorem tendsto_of_norm_modulus {E : Type} [NormedAddCommGroup E]
    (f : ℝ → E) (s : ℝ) (g : ℝ → ℝ) (hg : Tendsto g (𝓝 s) (𝓝 0))
    (h : ∀ t, ‖f t - f s‖ ≤ g t) : Tendsto f (𝓝 s) (𝓝 (f s)) := by
  have hz : Tendsto (fun t => ‖f t - f s‖) (𝓝 s) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun t => norm_nonneg (f t - f s)) h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

theorem P_continuous : Continuous (A.windowP ν) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let c (t : ℝ) := 4 * fourthRoot (|max t 0 - max s 0| / ν.val ^ 3)
  have hc : Continuous (fun t => c t * A.D) := by unfold c fourthRoot; fun_prop
  have ht : Tendsto (fun t => c t * A.D) (𝓝 s) (𝓝 0) := by
    simpa [c, fourthRoot] using hc.tendsto s
  change Tendsto (A.windowP ν) (𝓝 s) (𝓝 (A.windowP ν s))
  suffices hdiff : ∀ t : ℝ, ‖A.windowP ν t - A.windowP ν s‖ ≤ c t * A.D from
    tendsto_of_norm_modulus (A.windowP ν) s (fun t => c t * A.D) ht hdiff
  intro t
  have h0 : 0 ≤ c t := by unfold c fourthRoot; positivity
  have hb (z : Ω) : ‖(M.signedSymbol ν t).g z - (M.signedSymbol ν s).g z‖ ≤ c t := by
    change ‖-amplitude ν (max t 0) (M.ρ z ^ 2) - -amplitude ν (max s 0) (M.ρ z ^ 2)‖ ≤ _
    rw [show -amplitude ν (max t 0) (M.ρ z ^ 2) - -amplitude ν (max s 0) (M.ρ z ^ 2) =
      -(amplitude ν (max t 0) (M.ρ z ^ 2) - amplitude ν (max s 0) (M.ρ z ^ 2)) by ring,
      norm_neg, Real.norm_eq_abs]
    exact amp_modulus ν s t (sq_nonneg _)
  -- Keep both input norms on the chart until the pointwise estimate is complete.
  have hxy (x y : M.X) :
      ‖M.act (M.signedSymbol ν t) (A.N x y) - M.act (M.signedSymbol ν s) (A.N x y)‖ ≤
        c t * A.D * ‖x‖ * ‖y‖ := by
    refine (M.act_diff (M.signedSymbol ν t) (M.signedSymbol ν s) h0 hb (A.N x y)).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (A.estimate x y) h0
  exact (A.windowP ν t - A.windowP ν s).opNorm_le_bound₂ (mul_nonneg h0 A.pos.le) hxy

def kernel : CXCore.HeatKernel ν where
  B := M.window
  D := A.D
  pos := A.pos
  P := A.windowP ν
  continuous := A.P_continuous ν
  multiplier := A.P_majorant ν

def realize (i : MMSM.Case) (lift : SpaceField i → M.X)
    (bound : ∀ a, ENNReal.ofReal (‖lift a‖ ^ 2) ≤ charge i a) : CXCore.Heat i ν where
  toHeatKernel := A.kernel ν
  lift := lift
  charge_bound := by
    intro a
    change ENNReal.ofReal (‖lift a‖ ^ 4) ≤ _
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ENNReal.ofReal_pow (sq_nonneg _)]
    exact ENNReal.pow_le_pow_left (bound a)
  S := M.S ν
  strong := M.S_strong ν
  contraction t _ x := M.S_bound ν t x

end Tensor

structure Products where
  periodic : ∀ d : ℕ, 2 ≤ d → Tensor (lattice d)
  euclidean : ∀ d : ℕ, 2 ≤ d → Tensor (angular d)

def Products.heat (A : Products) : ∀ i : MMSM.Case, ∀ ν : MMSM.RealViscosity, CXCore.Heat i ν
  | (d, .torus), ν => (A.periodic d.val d.property).realize ν (d, .torus)
      (@periodicLift d.val) (@periodic_bound d.val)
  | (d, .wholeSpace), ν => (A.euclidean d.val d.property).realize ν (d, .wholeSpace)
      (@angularLift d.val) (@angular_bound d.val)

theorem Products.heat_zero (A : Products) (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (x : (A.heat i ν).B.X) : (A.heat i ν).S 0 x = x := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact (lattice d.val).S_zero ν x
  | wholeSpace => exact (angular d.val).S_zero ν x

end MMSMPhysical.LocalNative
end
