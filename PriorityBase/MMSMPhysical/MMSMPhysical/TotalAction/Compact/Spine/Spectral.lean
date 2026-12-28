import MMSMPhysical.TotalAction.Transport.Spine.Projection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
BX42, BX45–46. Radial Fourier multipliers on a common real inner
product space. The measure is the pushforward of the energy of f by
angular frequency. We take absolute values on ℝ so the frequency is
nonnegative everywhere. The measure depends on f, the multipliers do
not. Nothing requires completeness of the carrier.
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

private theorem radius_cont : Continuous (fun r : ℝ => |r|) := by
  simpa only [Real.norm_eq_abs] using (continuous_norm : Continuous (fun r : ℝ => ‖r‖))

/-- Only powers, strict high masks, weighted closed balls and their
products are used. Functions agreeing pointwise give the same symbol. -/
inductive Radial : (ℝ → ℝ) → Prop where
  | one : Radial (fun _ => 1)
  | power (j : ℕ) : Radial (fun r => |r| ^ j)
  | high (b : ℝ) : Radial (fun r => if b < |r| then 1 else 0)
  | ball (p : ℕ) (b : ℝ) :
      Radial (fun r => if |r| ≤ b then Real.sqrt (|r| ^ p) else 0)
  | prod {m n : ℝ → ℝ} : Radial m → Radial n → Radial (fun r => m r * n r)

abbrev Weight := {m : ℝ → ℝ // Radial m}

namespace Weight

def unit : Weight := ⟨_, Radial.one⟩
def power (j : ℕ) : Weight := ⟨_, Radial.power j⟩
def high (b : ℝ) : Weight := ⟨_, Radial.high b⟩
def ball (p : ℕ) (b : ℝ) : Weight := ⟨_, Radial.ball p b⟩
def prod (m n : Weight) : Weight := ⟨_, Radial.prod m.property n.property⟩

theorem absorb {a b : ℝ} (h : a ≤ b) :
    prod (high b) (high a) = high b := by
  apply Subtype.ext
  funext r
  change (if b < |r| then (1 : ℝ) else 0) * (if a < |r| then 1 else 0) =
    (if b < |r| then 1 else 0)
  by_cases hr : b < |r|
  · rw [if_pos hr, if_pos (h.trans_lt hr), one_mul]
  · rw [if_neg hr, zero_mul]

theorem pow_mul (i j : ℕ) : prod (power i) (power j) = power (i+j) := by
  apply Subtype.ext
  funext r
  exact (pow_add |r| i j).symm

theorem comm (m n : Weight) : prod m n = prod n m := by
  apply Subtype.ext
  funext r
  exact mul_comm (m.val r) (n.val r)

end Weight

/-- Spatial data only. The native realization must give the multiplier
action on the carrier and the diagonal Plancherel formula. No window,
time evolution, approximation estimate or dyadic moment bound enters. -/
structure Calculus (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  μ : H → Measure ℝ
  finite : ∀ f, IsFiniteMeasure (μ f)
  integrable : ∀ (j : ℕ) (f : H), Integrable (fun r : ℝ => |r| ^ j) (μ f)
  act : Weight → H →ₗ[ℝ] H
  unit : ∀ f, act Weight.unit f = f
  product : ∀ m n f, act m (act n f) = act (Weight.prod m n) f
  symmetric : ∀ m f g, ⟪act m f, g⟫ = ⟪f, act m g⟫
  read : ∀ m f, ⟪f, act m f⟫ = ∫ r, m.val r ∂(μ f)

namespace Calculus

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (c : Calculus H)

def moment (j : ℕ) (f : H) : ℝ := ∫ r : ℝ, |r| ^ j ∂(c.μ f)

theorem mass (f : H) : (∫ _r : ℝ, (1 : ℝ) ∂(c.μ f)) = ‖f‖ ^ 2 := by
  calc
    _ = ⟪f, c.act Weight.unit f⟫ := (c.read Weight.unit f).symm
    _ = _ := by rw [c.unit, real_inner_self_eq_norm_sq]

theorem moment_zero (f : H) : c.moment 0 f = ‖f‖ ^ 2 := by
  simpa only [moment, pow_zero] using c.mass f

theorem moment_nonneg (j : ℕ) (f : H) : 0 ≤ c.moment j f :=
  integral_nonneg (fun r => pow_nonneg (abs_nonneg r) j)

theorem square (m : Weight) (f : H) :
    ‖c.act m f‖ ^ 2 = ∫ r, m.val r * m.val r ∂(c.μ f) := by
  rw [← real_inner_self_eq_norm_sq, c.symmetric, c.product]
  exact c.read (Weight.prod m m) f

theorem power_norm (j : ℕ) (f : H) :
    ‖c.act (Weight.power j) f‖ ^ 2 = c.moment (j+j) f := by
  rw [← real_inner_self_eq_norm_sq, c.symmetric, c.product, Weight.pow_mul]
  exact c.read (Weight.power (j+j)) f

/-- Laplacian, as an everywhere defined linear operator on the core.
Its continuity in the inherited L² norm is neither used nor assumed. -/
def lap (f : H) : H := -(c.act (Weight.power 2) f)

theorem diffusion (f : H) : ⟪f, c.lap f⟫ = -c.moment 2 f := by
  rw [lap, inner_neg_right]
  exact congrArg Neg.neg (c.read (Weight.power 2) f)

theorem lap_norm (f : H) : ‖c.lap f‖ ^ 2 = c.moment 4 f := by
  rw [lap, norm_neg]
  exact c.power_norm 2 f

/-- The order-one vector in (113), before any time dependence. -/
theorem two (f : H) : ∃ z : H, c.moment 2 f = ‖z‖ ^ 2 ∧ c.moment 1 f = ⟪f,z⟫ :=
  ⟨c.act (Weight.power 1) f, (c.power_norm 1 f).symm, (c.read (Weight.power 1) f).symm⟩

private theorem lin_orth (b : ℝ) (f g : H) :
    ⟪c.act (Weight.high b) f, c.act (Weight.high b) g⟫ =
      ⟪c.act (Weight.high b) f, g⟫ := by
  rw [c.symmetric, c.product, Weight.absorb le_rfl, c.symmetric]

private theorem lin_bound (b : ℝ) (f : H) : ‖c.act (Weight.high b) f‖ ≤ 1 * ‖f‖ := by
  let w := c.act (Weight.high b) f
  have hh : ‖w‖ ^ 2 ≤ ‖w‖ * ‖f‖ := by
    calc
      _ = ⟪w,w⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪w,f⟫ := c.lin_orth b f f
      _ ≤ _ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  rw [one_mul]
  rcases (norm_nonneg w).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (norm_nonneg f)
  · rw [sq] at hh
    exact le_of_mul_le_mul_left hh hp

/-- Strict high projection. Equality with b belongs to the lower piece. -/
def high (b : ℝ) : H →L[ℝ] H :=
  (c.act (Weight.high b)).mkContinuous 1 (c.lin_bound b)

theorem high_mass (b : ℝ) (f : H) :
    ‖c.high b f‖ ^ 2 = ∫ r, ({r : ℝ | b < |r|} : Set ℝ).indicator
      (fun _ => (1 : ℝ)) r ∂(c.μ f) := by
  change ‖c.act (Weight.high b) f‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, c.lin_orth, c.symmetric, c.read]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  change (if b < |r| then (1 : ℝ) else 0) = _
  by_cases hr : b < |r|
  · rw [if_pos hr, indicator_of_mem (show r ∈ {r : ℝ | b < |r|} from hr)]
  · rw [if_neg hr, indicator_of_notMem (show r ∉ {r : ℝ | b < |r|} from hr)]

def Q (k : ℝ) (i : ℕ) : H →L[ℝ] H := c.high (frequency k i)

theorem orth (k : ℝ) (i : ℕ) (a b : H) :
    ⟪c.Q k i a, c.Q k i b⟫ = ⟪c.Q k i a, b⟫ :=
  c.lin_orth (frequency k i) a b

theorem nested {k : ℝ} (hk : 0 < k) (i : ℕ) (a : H) :
    c.Q k (i+1) (c.Q k i a) = c.Q k (i+1) a := by
  have h : frequency k i ≤ frequency k (i+1) := by
    have hp := frequency_pos hk i
    unfold frequency at hp ⊢
    rw [pow_succ]
    linarith only [hp]
  change c.act (Weight.high (frequency k (i+1))) (c.act (Weight.high (frequency k i)) a) =
    c.act (Weight.high (frequency k (i+1))) a
  rw [c.product, Weight.absorb h]

/-- Terminal energy is that of the actual slice. -/
def moments (d : ℕ) {k : ℝ} (hk : 0 < k) (f : H) :
    Moments d k (‖f‖ ^ 2) (c.moment (d-1) f) (fun i => ‖c.Q k i f‖ ^ 2) := by
  letI : IsFiniteMeasure (c.μ f) := c.finite f
  exact Moments.of_measure (d := d) (Y := fun i => ‖c.Q k i f‖ ^ 2)
    (c.μ f) (fun r => |r|) hk radius_cont.measurable abs_nonneg
    (c.integrable (d-1) f) (c.mass f).le (fun i => c.high_mass (frequency k i) f) rfl

/-- Low moments include any atom at the cutoff. For p > 0 the atom at
zero contributes zero. The p = 0 convention also handles the full mass. -/
def lowMoment (p : ℕ) (b : ℝ) (f : H) : ℝ :=
  ∫ r : ℝ, ({r : ℝ | |r| ≤ b} : Set ℝ).indicator (fun r => |r| ^ p) r ∂(c.μ f)

theorem low_read (p : ℕ) (b : ℝ) (f : H) :
    ‖c.act (Weight.ball p b) f‖ ^ 2 = c.lowMoment p b f := by
  rw [c.square, lowMoment]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  change (if |r| ≤ b then Real.sqrt (|r| ^ p) else 0) *
    (if |r| ≤ b then Real.sqrt (|r| ^ p) else 0) = _
  rcases le_or_gt |r| b with hr | hr
  · rw [if_pos hr, ← sq, Real.sq_sqrt (pow_nonneg (abs_nonneg r) p),
      indicator_of_mem (show r ∈ {r : ℝ | |r| ≤ b} from hr)]
  · rw [if_neg hr.not_ge, zero_mul,
      indicator_of_notMem (show r ∉ {r : ℝ | |r| ≤ b} from hr.not_ge)]

theorem low_bound (p : ℕ) {b : ℝ} (hb : 0 ≤ b) (f : H) :
    c.lowMoment p b f ≤ b ^ p * ‖f‖ ^ 2 := by
  letI : IsFiniteMeasure (c.μ f) := c.finite f
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (c.μ f) := integrable_const _
  have hs : MeasurableSet {r : ℝ | |r| ≤ b} :=
    measurableSet_le radius_cont.measurable measurable_const
  rw [lowMoment, ← c.mass, ← integral_const_mul]
  apply integral_mono ((c.integrable p f).indicator hs) (h1.const_mul (b ^ p))
  intro r
  change _ ≤ b ^ p * 1
  rw [mul_one]
  rcases le_or_gt |r| b with hr | hr
  · rw [indicator_of_mem (show r ∈ {r : ℝ | |r| ≤ b} from hr)]
    exact pow_le_pow_left₀ (abs_nonneg r) hr _
  · rw [indicator_of_notMem (show r ∉ {r : ℝ | |r| ≤ b} from hr.not_ge)]
    exact pow_nonneg hb p

theorem remainder (p : ℕ) (b : ℝ) (f : H) :
    c.moment p f - c.lowMoment p b f =
      ∫ r : ℝ, ({r : ℝ | b < |r|} : Set ℝ).indicator (fun r => |r| ^ p) r ∂(c.μ f) := by
  have hs : MeasurableSet {r : ℝ | |r| ≤ b} :=
    measurableSet_le radius_cont.measurable measurable_const
  rw [moment, lowMoment, ← integral_sub (c.integrable p f) ((c.integrable p f).indicator hs)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  change |r| ^ p - ({t : ℝ | |t| ≤ b} : Set ℝ).indicator (fun t => |t| ^ p) r =
    ({t : ℝ | b < |t|} : Set ℝ).indicator (fun t => |t| ^ p) r
  rcases le_or_gt |r| b with hr | hr
  · simp only [indicator_of_mem (show r ∈ {r : ℝ | |r| ≤ b} from hr),
      indicator_of_notMem (show r ∉ {r : ℝ | b < |r|} from hr.not_gt), sub_self]
  · simp only [indicator_of_notMem (show r ∉ {r : ℝ | |r| ≤ b} from hr.not_ge),
      indicator_of_mem (show r ∈ {r : ℝ | b < |r|} from hr), sub_zero]

/-- Pointwise tail estimate. There is just one multiplier for each p,b. -/
theorem error (p : ℕ) (b : ℝ) (f : H) :
    |c.moment p f - c.lowMoment p b f| * b ≤ c.moment (p+1) f := by
  let S := {r : ℝ | b < |r|}
  let a := S.indicator (fun r => |r| ^ p)
  have hs : MeasurableSet S := measurableSet_lt measurable_const radius_cont.measurable
  have ha : Integrable a (c.μ f) := (c.integrable p f).indicator hs
  have hn : ∀ r, 0 ≤ a r := by
    intro r
    by_cases hr : r ∈ S
    · rw [show a r = |r| ^ p from indicator_of_mem hr _]
      exact pow_nonneg (abs_nonneg r) _
    · exact (indicator_of_notMem hr (fun r => |r| ^ p)).symm.le
  rw [c.remainder, abs_of_nonneg (integral_nonneg hn : 0 ≤ ∫ r, a r ∂(c.μ f)),
    mul_comm, ← integral_const_mul]
  apply integral_mono (ha.const_mul b) (c.integrable (p+1) f)
  intro r
  change b * a r ≤ |r| ^ (p+1)
  by_cases hr : r ∈ S
  · rw [show a r = |r| ^ p from indicator_of_mem hr _, pow_succ, mul_comm b]
    exact mul_le_mul_of_nonneg_left (le_of_lt (show b < |r| from hr)) (pow_nonneg (abs_nonneg r) p)
  · rw [show a r = 0 from indicator_of_notMem hr _, mul_zero]
    exact pow_nonneg (abs_nonneg r) _

/-- Boundedness is proved from the low-moment estimate on every vector. -/
def observe (p : ℕ) {b : ℝ} (hb : 0 ≤ b) : H →L[ℝ] H :=
  (c.act (Weight.ball p b)).mkContinuous (Real.sqrt (b ^ p)) (by
    intro f
    have h := c.low_bound p hb f
    rw [← c.low_read, ← Real.sq_sqrt (pow_nonneg hb p), ← mul_pow] at h
    have hs := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))] at hs)

theorem approx {u : ℝ → H} {T : ℝ} (p : ℕ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, c.moment (p+1) (u t) ≤ C) :
    Approximation u (fun t => c.moment p (u t)) T := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,fun b hb => ⟨c.observe p (zero_le_one.trans hb), ?_⟩⟩
  intro t ht
  change |c.moment p (u t) - ‖c.act (Weight.ball p b) (u t)‖ ^ 2| * b ≤ C
  rw [c.low_read]
  exact (c.error p b (u t)).trans (hc t ht)

/-- The diagonal high pairing supplies both sides of the frequency
comparison without assuming that any frequency sphere has zero mass. -/
theorem high_read (p : ℕ) (b : ℝ) (f : H) :
    ⟪c.high b f, c.act (Weight.power p) f⟫ = c.moment p f - c.lowMoment p b f := by
  change ⟪c.act (Weight.high b) f, c.act (Weight.power p) f⟫ = _
  rw [c.symmetric, c.product, c.read, c.remainder]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  change (if b < |r| then (1 : ℝ) else 0) * |r| ^ p = _
  by_cases hr : b < |r|
  · rw [if_pos hr, one_mul, indicator_of_mem (show r ∈ {r : ℝ | b < |r|} from hr)]
  · rw [if_neg hr, zero_mul, indicator_of_notMem (show r ∉ {r : ℝ | b < |r|} from hr)]

def grad (f : H) : ℝ := Real.sqrt (c.moment 2 f)

theorem grad_sq (f : H) : ⟪f, c.lap f⟫ = -(c.grad f ^ 2) := by
  rw [c.diffusion, grad, Real.sq_sqrt (c.moment_nonneg 2 f)]

theorem commute (k : ℝ) (j : ℕ) (f : H) : c.Q k j (c.lap f) = c.lap (c.Q k j f) := by
  let m := Weight.high (frequency k j)
  change c.act m (-(c.act (Weight.power 2) f)) = -(c.act (Weight.power 2) (c.act m f))
  rw [map_neg, c.product, c.product, Weight.comm m]

theorem below {k : ℝ} (hk : 0 < k) (j : ℕ) (f : H) (h : c.Q k j f = 0) :
    c.grad f ≤ frequency k j * ‖f‖ := by
  have hp := frequency_pos hk j
  have he := c.high_read 2 (frequency k j) f
  change c.high (frequency k j) f = 0 at h
  rw [h, inner_zero_left] at he
  have hl := c.low_bound 2 hp.le f
  rw [← sub_eq_zero.mp he.symm, ← mul_pow] at hl
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_sq (mul_nonneg hp.le (norm_nonneg f))] at hs
  exact hs

theorem above {k : ℝ} (hk : 0 < k) (j : ℕ) (f : H) (h : c.Q k j f = f) :
    frequency k j * ‖f‖ ≤ c.grad f := by
  let b := frequency k j
  have hb : 0 ≤ b := (frequency_pos hk j).le
  have he := c.high_read 2 b f
  have hm := c.high_mass b f
  change c.high b f = f at h
  rw [h, c.read] at he
  rw [h] at hm
  change c.moment 2 f = c.moment 2 f - c.lowMoment 2 b f at he
  have hL : c.lowMoment 2 b f = 0 := by linarith only [he]
  have hs : MeasurableSet {r : ℝ | b < |r|} :=
    measurableSet_lt measurable_const radius_cont.measurable
  letI : IsFiniteMeasure (c.μ f) := c.finite f
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (c.μ f) := integrable_const _
  have hh : (b * ‖f‖) ^ 2 ≤ c.moment 2 f - c.lowMoment 2 b f := by
    rw [mul_pow, hm, ← integral_const_mul, c.remainder]
    apply integral_mono ((h1.indicator hs).const_mul (b ^ 2)) ((c.integrable 2 f).indicator hs)
    intro r
    change b ^ 2 * ({r : ℝ | b < |r|} : Set ℝ).indicator (fun _ => (1 : ℝ)) r ≤
      ({r : ℝ | b < |r|} : Set ℝ).indicator (fun x => |x| ^ 2) r
    by_cases hr : r ∈ {r : ℝ | b < |r|}
    · simp only [indicator_of_mem hr, mul_one]
      exact pow_le_pow_left₀ hb (le_of_lt (show b < |r| from hr)) _
    · simp only [indicator_of_notMem hr, mul_zero, le_refl]
  rw [hL, sub_zero] at hh
  have hsq := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (mul_nonneg hb (norm_nonneg f))] at hsq
  exact hsq

end Calculus

theorem Radial.measurable {m : ℝ → ℝ} (hm : Radial m) : Measurable m := by
  have hr := radius_cont
  induction hm with
  | one => exact measurable_const
  | power j => exact (hr.pow j).measurable
  | high b =>
    exact Measurable.ite (measurableSet_lt measurable_const hr.measurable)
      measurable_const measurable_const
  | ball p b =>
    exact Measurable.ite (measurableSet_le hr.measurable measurable_const)
      (Real.continuous_sqrt.comp (hr.pow p)).measurable measurable_const
  | prod _ _ ih ik => exact ih.mul ik

/-- A way to build the entire calculus. Use angular radius for ω.
For complex Fourier components, take V with its real inner product.
All coefficient identities are a.e., so this works with arbitrary
representatives of L² transforms. The only range assumption is closure
under the listed symbols, with no choice of linear lifts required. -/
structure FourierRange (H X V : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  σ : Measure X
  ω : X → ℝ
  measurable : Measurable ω
  coeff : H → X → V
  mixed : ∀ f g, Integrable (fun x => ⟪coeff f x, coeff g x⟫) σ
  parseval : ∀ f g, ⟪f,g⟫ = ∫ x, ⟪coeff f x, coeff g x⟫ ∂σ
  stable : ∀ (m : Weight) (f : H), ∃ g : H,
    ∀ᵐ x ∂σ, coeff g x = m.val (ω x) • coeff f x

namespace FourierRange

variable {H X V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (A : FourierRange H X V)

theorem unique {f g : H} (h : ∀ᵐ x ∂A.σ, A.coeff f x = A.coeff g x) : f = g := by
  apply ext_inner_right ℝ
  intro z
  rw [A.parseval f z, A.parseval g z]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]

def lift (m : Weight) (f : H) : H := Classical.choose (A.stable m f)

theorem coeff_lift (m : Weight) (f : H) :
    ∀ᵐ x ∂A.σ, A.coeff (A.lift m f) x = m.val (A.ω x) • A.coeff f x :=
  Classical.choose_spec (A.stable m f)

theorem symmetric (m : Weight) (f g : H) : ⟪A.lift m f,g⟫ = ⟪f,A.lift m g⟫ := by
  rw [A.parseval (A.lift m f) g, A.parseval f (A.lift m g)]
  apply integral_congr_ae
  filter_upwards [A.coeff_lift m f, A.coeff_lift m g] with x hf hg
  simp only [hf, hg, real_inner_smul_left, real_inner_smul_right]

/-- Symmetry against arbitrary fields implies real linearity directly. -/
def operator (m : Weight) : H →ₗ[ℝ] H where
  toFun := A.lift m
  map_add' f g := by
    apply ext_inner_right ℝ
    intro z
    rw [A.symmetric, inner_add_left, inner_add_left, A.symmetric m f, A.symmetric m g]
  map_smul' r f := by
    apply ext_inner_right ℝ
    intro z
    change ⟪A.lift m (r • f), z⟫ = ⟪r • A.lift m f, z⟫
    rw [A.symmetric, real_inner_smul_left, real_inner_smul_left, A.symmetric m f]

theorem unit (f : H) : A.lift Weight.unit f = f := by
  apply A.unique
  filter_upwards [A.coeff_lift Weight.unit f] with x hx
  change A.coeff (A.lift Weight.unit f) x = (1 : ℝ) • A.coeff f x at hx
  rwa [one_smul] at hx

theorem product (m n : Weight) (f : H) :
    A.lift m (A.lift n f) = A.lift (Weight.prod m n) f := by
  apply A.unique
  filter_upwards [A.coeff_lift m (A.lift n f), A.coeff_lift n f,
    A.coeff_lift (Weight.prod m n) f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  exact smul_smul (m.val (A.ω x)) (n.val (A.ω x)) (A.coeff f x)

def density (f : H) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (‖A.coeff f x‖ ^ 2)

def energy (f : H) : Measure ℝ :=
  Measure.map A.ω (A.σ.withDensity (A.density f))

theorem density_measurable (f : H) : AEMeasurable (A.density f) A.σ := by
  have he : Integrable (fun x => ‖A.coeff f x‖ ^ 2) A.σ := by
    simpa only [real_inner_self_eq_norm_sq] using A.mixed f f
  exact he.aemeasurable.ennreal_ofReal

theorem density_finite (f : H) : ∀ᵐ x ∂A.σ, A.density f x < ⊤ :=
  Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

theorem weighted (m : Weight) (f : H) :
    (fun x => ⟪A.coeff f x, A.coeff (A.lift m f) x⟫) =ᵐ[A.σ]
      (fun x => (A.density f x).toReal • m.val (A.ω x)) := by
  filter_upwards [A.coeff_lift m f] with x hx
  change ⟪A.coeff f x, A.coeff (A.lift m f) x⟫ =
    (A.density f x).toReal • m.val (A.ω x)
  rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq, density,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

theorem integrable (m : Weight) (f : H) : Integrable m.val (A.energy f) := by
  unfold energy
  apply (integrable_map_measure m.property.measurable.aestronglyMeasurable
    A.measurable.aemeasurable).2
  apply (integrable_withDensity_iff_integrable_smul₀' (A.density_measurable f)
    (A.density_finite f)).2
  exact (A.mixed f (A.lift m f)).congr (A.weighted m f)

theorem finite (f : H) : IsFiniteMeasure (A.energy f) := by
  have h : Integrable (fun _ : ℝ => (1 : ℝ)) (A.energy f) := A.integrable Weight.unit f
  exact (integrable_const_iff.mp h).resolve_left one_ne_zero

theorem read (m : Weight) (f : H) :
    ⟪f, A.lift m f⟫ = ∫ r, m.val r ∂(A.energy f) := by
  rw [A.parseval, energy,
    integral_map A.measurable.aemeasurable m.property.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (A.density_measurable f) (A.density_finite f)]
  exact integral_congr_ae (A.weighted m f)

/-- The spectral measure, finite moments, multiplier algebra and diagonal
quadratic form follow from stable Fourier range and mixed Parseval. -/
def calculus : Calculus H where
  μ := A.energy
  finite := A.finite
  integrable j := A.integrable (Weight.power j)
  act := A.operator
  unit := A.unit
  product := A.product
  symmetric := A.symmetric
  read := A.read

theorem moment_integrable (j : ℕ) (f : H) :
    Integrable (fun x => |A.ω x| ^ j * ‖A.coeff f x‖ ^ 2) A.σ := by
  refine (A.mixed f (A.lift (Weight.power j) f)).congr ?_
  filter_upwards [A.coeff_lift (Weight.power j) f] with x hx
  change ⟪A.coeff f x,A.coeff (A.lift (Weight.power j) f) x⟫ =
    (Weight.power j).val (A.ω x) * ‖A.coeff f x‖ ^ 2
  rw [hx,real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem moment (j : ℕ) (f : H) :
    A.calculus.moment j f = ∫ x, |A.ω x| ^ j * ‖A.coeff f x‖ ^ 2 ∂A.σ := by
  change (∫ r, (Weight.power j).val r ∂(A.energy f)) = _
  rw [← A.read, A.parseval]
  apply integral_congr_ae
  filter_upwards [A.coeff_lift (Weight.power j) f] with x hx
  change ⟪A.coeff f x, A.coeff (A.lift (Weight.power j) f) x⟫ =
    (Weight.power j).val (A.ω x) * ‖A.coeff f x‖ ^ 2
  rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem high_coeff (b : ℝ) (f : H) :
    ∀ᵐ x ∂A.σ, A.coeff (A.calculus.high b f) x =
      (if b < |A.ω x| then (1 : ℝ) else 0) • A.coeff f x :=
  A.coeff_lift (Weight.high b) f

theorem observe_coeff (p : ℕ) {b : ℝ} (hb : 0 ≤ b) (f : H) :
    ∀ᵐ x ∂A.σ, A.coeff (A.calculus.observe p hb f) x =
      (if |A.ω x| ≤ b then Real.sqrt (|A.ω x| ^ p) else 0) • A.coeff f x :=
  A.coeff_lift (Weight.ball p b) f

end FourierRange
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
