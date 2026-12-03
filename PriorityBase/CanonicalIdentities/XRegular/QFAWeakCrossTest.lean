import QFASafeH1Restart.RelativeEnergyTests

/-! Convective cancellation and comparison with compact solenoidal references
for the physical whole-space weak momentum equation. -/
namespace MethbokeAddon.QuasiFeffermanA

open Set MeasureTheory QFA.Representation
open scoped Topology ContDiff

namespace SpatialMomentumTest

/-- The spatial work of transporting the test along b and pairing with c. -/
noncomputable def transportWork (f : SpatialMomentumTest) (b c : SpatialL2) : ℝ :=
  ∫ x : Space, ∑ j : Fin 3, (b x) j * inner ℝ (c x) (fderiv ℝ f.value x (coordinateVector j))

private theorem toSpatialL2_ae (f : SpatialMomentumTest) :
    (⇑f.toSpatialL2) =ᵐ[volume] f.value := MemLp.coeFn_toLp _

/-- Incompressibility makes transport skew on compact test fields. -/
theorem transport_skew {b : SpatialL2} (hb : Solenoidal b) (f g : SpatialMomentumTest) :
    (∫ x : Space, ∑ j : Fin 3, (b x) j *
      (inner ℝ (f.value x) (fderiv ℝ g.value x (coordinateVector j)) +
       inner ℝ (fderiv ℝ f.value x (coordinateVector j)) (g.value x))) = 0 := by
  let ψ := fun x => inner ℝ (f.value x) (g.value x)
  have hc : HasCompactSupport ψ := f.compact_support.mono' (fun x hx =>
    subset_tsupport _ (fun hf => hx (by simp [ψ,hf])))
  have hz := (hb ψ (f.smooth.inner ℝ g.smooth) hc).2
  convert hz using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change _ = inner ℝ ((b x) j) (fderiv ℝ ψ x (coordinateVector j))
  rw [Real.inner_apply, fderiv_inner_apply ℝ (f.smooth.differentiable (by simp) x)
    (g.smooth.differentiable (by simp) x)]

theorem transport_self_cancel {b : SpatialL2} (hb : Solenoidal b) (f : SpatialMomentumTest) :
    f.transportWork b f.toSpatialL2 = 0 := by
  have hz := transport_skew hb f f
  have he : 2 * f.transportWork b f.toSpatialL2 =
      ∫ x : Space, ∑ j : Fin 3, (b x) j *
        (inner ℝ (f.value x) (fderiv ℝ f.value x (coordinateVector j)) +
         inner ℝ (fderiv ℝ f.value x (coordinateVector j)) (f.value x)) := by
    rw [transportWork, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [f.toSpatialL2_ae] with x hx
    rw [Finset.mul_sum, hx]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (fderiv ℝ f.value x (coordinateVector j)) (f.value x)]
    ring
  linarith only [he,hz]

private theorem integrable_transport (f : SpatialMomentumTest) (b c : SpatialL2) :
    Integrable (fun x : Space => ∑ j : Fin 3, (b x) j *
      inner ℝ (c x) (fderiv ℝ f.value x (coordinateVector j))) volume := by
  apply integrable_finsetSum
  intro j _
  let D := fun x => fderiv ℝ f.value x (coordinateVector j)
  have hc : Continuous D := (f.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨K,hK⟩ := (f.compact_support.fderiv_apply ℝ (coordinateVector j)).exists_bound_of_continuous hc
  have hp := ((Lp.memLp b).norm.integrable_mul (Lp.memLp c).norm).mul_const K
  apply hp.mono' (((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable b)).mul ((Lp.aestronglyMeasurable c).inner hc.aestronglyMeasurable))
  filter_upwards with x
  simp only [Pi.mul_apply, norm_mul]

  calc
    _ ≤ ‖b x‖ * (‖c x‖ * ‖D x‖) :=
      mul_le_mul (PiLp.norm_apply_le (b x) j) (norm_inner_le_norm _ _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖b x‖ * (‖c x‖ * K) := by gcongr; exact hK x
    _ = _ := by ring

private theorem transport_sub_left (f : SpatialMomentumTest) (b c z : SpatialL2) :
    f.transportWork (b-c) z = f.transportWork b z - f.transportWork c z := by
  rw [transportWork, transportWork, transportWork,
    ← integral_sub (integrable_transport f b z) (integrable_transport f c z)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub b c] with x hx
  simp only [hx, Pi.sub_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem transport_sub_right (f : SpatialMomentumTest) (b c z : SpatialL2) :
    f.transportWork b (c-z) = f.transportWork b c - f.transportWork b z := by
  rw [transportWork, transportWork, transportWork,
    ← integral_sub (integrable_transport f b c) (integrable_transport f b z)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub c z] with x hx
  simp only [hx, Pi.sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

/-- Against any full-space solenoidal L² velocity, the convection tested
against f splits exactly into the quadratic error and the strong transport
of f paired with that error. -/
theorem convection_relative {b : SpatialL2} (hb : Solenoidal b) (f : SpatialMomentumTest) :
    f.transportWork b b = f.transportWork (b-f.toSpatialL2) (b-f.toSpatialL2) +
      f.transportWork f.toSpatialL2 (b-f.toSpatialL2) := by
  have hz := f.transport_self_cancel hb
  rw [transport_sub_left, transport_sub_right f b, hz, sub_zero]
  abel

/-- After subtracting the strong-reference convection, the tested
nonlinearity costs at most a fixed multiple of the squared velocity error. -/
theorem convection_remainder_bound (f : SpatialMomentumTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : SpatialL2, Solenoidal b →
      ‖f.transportWork b b - f.transportWork f.toSpatialL2 (b-f.toSpatialL2)‖ ≤
        C * ‖b - f.toSpatialL2‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := f.exists_convection_bound
  refine ⟨C,hC,fun b hb => ?_⟩
  rw [f.convection_relative hb, add_sub_cancel_right]
  exact h (fun _ => b - f.toSpatialL2) 0

private theorem transport_smul_left (f : SpatialMomentumTest) (k : ℝ) (b c : SpatialL2) :
    f.transportWork (k • b) c = k * f.transportWork b c := by
  rw [transportWork, transportWork, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul k b] with x hx
  simp only [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem transport_smul_right (f : SpatialMomentumTest) (k : ℝ) (b c : SpatialL2) :
    f.transportWork b (k • c) = k * f.transportWork b c := by
  rw [transportWork, transportWork, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul k c] with x hx
  simp only [hx, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum, mul_left_comm]

private theorem gradient_polarization (d g : Fin 3 → SpatialL2) (k : ℝ) :
    gradientEnergy (fun j => g j - k • d j) + k * (∑ j, inner ℝ (d j) (g j - k • d j)) =
      gradientEnergy g - k * (∑ j, inner ℝ (d j) (g j)) := by
  simp only [gradientEnergy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_sub_sq_real, norm_smul, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (g j) (d j)]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The weak transport, time derivative and viscosity residual of the
comparison η(t)f, evaluated against the weak velocity and gradient errors. -/
noncomputable def separatedResidual (f : SpatialMomentumTest) (d : Fin 3 → SpatialL2)
    (ν : ℝ) (η : ℝ → ℝ) (u : Velocity) (G : WeakGradient) (t : ℝ) : ℝ :=
  let w := u t - η t • f.toSpatialL2
  deriv η t * inner ℝ w f.toSpatialL2 + (η t)^2 * f.transportWork f.toSpatialL2 w +
    ν * η t * (∑ j, inner ℝ (d j) (G t j - η t • d j))


private theorem mixed_transport_cancel {b : SpatialL2} (hb : Solenoidal b)
    (f g : SpatialMomentumTest) :
    f.transportWork b g.toSpatialL2 + g.transportWork b f.toSpatialL2 = 0 := by
  rw [transportWork, transportWork, ← integral_add (integrable_transport _ _ _) (integrable_transport _ _ _)]
  apply Eq.trans _ (transport_skew hb g f)
  apply integral_congr_ae
  filter_upwards [f.toSpatialL2_ae,g.toSpatialL2_ae] with x hx hy
  rw [hx,hy,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add, real_inner_comm (fderiv ℝ g.value x (coordinateVector j))]

private theorem transport_sum_right {n : ℕ} (f : SpatialMomentumTest) (b : SpatialL2)
    (z : Fin n → SpatialL2) :
    f.transportWork b (∑ i, z i) = ∑ i, f.transportWork b (z i) := by
  unfold transportWork
  rw [← integral_finsetSum Finset.univ (fun i _ => integrable_transport f b (z i))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_finsetSum Finset.univ z] with x hx
  rw [hx,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_apply, sum_inner, Finset.mul_sum]

/-- Convective work of an arbitrary finite collection of spatial momentum
tests with the supplied real coefficients. -/
noncomputable def finiteTransport {n : ℕ} (f : Fin n → SpatialMomentumTest)
    (k : Fin n → ℝ) (b c : SpatialL2) : ℝ := ∑ i, k i * (f i).transportWork b c

/-- All mixed interactions in the finite reference's transport against
itself cancel after the two spatial mode indices are exchanged. -/
theorem finite_transport_cancel {n : ℕ} (f : Fin n → SpatialMomentumTest)
    (k : Fin n → ℝ) {b : SpatialL2} (hb : Solenoidal b) :
    finiteTransport f k b (∑ i, k i • (f i).toSpatialL2) = 0 := by
  simp only [finiteTransport, transport_sum_right, transport_smul_right, Finset.mul_sum]
  let F := fun i j => k i * (k j * (f i).transportWork b (f j).toSpatialL2)
  change ∑ i, ∑ j, F i j = 0
  have skew (i j) : F i j = -F j i := by
    dsimp only [F]
    linear_combination k i * k j * (mixed_transport_cancel hb (f i) (f j))
  have hs : (∑ i, ∑ j, F i j) = -(∑ i, ∑ j, F i j) := by
    calc
      _ = ∑ i, ∑ j, -(F j i) := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => skew i j
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  linarith

/-- Exact convection decomposition for a nonseparable finite-test path at
every time when the transporting velocity is solenoidal. -/
theorem finite_convection_relative {n : ℕ} (f : Fin n → SpatialMomentumTest)
    (k : Fin n → ℝ) {b : SpatialL2} (hb : Solenoidal b) :
    let v := ∑ i, k i • (f i).toSpatialL2
    finiteTransport f k b b = finiteTransport f k (b-v) (b-v) + finiteTransport f k v (b-v) := by
  intro v
  have hz : finiteTransport f k b v = 0 := finite_transport_cancel f k hb
  simp only [finiteTransport, transport_sub_left, transport_sub_right (b := b), mul_sub, Finset.sum_sub_distrib] at *
  linarith

/-- The coefficient of the quadratic error depends only on the finite
comparison modes and their time coefficients. -/
theorem finite_transport_bound {n : ℕ} (f : Fin n → SpatialMomentumTest) :
    ∃ C : Fin n → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (k : Fin n → ℝ) (w : SpatialL2),
      ‖finiteTransport f k w w‖ ≤ (∑ i, |k i| * C i) * ‖w‖^2 := by
  choose C hC hc using fun i => (f i).exists_convection_bound
  refine ⟨C,hC,fun k w => ?_⟩
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc i (fun _ => w) 0) (abs_nonneg _)

private theorem finite_kinetic_work {n : ℕ} (f : Fin n → SpatialMomentumTest)
    (η : Fin n → ℝ → ℝ) {T : ℝ} (hη : ∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) :
    let k := fun t => 2 * ∑ i, deriv (η i) t * inner ℝ (finiteTestVelocity f η t) (f i).toSpatialL2
    IntervalIntegrable k volume 0 T ∧ (∫ t in (0 : ℝ)..T, k t) =
      ‖finiteTestVelocity f η T‖^2 - ‖finiteTestVelocity f η 0‖^2 := by
  intro k
  let A := fun i j t => (deriv (η i) t * η j t + η i t * deriv (η j) t) *
    inner ℝ (f i).toSpatialL2 (f j).toSpatialL2
  have ia (i j) : IntervalIntegrable (A i j) volume 0 T :=
    (((hη i).intervalIntegrable_deriv.mul_continuousOn (hη j).continuousOn).add
      ((hη j).intervalIntegrable_deriv.continuousOn_mul (hη i).continuousOn)).mul_const _
  have row (i) : IntervalIntegrable (fun t => ∑ j, A i j t) volume 0 T := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => ia i j) using 1 <;> first | rfl | (funext t; simp only [Finset.sum_apply])
  have gram (t) : ‖finiteTestVelocity f η t‖^2 =
      ∑ i, ∑ j, η i t * η j t * inner ℝ (f i).toSpatialL2 (f j).toSpatialL2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [finiteTestVelocity, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_assoc]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (f i).toSpatialL2]
  have entry (i j) : (∫ t in (0 : ℝ)..T, A i j t) =
      η i T * η j T * inner ℝ (f i).toSpatialL2 (f j).toSpatialL2 -
        η i 0 * η j 0 * inner ℝ (f i).toSpatialL2 (f j).toSpatialL2 := by
    dsimp only [A]
    rw [intervalIntegral.integral_mul_const,(hη i).integral_deriv_mul_eq_sub (hη j),sub_mul]
  have point : k = fun t => ∑ i, ∑ j, A i j t := by
    funext t
    let B := fun i j => deriv (η i) t * (η j t * inner ℝ (f j).toSpatialL2 (f i).toSpatialL2)
    have plus (i j) : A i j t = B i j + B j i := by
      dsimp only [A,B]
      rw [real_inner_comm (f i).toSpatialL2 (f j).toSpatialL2]
      ring
    simp only [k,finiteTestVelocity,sum_inner,real_inner_smul_left,Finset.mul_sum,
      plus, Finset.sum_add_distrib]
    change _ = (∑ i, ∑ j, B i j) + ∑ i, ∑ j, B j i
    rw [Finset.sum_comm (f := fun i j => B j i)]
    dsimp only [B]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [point]
  constructor
  · convert IntervalIntegrable.sum Finset.univ (fun i _ => row i) using 1 <;> first | rfl | (funext t; simp only [Finset.sum_apply])
  · rw [intervalIntegral.integral_finsetSum (fun i _ => row i)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _ => ia _ j), entry,
      Finset.sum_sub_distrib,gram]

/-- The spatial L² gradient of a finite moving test, represented by the same
test vectors as physical viscous work. -/
noncomputable def finiteGradient {n : ℕ} (f : Fin n → SpatialMomentumTest)
    (η : Fin n → ℝ → ℝ) (t : ℝ) (j : Fin 3) : SpatialL2 :=
  ∑ i, η i t • (f i).dissipation_eq_sum.choose j

private theorem finite_dissipation {n : ℕ} (f : Fin n → SpatialMomentumTest)
    (η : Fin n → ℝ → ℝ) (G : WeakGradient) (t : ℝ) :
    ∑ i, η i t * (f i).dissipation G t =
      ∑ j, inner ℝ (finiteGradient f η t j) (G t j) := by
  simp only [finiteGradient,sum_inner,real_inner_smul_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [(f i).dissipation_eq_sum.choose_spec,Finset.mul_sum]

/-- The residual of a finite moving reference, applied to the physical
velocity and gradient differences. -/
noncomputable def finiteResidual {n : ℕ} (f : Fin n → SpatialMomentumTest)
    (η : Fin n → ℝ → ℝ) (ν : ℝ) (u : Velocity) (G : WeakGradient) (t : ℝ) : ℝ :=
  let v := finiteTestVelocity f η t
  let w := u t - v
  let d := finiteGradient f η t
  (∑ i, deriv (η i) t * inner ℝ w (f i).toSpatialL2) +
    finiteTransport f (fun i => η i t) v w + ν * (∑ j, inner ℝ (d j) (G t j - d j))

/-- The native three-dimensional whole-space weak momentum and energy
laws imply relative energy against arbitrary finite sums of smooth compact
solenoidal fields with absolutely continuous time coefficients. -/
theorem finite_relative_energy {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) {n : ℕ}
    (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ)
    (hη : ∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) :
    let v := finiteTestVelocity f η
    let w := fun t => u t - v t
    let d := finiteGradient f η
    ‖w T‖^2 ≤ ‖a - v 0‖^2 - 2 * ∫ t in (0 : ℝ)..T,
      finiteResidual f η ν u G t + finiteTransport f (fun i => η i t) (w t) (w t) +
        ν * gradientEnergy (fun j => G t j - d t j) := by
  intro v w d
  let k := fun t => 2 * ∑ i, deriv (η i) t * inner ℝ (v t) (f i).toSpatialL2
  obtain ⟨ik,hk⟩ := finite_kinetic_work f η hη
  change IntervalIntegrable k volume 0 T at ik
  change (∫ t in (0 : ℝ)..T, k t) = ‖v T‖^2 - ‖v 0‖^2 at hk
  let m := fun t => ∑ i, (deriv (η i) t * (f i).pairing u t +
    η i t * ((f i).convection u t - ν*(f i).dissipation G t))
  have im : IntervalIntegrable m volume 0 T := by
    have I (i) : IntervalIntegrable (fun t => deriv (η i) t * (f i).pairing u t +
        η i t * ((f i).convection u t - ν*(f i).dissipation G t)) volume 0 T := by
      have cp : ContinuousOn ((f i).pairing u) (uIcc 0 T) := by
        rw [uIcc_of_le hT.le]
        exact (hu.continuousOn_test_pairing (f i)).mono fun _ ht => ht.1
      obtain ⟨ic,ig⟩ := hu.integrableOn_test_flux hν (f i) hT
      have iF := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (ic.sub (ig.const_mul ν))
      exact ((hη i).intervalIntegrable_deriv.mul_continuousOn cp).add
        (iF.continuousOn_mul (hη i).continuousOn)
    convert IntervalIntegrable.sum Finset.univ (fun i _ => I i) using 1 <;> first | rfl |
      (funext t; simp only [m,Finset.sum_apply])
  let z := fun t => gradientEnergy (G t)
  have iz : IntervalIntegrable z volume 0 T := hu.energyProfile.gradientEnergy_intervalIntegrable hT
  let r := fun t => finiteResidual f η ν u G t + finiteTransport f (fun i => η i t) (w t) (w t) +
    ν * gradientEnergy (fun j => G t j - d t j)
  have point : ∀ t ∈ Icc 0 T, (-2)*r t = k t - 2*m t - (2*ν)*z t := by
    intro t ht
    let l := fun i => η i t
    have hconv := finite_convection_relative f l (hu.solenoidal t ht.1)
    change finiteTransport f l (u t) (u t) =
      finiteTransport f l (w t) (w t) + finiteTransport f l (v t) (w t) at hconv
    have hg := gradient_polarization (d t) (G t) 1
    simp only [one_smul,one_mul] at hg
    have hm : m t = (∑ i, deriv (η i) t * inner ℝ (u t) (f i).toSpatialL2) +
        finiteTransport f l (u t) (u t) - ν * (∑ j, inner ℝ (d t j) (G t j)) := by
      change _ = _ + _ - ν * (∑ j, inner ℝ (finiteGradient f η t j) (G t j))
      rw [← finite_dissipation]
      simp only [m,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        SpatialMomentumTest.pairing_eq_inner,finiteTransport,Finset.mul_sum,l]
      rw [add_sub_assoc]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      ring
    dsimp only [r,finiteResidual,w]
    change -2 * (((∑ i, deriv (η i) t * inner ℝ (u t - v t) (f i).toSpatialL2) +
      finiteTransport f l (v t) (w t) + ν * ∑ j, inner ℝ (d t j) (G t j - d t j)) +
      finiteTransport f l (w t) (w t) + ν * gradientEnergy (fun j => G t j - d t j)) = _
    rw [hm,hconv]
    simp only [k,z,inner_sub_left,mul_sub,Finset.sum_sub_distrib]
    linear_combination (-2*ν)*hg
  have integrated : (-2) * (∫ t in (0 : ℝ)..T, r t) =
      (∫ t in (0 : ℝ)..T, k t) - 2 * (∫ t in (0 : ℝ)..T, m t) -
        (2*ν) * (∫ t in (0 : ℝ)..T, z t) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr (by simpa only [Set.EqOn, uIcc_of_le hT.le] using fun _ => point _),
      intervalIntegral.integral_sub (ik.sub (im.const_mul 2)) (iz.const_mul (2*ν)),
      intervalIntegral.integral_sub ik (im.const_mul 2)]
    simp only [intervalIntegral.integral_const_mul]
  have finite := hu.finite_test_relative_energy hν hT f η hη
  change ‖w T‖^2 + 2*ν*(∫ t in (0 : ℝ)..T, z t) ≤ ‖a - v 0‖^2 +
    (‖v T‖^2 - ‖v 0‖^2) - 2*(∫ t in (0 : ℝ)..T, m t) at finite
  change ‖w T‖^2 ≤ ‖a - v 0‖^2 - 2 * ∫ t in (0 : ℝ)..T, r t
  linarith only [hk,finite,integrated]
/-- The physical weak equation gives relative energy against every absolutely
continuous scalar multiple of a compact solenoidal reference. The residual
is linear in the velocity and gradient errors. The transport of the error
is quadratic and the remaining gradient term has dissipative sign. -/
theorem separated_relative_energy (f : SpatialMomentumTest) {ν T : ℝ}
    (hν : 0 ≤ ν) (hT : 0 < T) {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν a u G) (η : ℝ → ℝ) (hη : AbsolutelyContinuousOnInterval η 0 T) :
    let d := f.dissipation_eq_sum.choose
    let w := fun t => u t - η t • f.toSpatialL2
    ‖w T‖^2 ≤ ‖a - η 0 • f.toSpatialL2‖^2 -
      2 * ∫ t in (0 : ℝ)..T, f.separatedResidual d ν η u G t +
        η t * f.transportWork (w t) (w t) + ν * gradientEnergy (fun j => G t j - η t • d j) := by

  have h := finite_relative_energy hν hT hu (n := 1) (fun _ => f) (fun _ => η) (fun _ => hη)
  simpa only [finiteTestVelocity,finiteResidual,finiteTransport,finiteGradient,separatedResidual,
    Fin.sum_univ_one,transport_smul_left,real_inner_smul_left,Finset.mul_sum,sq,mul_assoc] using h

end SpatialMomentumTest
end MethbokeAddon.QuasiFeffermanA
