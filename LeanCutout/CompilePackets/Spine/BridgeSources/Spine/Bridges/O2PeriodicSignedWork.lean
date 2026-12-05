import Spine.Bridges.DimensionalGGHMMSM
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.ENNReal.BigOperators

/-!
# O2: periodic critical admission through signed weighted work

Candidate receiving bridge for the native MMSM HilbertAdmission predicate.
No critical Sobolev membership of a weak trajectory is assumed beforehand.
All Fourier energies before the monotone limit are finite sums on the
physical torus. The work is the signed Fourier coefficient of the actual
quadratic convection paired with the original velocity, not an arbitrary
forcing envelope.

The finite-mode weak-equation calibration (Bessel, integrability and the
integrated modal identity) and the uniform cofinal signed-work cap are
explicit analytical inputs. The latter is the unresolved O2 estimate in
dimensions >=5. This file must not be interpreted as a proof of universal
admission or as a work-pass/certification receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicSignedWork

open MeasureTheory Set Filter
open scoped ENNReal BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM

noncomputable section

abbrev Lattice (d : ℕ) := Fin d → ℤ

def waveRadius (d : ℕ) (k : Lattice d) : ℝ :=
  2 * Real.pi * ‖latticeVector d k‖

def modeSq (d m : ℕ) (a : Field (periodic d)) (k : Lattice d) : ℝ :=
  if k = 0 then 0 else waveRadius d k ^ m * ‖torusFourier d a k‖^2

def finiteSq (d m : ℕ) (F : Finset (Lattice d)) (a : Field (periodic d)) : ℝ :=
  ∑ k ∈ F, modeSq d m a k

theorem waveRadius_nonneg (d : ℕ) (k : Lattice d) : 0 ≤ waveRadius d k := by
  unfold waveRadius
  positivity

theorem modeSq_nonneg (d m : ℕ) (a : Field (periodic d)) (k : Lattice d) :
    0 ≤ modeSq d m a k := by
  unfold modeSq
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (waveRadius_nonneg d k) _) (sq_nonneg _)

theorem finiteSq_nonneg (d m : ℕ) (F : Finset (Lattice d)) (a : Field (periodic d)) :
    0 ≤ finiteSq d m F a :=
  Finset.sum_nonneg (fun k _ => modeSq_nonneg d m a k)

theorem finiteSq_mono (d m : ℕ) {F G : Finset (Lattice d)}
    (h : F ⊆ G) (a : Field (periodic d)) : finiteSq d m F a ≤ finiteSq d m G a :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun k _ _ => modeSq_nonneg d m a k)

theorem torusSq_modes (d m : ℕ) (a : Field (periodic d)) :
    torusSq d m a = ∑' k : Lattice d, ENNReal.ofReal (modeSq d m a k) := by
  unfold torusSq modeSq waveRadius
  apply tsum_congr
  intro k
  by_cases hk : k = 0 <;> simp [hk]

/-- Unprojected negative convection coefficient; pressure/projector drops
from the modal energy pairing with the divergence-free velocity. The
calibration below must be derived from the native weak equation. -/
def convForce (d : ℕ) (a : Field (periodic d)) (k : Lattice d) :
    EuclideanSpace ℂ (Fin d) :=
  (-Complex.I) • (∫ x, UnitAddTorus.mFourier (-k) x •
    complexify d (⟪(2 * Real.pi : ℝ) • latticeVector d k, a x⟫_ℝ • a x)
      ∂(periodic d).μ)

def signedWork (d q : ℕ) (F : Finset (Lattice d))
    (a : Field (periodic d)) : ℝ :=
  ∑ k ∈ F, if k = 0 then 0 else
    2 * waveRadius d k ^ q * ⟪convForce d a k, torusFourier d a k⟫_ℝ

/-- The time cutoff has zero initial value and value one at T. -/
def momentWeight (q : ℕ) (T t : ℝ) : ℝ := (t / T)^(q+1)

def momentRate (q : ℕ) (T t : ℝ) : ℝ :=
  ((q : ℝ) + 1) * (t / T)^q / T

/-- A convenient nonsharp absorption error, valid even without a lower
bound on the positive wave radii. -/
def weightError (q : ℕ) (ν T : ℝ) : ℝ :=
  ((q : ℝ) + 1) * (max 1 (((q : ℝ) + 1) / (ν * T)))^q / T

def halfWeight (q : ℕ) : ℝ := (1/2 : ℝ)^(q+1)

/-- Scalar weighted absorption with no regularity or PDE assumptions. -/
theorem normalized_absorption (q : ℕ) {x r v : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hr : 0 ≤ r) (hv : 0 < v) :
    ((q : ℝ)+1)*x^q*r^q ≤
      v*x^(q+1)*r^(q+2) + ((q : ℝ)+1)*(max 1 (((q : ℝ)+1)/v))^q := by
  let c : ℝ := (q : ℝ)+1
  let b : ℝ := max 1 (c/v)
  change c*x^q*r^q ≤ v*x^(q+1)*r^(q+2) + c*b^q
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : 0 ≤ b := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  by_cases h : c ≤ v*x*r^2
  · calc
      c*x^q*r^q = c*(x^q*r^q) := by ring
      _ ≤ (v*x*r^2)*(x^q*r^q) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg hx _) (pow_nonneg hr _))
      _ = v*x^(q+1)*r^(q+2) := by simp only [pow_add, pow_one]; ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hc (pow_nonneg hb _))
  · have hxr : x*r ≤ b := by
      by_cases hsmall : r ≤ 1
      · have hh : x*r ≤ 1*1 := mul_le_mul hx1 hsmall hr zero_le_one
        exact (by simpa using hh : x*r ≤ 1).trans (le_max_left _ _)
      · have hrr : r ≤ r^2 := calc
          r = r*1 := by ring
          _ ≤ r*r := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hsmall)) hr
          _ = r^2 := by ring
        calc
          x*r ≤ x*r^2 := mul_le_mul_of_nonneg_left hrr hx
          _ ≤ c/v := (le_div_iff₀ hv).2 (by
            have hh : v*x*r^2 ≤ c := (lt_of_not_ge h).le
            simpa only [mul_assoc, mul_left_comm, mul_comm] using hh)
          _ ≤ b := le_max_right _ _
    calc
      c*x^q*r^q = c*(x*r)^q := by rw [mul_pow]; ring
      _ ≤ c*b^q := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hx hr) hxr _) hc
      _ ≤ _ := le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hv.le (pow_nonneg hx _)) (pow_nonneg hr _))

theorem time_weight_absorption (q : ℕ) {ν T t r : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T) (hr : 0 ≤ r) :
    momentRate q T t * r^q ≤
      ν * momentWeight q T t * r^(q+2) + weightError q ν T := by
  have hx : 0 ≤ t/T := div_nonneg ht.1 hT.le
  have hx1 : t/T ≤ 1 := (div_le_iff₀ hT).2 (by simpa using ht.2)
  have h := normalized_absorption q hx hx1 hr (mul_pos hν hT)
  unfold momentRate momentWeight weightError
  calc
    (((q : ℝ)+1)*(t/T)^q/T)*r^q = (((q : ℝ)+1)*(t/T)^q*r^q)/T := by ring
    _ ≤ ((ν*T)*(t/T)^(q+1)*r^(q+2) +
      ((q : ℝ)+1)*(max 1 (((q : ℝ)+1)/(ν*T)))^q)/T :=
        div_le_div_of_nonneg_right h hT.le
    _ = _ := by field_simp [hT.ne', hν.ne'] <;> ring

/-- The weighted error is paid by the kinetic charge of the very same
finite set; no high-order initial energy is needed. -/
theorem finite_absorption (d q : ℕ) (F : Finset (Lattice d))
    (a : Field (periodic d)) {ν T t : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T) :
    momentRate q T t * finiteSq d q F a ≤
      ν * momentWeight q T t * finiteSq d (q+2) F a +
      weightError q ν T * finiteSq d 0 F a := by
  classical
  unfold finiteSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = 0
  · simp [modeSq, hk]
  · simp only [modeSq, hk, if_false, pow_zero, one_mul]
    have h := time_weight_absorption q hν hT ht (waveRadius_nonneg d k)
    calc
      _ = (momentRate q T t * waveRadius d k ^ q) * ‖torusFourier d a k‖^2 := by ring
      _ ≤ (ν * momentWeight q T t * waveRadius d k ^ (q+2) +
        weightError q ν T) * ‖torusFourier d a k‖^2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring

/-- Kinetic control is already a consequence of the actual weak-path
energy inequality, regardless of spatial dimension. -/
theorem path_kinetic {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    ‖p.1 t‖^2 ≤ ‖a‖^2 := by
  have hn : 0 ≤ ∫ r in Icc 0 t, dissip (periodic d) p.2.grad r :=
    integral_nonneg (fun _ => integral_nonneg (fun _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ 2*ν by positivity) hn)).trans
    (p.2.energy t ht)

/-- This calibration is at finite Fourier resolution, including on rough
LH paths. It is not a critical Sobolev estimate or the desired admission.
Its proof requires Bessel and solenoidal trigonometric tests of the
native weak momentum equation. No whole-path energy equality is used. -/
structure FiniteBalance (d q : ℕ) (ν T : ℝ) (a : Field (periodic d))
    (p : LHPath (periodic d) ν a) : Prop where
  bessel : ∀ (F : Finset (Lattice d)) (t : ℝ), t ∈ Icc 0 T →
    finiteSq d 0 F (p.1 t) ≤ ‖p.1 t‖^2
  criticalIntegrable : ∀ F, IntegrableOn
    (fun t => finiteSq d (q+2) F (p.1 t)) (Icc 0 T)
  weightedIntegrable : ∀ F, IntegrableOn
    (fun t => momentWeight q T t * finiteSq d (q+2) F (p.1 t)) (Icc 0 T)
  rateIntegrable : ∀ F, IntegrableOn
    (fun t => momentRate q T t * finiteSq d q F (p.1 t)) (Icc 0 T)
  workIntegrable : ∀ F, IntegrableOn
    (fun t => momentWeight q T t * signedWork d q F (p.1 t)) (Icc 0 T)
  identity : ∀ F,
    finiteSq d q F (p.1 T) +
      2*ν*(∫ t in Icc 0 T, momentWeight q T t * finiteSq d (q+2) F (p.1 t)) =
      (∫ t in Icc 0 T, momentRate q T t * finiteSq d q F (p.1 t)) +
      (∫ t in Icc 0 T, momentWeight q T t * signedWork d q F (p.1 t))

def workIntegral (d q : ℕ) (T : ℝ) (F : Finset (Lattice d))
    (u : ℝ → Field (periodic d)) : ℝ :=
  ∫ t in Icc 0 T, momentWeight q T t * signedWork d q F (u t)

/-- Weighted finite-mode estimate: all nonlinear contributions retain
their signs. The only other term is the low-order initial energy. -/
theorem weighted_budget {d q : ℕ} {ν T : ℝ} {a : Field (periodic d)}
    {p : LHPath (periodic d) ν a} (hν : 0 < ν) (hT : 0 < T)
    (C : FiniteBalance d q ν T a p) (F : Finset (Lattice d)) :
    ν*(∫ t in Icc 0 T, momentWeight q T t * finiteSq d (q+2) F (p.1 t)) ≤
      T*(weightError q ν T * ‖a‖^2) + workIntegral d q T F p.1 := by
  let E := weightError q ν T * ‖a‖^2
  have he : 0 ≤ weightError q ν T := by
    unfold weightError
    positivity
  have hi : IntegrableOn (fun _ : ℝ => E) (Icc 0 T) :=
    integrableOn_const (by simp)
  have hdom : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      momentRate q T t * finiteSq d q F (p.1 t) ≤
        ν*(momentWeight q T t * finiteSq d (q+2) F (p.1 t)) + E := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have H := finite_absorption d q F (p.1 t) hν hT ht
    have K := (C.bessel F t ht).trans (path_kinetic p hν ht.1)
    calc
      _ ≤ ν * momentWeight q T t * finiteSq d (q+2) F (p.1 t) +
        weightError q ν T * finiteSq d 0 F (p.1 t) := H
      _ ≤ _ := by
        dsimp only [E]
        rw [mul_assoc]
        exact add_le_add_right (mul_le_mul_of_nonneg_left K he) _
  have H := integral_mono_ae (C.rateIntegrable F)
    (((C.weightedIntegrable F).const_mul ν).add hi) hdom
  have hconst : (∫ _ : ℝ in Icc 0 T, E) = T*E := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  change (∫ t in Icc (0 : ℝ) T, momentRate q T t * finiteSq d q F (p.1 t)) ≤
    ∫ t in Icc (0 : ℝ) T, ν * (momentWeight q T t * finiteSq d (q+2) F (p.1 t)) + E at H
  rw [integral_add ((C.weightedIntegrable F).const_mul ν) hi,
    integral_const_mul, hconst] at H
  have hid := C.identity F
  have hpos := finiteSq_nonneg d q F (p.1 T)
  unfold workIntegral
  dsimp only [E] at H
  linarith only [H, hid, hpos]

/-- A signed cap on an individual cutoff controls its critical charge
on the late half-window, using only the weighted budget. -/
theorem finite_late_budget {d q : ℕ} {ν T b : ℝ} {a : Field (periodic d)}
    {p : LHPath (periodic d) ν a} (hν : 0 < ν) (hT : 0 < T)
    (C : FiniteBalance d q ν T a p) (F : Finset (Lattice d))
    (cap : workIntegral d q T F p.1 ≤
      ν * halfWeight q * (T/2*b) - T*(weightError q ν T * ‖a‖^2)) :
    (∫ t in Ioo (T/2) T, finiteSq d (q+2) F (p.1 t)) ≤ T/2*b := by
  have sub : Ioo (T/2) T ⊆ Icc (0 : ℝ) T := by
    intro t ht
    exact ⟨(lt_trans (by positivity : 0 < T/2) ht.1).le, ht.2.le⟩
  have dom : ∀ᵐ t ∂volume.restrict (Ioo (T/2) T),
      halfWeight q * finiteSq d (q+2) F (p.1 t) ≤
      momentWeight q T t * finiteSq d (q+2) F (p.1 t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hx : (1/2 : ℝ) ≤ t/T := (le_div_iff₀ hT).2 (by linarith only [ht.1])
    apply mul_le_mul_of_nonneg_right _ (finiteSq_nonneg d (q+2) F (p.1 t))
    unfold halfWeight momentWeight
    exact pow_le_pow_left₀ (by norm_num) hx _
  have H := integral_mono_ae
    (((C.criticalIntegrable F).mono_set sub).const_mul (halfWeight q))
    ((C.weightedIntegrable F).mono_set sub) dom
  rw [integral_const_mul] at H
  have H' := setIntegral_mono_set (C.weightedIntegrable F)
    (show ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      0 ≤ momentWeight q T t * finiteSq d (q+2) F (p.1 t) from by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact mul_nonneg (pow_nonneg (div_nonneg ht.1 hT.le) _)
          (finiteSq_nonneg d (q+2) F (p.1 t)))
    (.of_forall fun _ ht => sub ht)
  have L := H.trans H'
  have K := weighted_budget hν hT C F
  have pos : 0 < ν * halfWeight q := by unfold halfWeight; positivity
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ν*(halfWeight q * (∫ t in Ioo (T/2) T, finiteSq d (q+2) F (p.1 t))) := by ring
    _ ≤ ν*(∫ t in Icc 0 T, momentWeight q T t * finiteSq d (q+2) F (p.1 t)) :=
      mul_le_mul_of_nonneg_left L hν.le
    _ ≤ T*(weightError q ν T * ‖a‖^2) + workIntegral d q T F p.1 := K
    _ ≤ _ := by linarith only [cap]

/-- The budget need hold only for a cofinal family of finite cutoffs.
This allows signed cancellation at larger cutoffs without imposing a
bound on every partial sum of signed work. -/
theorem cofinal_late_budget {d q : ℕ} {ν T b : ℝ} {a : Field (periodic d)}
    {p : LHPath (periodic d) ν a} (hν : 0 < ν) (hT : 0 < T)
    (C : FiniteBalance d q ν T a p)
    (cap : ∀ F : Finset (Lattice d), ∃ G : Finset (Lattice d), F ⊆ G ∧
      workIntegral d q T G p.1 ≤
        ν * halfWeight q * (T/2*b) - T*(weightError q ν T * ‖a‖^2))
    (F : Finset (Lattice d)) :
    (∫ t in Ioo (T/2) T, finiteSq d (q+2) F (p.1 t)) ≤ T/2*b := by
  obtain ⟨G, hFG, hG⟩ := cap F
  have sub : Ioo (T/2) T ⊆ Icc (0 : ℝ) T := by
    intro t ht
    exact ⟨(lt_trans (by positivity : 0 < T/2) ht.1).le, ht.2.le⟩
  exact (integral_mono_ae ((C.criticalIntegrable F).mono_set sub)
    ((C.criticalIntegrable G).mono_set sub)
    (.of_forall fun t => finiteSq_mono d (q+2) hFG (p.1 t))).trans
      (finite_late_budget hν hT C G hG)

/-- Pass from finite cutoffs to the native extended Fourier charge via
monotone summation. This never converts an infinite norm to real zero. -/
theorem full_late_budget {d m : ℕ} {T b : ℝ}
    (u : ℝ → Field (periodic d))
    (hi : ∀ F : Finset (Lattice d), IntegrableOn
      (fun t => finiteSq d m F (u t)) (Ioo (T/2) T))
    (cap : ∀ F : Finset (Lattice d),
      (∫ t in Ioo (T/2) T, finiteSq d m F (u t)) ≤ T/2*b) :
    (∫⁻ t in Ioo (T/2) T, torusSq d m (u t)) ≤ ENNReal.ofReal (T/2*b) := by
  classical
  let μ := volume.restrict (Ioo (T/2) T)
  have hm (k : Lattice d) : AEMeasurable
      (fun t => ENNReal.ofReal (modeSq d m (u t) k)) μ := by
    have h : Integrable (fun t => modeSq d m (u t) k) μ := by
      change IntegrableOn (fun t => modeSq d m (u t) k) (Ioo (T/2) T)
      simpa only [finiteSq, Finset.sum_singleton] using hi ({k} : Finset (Lattice d))
    exact h.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change (∫⁻ t, torusSq d m (u t) ∂μ) ≤ _
  simp_rw [torusSq_modes]
  rw [lintegral_tsum hm, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← lintegral_finsetSum' F (fun k _ => hm k)]
  calc
    _ = ∫⁻ t, ENNReal.ofReal (finiteSq d m F (u t)) ∂μ := by
      apply lintegral_congr
      intro t
      exact (ENNReal.ofReal_sum_of_nonneg (fun k _ => modeSq_nonneg d m (u t) k)).symm
    _ = ENNReal.ofReal (∫ t, finiteSq d m F (u t) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi F)
        (.of_forall fun t => finiteSq_nonneg d m F (u t))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (cap F)

/-- A common late-window average yields a bound on the actual native
supremum of essential infima. The common strict margin is essential. -/
theorem Q_le_of_uniform_late_cap {d m : ℕ} {ν T b : ℝ} {a : Field (periodic d)}
    (hT : 0 < T) (hb : 0 ≤ b)
    (cap : ∀ p : LHPath (periodic d) ν a,
      (∫⁻ t in Ioo (T/2) T, torusSq d m (p.1 t)) ≤ ENNReal.ofReal (T/2*b)) :
    Q (periodic d) (torusSq d m) ν T a ≤ ENNReal.ofReal b := by
  unfold Q
  apply iSup_le
  intro p
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  let μ' := volume.restrict (Ioo (T/2) T)
  let f := fun t => torusSq d m (p.1 t)
  have sub : Ioo (T/2) T ⊆ Ioo (0 : ℝ) T := by
    intro t ht
    exact ⟨lt_trans (by positivity : 0 < T/2) ht.1, ht.2⟩
  have h : ∀ᵐ t ∂μ', essInf f μ ≤ f t :=
    (ae_essInf_le (f:=f) (μ:=μ)).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl))
  have mass : μ' univ = ENNReal.ofReal (T/2) := by
    change (volume.restrict (Ioo (T/2) T)) univ = _
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    ring
  have L : essInf f μ * ENNReal.ofReal (T/2) ≤ ∫⁻ t, f t ∂μ' := by
    simpa only [lintegral_const, mass] using lintegral_mono_ae h
  have K : essInf f μ * ENNReal.ofReal (T/2) ≤
      ENNReal.ofReal b * ENNReal.ofReal (T/2) := by
    calc
      _ ≤ ENNReal.ofReal (T/2*b) := L.trans (cap p)
      _ = _ := by rw [mul_comm (T/2) b, ENNReal.ofReal_mul hb]
  change essInf f μ ≤ ENNReal.ofReal b
  by_contra! hn
  exact (not_lt_of_ge K)
    (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (by positivity : 0 < T/2)).ne'
      (by simp) hn)

def NativeFiniteBalance (d q : ℕ) (ν : ℝ) : Prop :=
  ∀ (a : Field (periodic d)) (p : LHPath (periodic d) ν a) (T : ℝ),
    0 < T → FiniteBalance d q ν T a p

/-- Only one common finite horizon and one strict common margin are
required. Each individual weak path can have its own cofinal sequence
of good cutoffs. The work cap is a signed upper bound, not an absolute
value estimate, and need not bound any early critical norm. -/
def SignedWorkBudget (d q : ℕ) (D ν : ℝ) : Prop :=
  ∀ a : Field (periodic d), Admissible (periodic d) a →
    ∃ T b : ℝ, 0 < T ∧ 0 ≤ b ∧ ENNReal.ofReal b < criticalThreshold D ν ∧
      ∀ p : LHPath (periodic d) ν a, ∀ F : Finset (Lattice d),
        ∃ G : Finset (Lattice d), F ⊆ G ∧
          workIntegral d q T G p.1 ≤
            ν * halfWeight q * (T/2*b) - T*(weightError q ν T * ‖a‖^2)

/-- Native O2 receiving theorem in dimensions >=4. It does not assert
that the nonlinear signed cap or the finite-mode calibration has been
discharged. In dimensions >=5 the cap is the new analytical frontier. -/
theorem O2_PERIODIC_ADMISSION_OF_SIGNED_WORK (d : ℕ) (hd : 4 ≤ d)
    (D ν : ℝ) (hν : 0 < ν)
    (calibration : NativeFiniteBalance d (d-4) ν)
    (budget : SignedWorkBudget d (d-4) D ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν := by
  intro a ha
  obtain ⟨T, b, hT, hb, hsmall, hcap⟩ := budget a ha
  have hm : d-4+2 = d-2 := by omega
  have late : ∀ p : LHPath (periodic d) ν a,
      (∫⁻ t in Ioo (T/2) T, torusSq d (d-4+2) (p.1 t)) ≤ ENNReal.ofReal (T/2*b) := by
    intro p
    have C := calibration a p T hT
    have sub : Ioo (T/2) T ⊆ Icc (0 : ℝ) T := by
      intro t ht
      exact ⟨(lt_trans (by positivity : 0 < T/2) ht.1).le, ht.2.le⟩
    exact full_late_budget p.1
      (fun F => (C.criticalIntegrable F).mono_set sub)
      (cofinal_late_budget hν hT C (hcap p))
  rw [hm] at late
  exact ⟨T, hT, (Q_le_of_uniform_late_cap hT hb late).trans_lt hsmall⟩

#check @normalized_absorption
#check @weighted_budget
#check @full_late_budget
#check @O2_PERIODIC_ADMISSION_OF_SIGNED_WORK

end
end AttackOnStokes.Bridges.O2PeriodicSignedWork
