import MMSMPhysical.LocalNative.PWBridges.Spine.Periodic
import MMSMPhysical.LocalNative.PWBridges.Spine.Readout
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusEquations
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusSymbol

/-!
The periodic observation in PWBridges uses exactly one extra Bessel order.
At that order the coefficient kernel is square summable. We sum after
evaluation on each input, and only then bundle the linear and bilinear maps.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 180000

namespace MMSMPhysical.LocalNative.PWBridges.Native
open CXCore Deterministic
variable {d : ℕ}

namespace PeriodicReadout
open AttackOnStokes.Bridges.D2_TORUS
open PW.TorusPolarization
local notation "V" => Chart.X (lattice d)

private def weight (k : Mode d) : ℝ :=
  (Real.sqrt ((lattice d).bessel k ^ d))⁻¹ * ((lattice d).bessel k)⁻¹

private theorem coord_le (k : Mode d) (i : Fin d) : |(k i : ℝ)| ≤ (lattice d).bessel k := by
  refine le_trans ?_ (rho_le_bessel (lattice d) k)
  apply (sq_le_sq₀ (abs_nonneg _) ((lattice d).nonneg _)).mp
  have he : (latticeSq k : ℝ) = Primes.squaredRadius k := by
    simp [latticeSq,Primes.squaredRadius]
  have hp : 0 ≤ (latticeSq k : ℝ) := by
    rw [he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (k i : ℝ) ^ 2 ≤ Primes.squaredRadius k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  change |(k i : ℝ)| ^ 2 ≤ (2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hp,he]
  exact hs.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hs)
    (by nlinarith [Real.pi_gt_three]))

private theorem weight_sq (k : Mode d) :
    weight k ^ 2 = ((lattice d).bessel k ^ (d+2))⁻¹ := by
  rw [weight,mul_pow,inv_pow,inv_pow,
    Real.sq_sqrt (pow_nonneg ((lattice d).bessel_pos k).le _),pow_add,mul_inv_rev,mul_comm]

private theorem weight_sum (d : ℕ) : Summable (fun k : Mode d => weight k ^ 2) := by
  let C := ((d : ℝ) + 1) ^ (d+1)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((inverse_weight_summable d).mul_left C)
  intro k
  let b := (lattice d).bessel k
  have hb : 1 ≤ b := (lattice d).one_le_bessel k
  have hp : 0 < b := zero_lt_one.trans_le hb
  have hs : (∑ j, |(k j : ℝ)|) ≤ d * b := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => coord_le k j)
  have hw : Primes.weight (d+1) k ≤ C * b ^ (d+1) := by
    dsimp only [Primes.weight,C]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hw' : 0 < Primes.weight (d+1) k := by unfold Primes.weight; positivity
  rw [weight_sq]
  change (b ^ (d+2))⁻¹ ≤ _
  rw [← div_eq_mul_inv,le_div_iff₀ hw',inv_mul_le_iff₀ (by positivity : 0 < b^(d+2)),
    mul_comm (b^(d+2))]
  exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega))
    (by unfold C; positivity))

private def cost (d : ℕ) := (∑' k : Mode d, weight k ^ 2) + 1

private theorem cost_nonneg (d : ℕ) : 0 ≤ cost d :=
  add_nonneg (tsum_nonneg fun _ => sq_nonneg _) zero_le_one

def coeff (i : Fin d) (k : Mode d) : V →L[ℝ] ℂ :=
  weight k • PW.TorusEvaluation.coordinate k i

private theorem mass_le (x : V) (s : Finset (Mode d)) :
    ∑ k ∈ s, ‖x.val k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [(lattice d).mass,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  change _ ≤ ∫⁻ k, ENNReal.ofReal (‖x.val k‖ ^ 2) ∂Measure.count
  rw [lintegral_count,ENNReal.tsum_eq_iSup_sum]
  exact le_iSup_of_le s le_rfl

/-- A scaled Young inequality gives a linear bound for every finite sum. -/
private theorem partial_bound (i : Fin d) (x : V) (s : Finset (Mode d)) :
    ∑ k ∈ s, ‖coeff i k x‖ ≤ cost d * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  refine le_of_mul_le_mul_right ?_ hp
  have h (k : Mode d) :
      ‖coeff i k x‖ * ‖x‖ ≤ weight k ^ 2 * ‖x‖ ^ 2 + ‖x.val k‖ ^ 2 := by
    have hw : 0 ≤ weight k := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_nonneg.mpr ((lattice d).bessel_pos k).le)
    change ‖weight k • x.val k i‖ * ‖x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hw]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (x.val k) i) hw) hp.le) ?_
    nlinarith only [sq_nonneg (weight k * ‖x‖ - ‖x.val k‖),
      sq_nonneg (weight k * ‖x‖),sq_nonneg ‖x.val k‖]
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    ((weight_sum d).sum_le_tsum s (fun _ _ => sq_nonneg _)) (sq_nonneg _)) (mass_le x s)).trans ?_
  unfold cost
  exact le_of_eq (by ring)

theorem coeff_abs (i : Fin d) (x : V) : Summable (fun k => ‖coeff i k x‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (partial_bound i x)

private theorem coeff_bound (i : Fin d) (x : V) :
    (∑' k, ‖coeff i k x‖) ≤ cost d * ‖x‖ :=
  le_of_tendsto (coeff_abs i x).hasSum (.of_forall (partial_bound i x))

private theorem coeff_spec (hd : 2 ≤ d) {z : V} (hz : z ∈ (lattice d).smoothCore)
    (x : Periodic.Space d) (i : Fin d) (k : Mode d) :
    coeff i k (Observation.observe (TP d hd) z x) =
      UnitAddTorus.mFourier k (Periodic.quotientPoint x) * coefficients (lattice d) z k i := by
  let b := (lattice d).bessel k
  let y := (lattice d).higher 1 z
  let v := Translation.op (TP d hd) (fun j => x j) y
  have he : v.val k = Translation.χ (lattice d) (fun j => x j) k • y.val k :=
    Measure.ae_count_iff.mp (Translation.op_ae (TP d hd) (fun j => x j) y) k
  have hh : y.val k = b • z.val k := by
    have h : y.val k = b ^ 1 • z.val k :=
      Measure.ae_count_iff.mp (higher_spec (lattice d) hz 1) k
    rwa [pow_one] at h
  change ((Real.sqrt (b ^ d))⁻¹ * b⁻¹) • v.val k i =
    _ * ((Real.sqrt (b ^ d))⁻¹ • z.val k) i
  have hn : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((lattice d).bessel_pos k).ne'
  rw [he,PW.TorusEvaluation.phase,hh]
  simp only [PiLp.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_inv]
  have cancel (a c v t : ℂ) (ht : t ≠ 0) :
      a * t⁻¹ * (c * (t * v)) = c * (a * v) := by
    calc
      _ = t⁻¹ * t * (c * (a * v)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ht,one_mul]
  exact cancel _ _ _ _ hn

def total (i : Fin d) : V →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ∑' k, coeff i k x
       map_add' := by
         intro x y
         simp only [map_add]
         exact (Summable.of_norm (coeff_abs i x)).tsum_add (Summable.of_norm (coeff_abs i y))
       map_smul' := by
         intro c x
         simp only [map_smul,RingHom.id_apply]
         simp only [Complex.real_smul,smul_eq_mul,tsum_mul_left] } : V →ₗ[ℝ] ℂ)
    (cost d) (fun x => (norm_tsum_le_tsum_norm (coeff_abs i x)).trans (coeff_bound i x))

def readVelocity (d : ℕ) : (lattice d).X →L[ℝ] Periodic.Space d where
  toFun x := WithLp.toLp 2 fun i => Complex.reCLM (total i x)
  map_add' x y := by
    apply PiLp.ext
    intro i
    exact map_add (Complex.reCLM.comp (total i)) x y
  map_smul' c x := by
    apply PiLp.ext
    intro i
    exact map_smul (Complex.reCLM.comp (total i)) c x
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i => (Complex.reCLM.comp (total i)).continuous)

theorem velocity (hd : 2 ≤ d) {z : V} (hz : z ∈ (lattice d).smoothCore)
    (x : Periodic.Space d) :
    torusVelocity z (Periodic.quotientPoint x) = readVelocity d (Observation.observe (TP d hd) z x) := by
  apply PiLp.ext
  intro i
  apply Eq.symm
  exact congrArg Complex.re (tsum_congr (coeff_spec hd hz x i))

private def shear (d : ℕ) : Mode d × Mode d ≃ Mode d × Mode d where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.2 + z.1, z.1)
  left_inv := by intro z; rcases z with ⟨k, p⟩; simp
  right_inv := by intro z; rcases z with ⟨p, q⟩; simp

private def atom1 (i j : Fin d) (x y : V) (r : Mode d × Mode d) : ℂ :=
  pressureMultiplier r.1 i j * (coeff i r.2 x * coeff j (r.1-r.2) y)

private def major (i j : Fin d) (x y : V) (r : Mode d × Mode d) : ℝ :=
  ‖coeff i r.1 x‖ * ‖coeff j r.2 y‖

private theorem major_sum (i j : Fin d) (x y : V) : Summable (major i j x y) :=
  summable_mul_of_summable_norm
    (f := fun p => ‖coeff i p x‖) (g := fun q => ‖coeff j q y‖)
    (coeff_abs i x).norm (coeff_abs j y).norm

private theorem atom_le (i j : Fin d) (x y : V) (r : Mode d × Mode d) :
    ‖atom1 i j x y r‖ ≤ major i j x y (shear d r) := by
  rw [atom1,norm_mul,norm_mul]
  exact mul_le_of_le_one_left (by positivity) (multiplier_bound _ _ _)

private theorem atom_abs (i j : Fin d) (x y : V) : Summable (fun r => ‖atom1 i j x y r‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (atom_le i j x y)
    ((major_sum i j x y).comp_injective (shear d).injective)

private theorem atom_sum (i j : Fin d) (x y : V) : Summable (atom1 i j x y) :=
  Summable.of_norm (atom_abs i j x y)

private theorem atom_bound_sum (i j : Fin d) (x y : V) :
    ‖∑' r, atom1 i j x y r‖ ≤ (cost d * cost d) * ‖x‖ * ‖y‖ := by
  have h := major_sum i j x y
  have ht : (∑' r, major i j x y r) = (∑' p, ‖coeff i p x‖) * ∑' q, ‖coeff j q y‖ := by
    rw [h.tsum_prod]
    unfold major
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (atom_abs i j x y)).trans ?_
  refine ((atom_abs i j x y).tsum_le_tsum (atom_le i j x y)
    (h.comp_injective (shear d).injective)).trans ?_
  rw [(shear d).tsum_eq (major i j x y),ht]
  exact (mul_le_mul (coeff_bound i x) (coeff_bound j y) (tsum_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (cost_nonneg d) (norm_nonneg _))).trans_eq (by ring)

private def raw (i j : Fin d) (x y : V) : ℂ := ∑' r, atom1 i j x y r

private theorem left (i j : Fin d) (c : ℝ) (x u y : V) :
    raw i j (c • x + u) y = c • raw i j x y + raw i j u y := by
  unfold raw
  simp only [Complex.real_smul,smul_eq_mul]
  rw [← tsum_mul_left,
    ← ((atom_sum i j x y).mul_left (c : ℂ)).tsum_add (atom_sum i j u y)]
  apply tsum_congr
  intro r
  simp only [atom1,map_add,map_smul,Complex.real_smul,smul_eq_mul]
  ring

private theorem right (i j : Fin d) (c : ℝ) (x y v : V) :
    raw i j x (c • y + v) = c • raw i j x y + raw i j x v := by
  unfold raw
  simp only [Complex.real_smul,smul_eq_mul]
  rw [← tsum_mul_left,
    ← ((atom_sum i j x y).mul_left (c : ℂ)).tsum_add (atom_sum i j x v)]
  apply tsum_congr
  intro r
  simp only [atom1,map_add,map_smul,Complex.real_smul,smul_eq_mul]
  ring

private def linearize {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (f : V → Y) (h : ∀ (c : ℝ) x y, f (c • x + y) = c • f x + f y) :
    V →ₗ[ℝ] Y where
  toFun := f
  map_add' x y := by simpa only [one_smul] using h 1 x y
  map_smul' c x := by
    have hz : f 0 = 0 := by
      have hh := h 1 0 0
      simp only [one_smul, zero_add] at hh
      exact (add_left_cancel ((add_zero (f 0)).trans hh)).symm
    simpa only [add_zero,hz,RingHom.id_apply] using h c x 0

private def operator (i j : Fin d) : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  let L := fun x : V => linearize (d := d) (raw i j x) (fun c y v => right i j c x y v)
  linearize (d := d) L (by
    intro c x u
    apply LinearMap.ext
    intro y
    exact left i j c x u y)

private def term (i j : Fin d) : PairC d :=
  (operator i j).mkContinuous₂ (cost d * cost d) (atom_bound_sum i j)

private def pair (d : ℕ) : PairC d := -∑ i : Fin d, ∑ j : Fin d, term i j

def readPressure (d : ℕ) : (lattice d).X →L[ℝ] (lattice d).X →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (lattice d).X ℂ ℝ Complex.reCLM).comp (pair d)

private def mode (x y : V) (k : Mode d) : ℂ :=
  -∑ i : Fin d, ∑ j : Fin d, ∑' p : Mode d, atom1 i j x y (k,p)

private theorem pair_spec (x y : V) : evaluate x y (pair d) = ∑' k, mode x y k := by
  have hs (i : Fin d) : Summable (fun k : Mode d =>
      ∑ j : Fin d, ∑' p : Mode d, atom1 i j x y (k,p)) :=
    summable_sum (s := Finset.univ) (fun j _ => (atom_sum i j x y).prod)
  unfold mode
  rw [pair,map_neg,map_sum,tsum_neg,
    Summable.tsum_finsetSum (fun i (_ : i ∈ Finset.univ) => hs i)]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => (atom_sum i j x y).prod)]
  apply Finset.sum_congr rfl
  intro j _
  exact (atom_sum i j x y).tsum_prod

theorem pressure (hd : 2 ≤ d) {z : V} (hz : z ∈ (lattice d).smoothCore)
    (x : Periodic.Space d) :
    torusPressure (torusVelocity z) (Periodic.quotientPoint x) =
      readPressure d (Observation.observe (TP d hd) z x) (Observation.observe (TP d hd) z x) := by
  let y := Observation.observe (TP d hd) z x
  symm
  change (evaluate y y (pair d)).re = _
  rw [pair_spec,torusPressure,PhysicalFourierSynthesis.scalar]
  apply congrArg Complex.re
  apply tsum_congr
  intro k
  change mode y y k = UnitAddTorus.mFourier k (Periodic.quotientPoint x) *
    (-∑ i : Fin d, ∑ j : Fin d, pressureMultiplier k i j *
      UnitAddTorus.mFourierCoeff (fun t => ((torusVelocity z t i * torusVelocity z t j : ℝ) : ℂ)) k)
  rw [mode,mul_neg,Finset.mul_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [product_modes hz i j k,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro p
  dsimp only [atom1,y]
  rw [coeff_spec hd hz x i p,coeff_spec hd hz x j (k-p)]
  have hχ : UnitAddTorus.mFourier p (Periodic.quotientPoint x) *
      UnitAddTorus.mFourier (k-p) (Periodic.quotientPoint x) =
        UnitAddTorus.mFourier k (Periodic.quotientPoint x) := by
    rw [← UnitAddTorus.mFourier_add, show p + (k-p) = k by abel]
  rw [← hχ]
  ring

end PeriodicReadout

def torusObs (d : ℕ) (hd : 2 ≤ d) : TorusObservation (TP d hd) where
  ell := PeriodicReadout.readVelocity d
  Q := PeriodicReadout.readPressure d
  velocity := fun _ hz x => PeriodicReadout.velocity hd hz x
  pressure := fun _ hz x => PeriodicReadout.pressure hd hz x
  mean := fun z _ => PW.torusMean (torusVelocity z)

theorem torusForce (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    TorusForce (torusObs d hd) ν := by
  intro u hu y hy x i
  obtain ⟨w,hw,he⟩ := PW.torus_static_rate hd ν hu
  have h : y = (lattice d).higher 1 w := by
    apply (lattice d).lower_inj
    have e : (lattice d).lower y = w := twice_injective (lattice d) (hy.trans he.symm)
    exact e.trans ((Observation.lower_higher hw 0).trans ((lattice d).higher_zero w)).symm
  subst y
  have hv : (torusObs d hd).ell (Translation.op (TP d hd) (Observation.coords d x)
      ((lattice d).higher 1 w)) = torusVelocity w (Periodic.quotientPoint x) :=
    ((torusObs d hd).velocity w hw x).symm
  rw [hv]
  exact PW.native_torusForce hd ν u hu w hw he (Periodic.quotientPoint x) i

private def fiberAt (k : Mode d) : (lattice d).X →L[ℝ] Fiber d where
  toFun x := x.val k
  map_add' x y := Measure.ae_count_iff.mp (Lp.coeFn_add x.val y.val) k
  map_smul' c x := Measure.ae_count_iff.mp (Lp.coeFn_smul c x.val) k
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
    (continuous_pi fun i => (PW.TorusEvaluation.coordinate k i).continuous)

theorem modes (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) : PeriodicModes hd ν where
  pressure := by
    intro a u p H sol t ht
    have hi := (torusModel d hd).identify (torusCoreLaw hd)
      (torusRepresented hd (admissible_at sol ht))
    let z := (torusModel d hd).high (u t)
    have hz : z ∈ (lattice d).smoothCore := hi.1
    have hx : torusVelocity z = u t := hi.2.1
    have ep : torusPressure (u t) = p t :=
      (PW.torusEquations d hd ν (PW.native_torusForce hd ν)).pressure a u p H sol t ht
    rw [← ep,← hx]
    exact ⟨(PW.TorusPoisson.of_lift (PW.pressure_smooth_lift hd hz)).cont,
      Summable.of_norm (PW.TorusSymbolProof.modes_summable hd hz),
      fun k => PW.TorusSymbolProof.pressure_coeff hd hz k⟩
  momentum := by
    intro a u p H sol t ht k
    let z := fun r => (torusModel d hd).high (u r)
    have h := (PW.torusEquations d hd ν (PW.native_torusForce hd ν)).tested a u p H sol t ht
    have h' : HasDerivAt (fun r => twice (lattice d) (z r)) (timeRHS (TP d hd) ν (z t)) t := by
      simpa only [Rate,timeRHS,forcing,sub_eq_add_neg,z] using h
    exact (fiberAt k).hasFDerivAt.comp_hasDerivAt t h'

end MMSMPhysical.LocalNative.PWBridges.Native
end
