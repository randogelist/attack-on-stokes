import MasterPackage.WeilThetaSeriesDerivativeV54_uncompiled

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace MasterPackage.WeilThetaMomentDensityV55

open WeilContourMeshV48
open WeilXiThetaPolynomialV50
open WeilThetaMomentDerivativeV53
open WeilThetaSeriesDerivativeV54

/-!
SOURCE ONLY — UNCOMPILED.

Carry the V54 Jacobi-series derivative envelope through the exact
logarithmic moment weight. This gives a closed formula for the
derivative of each theta moment density and, after t=1+(T-1)u,
an explicit derivative bound for V53's unit-mesh integrand.

Consequently V53's MomentUnitDerivativeBound is now constructed
from T, k and the fixed theta Fourier majorant alone. The only
remaining moment-table inputs are finite node values and their
rigorous evaluation radii.
-/

/-- Real logarithmic polynomial weight in the k-th theta moment. -/
def thetaMomentLogWeight (k : ℕ) (t : ℝ) : ℝ :=
  (Real.log t/2)^k/(k.factorial : ℝ)

/-- Derivative of the real logarithmic weight. -/
def thetaMomentLogWeightDerivative (k : ℕ) (t : ℝ) : ℝ :=
  (k:ℝ)*(Real.log t/2)^(k-1)*(t⁻¹/2)/(k.factorial : ℝ)

theorem thetaMomentLogWeight_hasDerivAt
    (k : ℕ) (t : ℝ) (ht : 0<t) :
    HasDerivAt (thetaMomentLogWeight k)
      (thetaMomentLogWeightDerivative k t) t := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log x/2) (t⁻¹/2) t := by
    simpa using (Real.hasDerivAt_log ht.ne').div_const (2:ℝ)
  have hpow := hlog.pow k
  have hweight := hpow.div_const (k.factorial : ℝ)
  simpa [thetaMomentLogWeight,thetaMomentLogWeightDerivative,
    div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hweight

theorem thetaMomentLogWeight_nonneg
    (k : ℕ) (t : ℝ) (ht : 1≤t) :
    0≤thetaMomentLogWeight k t := by
  unfold thetaMomentLogWeight
  apply div_nonneg
  · exact pow_nonneg (by positivity : 0≤Real.log t/2) _
  · positivity

/-- Uniform log-argument bound for 1<=t<=T. -/
theorem logHalf_bounds
    (T t : ℝ) (hT : 1≤T) (ht : 1≤t) (htT : t≤T) :
    0≤Real.log t/2 ∧ Real.log t/2≤Real.log T/2 := by
  constructor
  · positivity
  · apply div_le_div_of_nonneg_right
    · exact Real.log_le_log (by linarith) htT
    · norm_num

theorem thetaMomentLogWeight_bound
    (T t : ℝ) (k : ℕ) (hT : 1≤T)
    (ht : 1≤t) (htT : t≤T) :
    thetaMomentLogWeight k t ≤
      (Real.log T/2)^k/(k.factorial : ℝ) := by
  have hL := logHalf_bounds T t hT ht htT
  unfold thetaMomentLogWeight
  apply div_le_div_of_nonneg_right
  · exact pow_le_pow_left₀ hL.1 hL.2 k
  · positivity

theorem thetaMomentLogWeightDerivative_nonneg
    (k : ℕ) (t : ℝ) (ht : 1≤t) :
    0≤thetaMomentLogWeightDerivative k t := by
  unfold thetaMomentLogWeightDerivative
  positivity

theorem thetaMomentLogWeightDerivative_bound
    (T t : ℝ) (k : ℕ) (hT : 1≤T)
    (ht : 1≤t) (htT : t≤T) :
    thetaMomentLogWeightDerivative k t ≤
      (k:ℝ)*(Real.log T/2)^(k-1)/
        (2*(k.factorial:ℝ)) := by
  have hL := logHalf_bounds T t hT ht htT
  have hInv : t⁻¹≤1 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (show 0<t by linarith)).2 (by linarith)
  have hHalf : t⁻¹/2≤(1:ℝ)/2 :=
    div_le_div_of_nonneg_right hInv (by norm_num)
  unfold thetaMomentLogWeightDerivative
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hp := pow_le_pow_left₀ hL.1 hL.2 (k-1)
  have hkp : (k:ℝ)*(Real.log t/2)^(k-1) ≤
      (k:ℝ)*(Real.log T/2)^(k-1) :=
    mul_le_mul_of_nonneg_left hp hk
  have hfac : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hnum :
      (k:ℝ)*(Real.log t/2)^(k-1)*(t⁻¹/2) ≤
        (k:ℝ)*(Real.log T/2)^(k-1)*(1/2) := by
    calc
      (k:ℝ)*(Real.log t/2)^(k-1)*(t⁻¹/2)
          ≤ (k:ℝ)*(Real.log T/2)^(k-1)*(t⁻¹/2) :=
            mul_le_mul_of_nonneg_right hkp (by positivity)
      _ ≤ (k:ℝ)*(Real.log T/2)^(k-1)*(1/2) :=
            mul_le_mul_of_nonneg_left hHalf
              (mul_nonneg hk (pow_nonneg hL.1 _))
  calc
    _ ≤ ((k:ℝ)*(Real.log T/2)^(k-1)*(1/2))/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right hnum hfac.le
    _ = (k:ℝ)*(Real.log T/2)^(k-1)/(2*(k.factorial:ℝ)) := by ring

/-- Exact derivative of the theta moment density. -/
def thetaMomentDensityDerivative (k : ℕ) (t : ℝ) : ℂ :=
  thetaPrefactorDerivative t*(thetaMomentLogWeight k t:ℂ)+
    thetaPrefactor t*(thetaMomentLogWeightDerivative k t:ℂ)

theorem momentDensity_eq_prefactor_weight (k : ℕ) (t : ℝ) :
    momentDensity k t =
      thetaPrefactor t*(thetaMomentLogWeight k t:ℂ) := by
  simp [momentDensity,thetaMomentLogWeight,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_natCast]

theorem momentDensity_hasDerivAt
    (k : ℕ) (t : ℝ) (ht : 1≤t) :
    HasDerivAt (momentDensity k)
      (thetaMomentDensityDerivative k t) t := by
  have hp := thetaPrefactor_hasDerivAt t ht
  have hw := thetaMomentLogWeight_hasDerivAt k t (by linarith)
  have hwc := hw.ofReal_comp
  have hmul := hp.mul hwc
  have heq : (fun x : ℝ => momentDensity k x) =
      fun x => thetaPrefactor x*(thetaMomentLogWeight k x:ℂ) := by
    funext x
    exact momentDensity_eq_prefactor_weight k x
  rw [heq]
  simpa [thetaMomentDensityDerivative] using hmul

/-- Closed uniform derivative constant for the k-th moment density on
    [1,T]. -/
def thetaMomentDensityDerivativeBound (T : ℝ) (k : ℕ) : ℝ :=
  (thetaPrefactorDerivativeBound*(Real.log T/2)^k+
    (k:ℝ)*(Real.log T/2)^(k-1))/(k.factorial:ℝ)

theorem thetaMomentDensityDerivativeBound_nonneg
    (T : ℝ) (k : ℕ) (hT : 1≤T) :
    0≤thetaMomentDensityDerivativeBound T k := by
  unfold thetaMomentDensityDerivativeBound
  apply div_nonneg
  · have hL : 0≤Real.log T/2 := by positivity
    have hK : 0≤(k:ℝ) := Nat.cast_nonneg _
    have hA := thetaPrefactorDerivativeBound_nonneg
    positivity
  · positivity

theorem thetaMomentDensityDerivative_norm_bound
    (T t : ℝ) (k : ℕ) (hT : 1≤T)
    (ht : 1≤t) (htT : t≤T) :
    ‖thetaMomentDensityDerivative k t‖≤
      thetaMomentDensityDerivativeBound T k := by
  have hL := logHalf_bounds T t hT ht htT
  have hw := thetaMomentLogWeight_bound T t k hT ht htT
  have hwd := thetaMomentLogWeightDerivative_bound T t k hT ht htT
  have hp := THETA_PREFACTOR_LE_TWO t ht
  have hpd := thetaPrefactor_derivative_norm_bound t ht
  have hWnonneg := thetaMomentLogWeight_nonneg k t ht
  have hWDnonneg := thetaMomentLogWeightDerivative_nonneg k t ht
  have hfac : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hsum : ‖thetaPrefactorDerivative t*(thetaMomentLogWeight k t:ℂ)+
      thetaPrefactor t*(thetaMomentLogWeightDerivative k t:ℂ)‖ ≤
      thetaPrefactorDerivativeBound*(Real.log T/2)^k/(k.factorial:ℝ)+
        (k:ℝ)*(Real.log T/2)^(k-1)/(k.factorial:ℝ) := by
    calc
      _ ≤ ‖thetaPrefactorDerivative t*(thetaMomentLogWeight k t:ℂ)‖+
        ‖thetaPrefactor t*(thetaMomentLogWeightDerivative k t:ℂ)‖ :=
          norm_add_le _ _
      _ = ‖thetaPrefactorDerivative t‖*thetaMomentLogWeight k t+
          ‖thetaPrefactor t‖*thetaMomentLogWeightDerivative k t := by
            rw [norm_mul,norm_mul]
            simp [Complex.norm_ofReal,Real.norm_eq_abs,
              abs_of_nonneg hWnonneg,abs_of_nonneg hWDnonneg]
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul hpd hw (by positivity) (by positivity)
        · calc
            ‖thetaPrefactor t‖*thetaMomentLogWeightDerivative k t ≤
                2*((k:ℝ)*(Real.log T/2)^(k-1)/(2*(k.factorial:ℝ))) :=
              mul_le_mul hp hwd (by positivity) (by positivity)
            _ = (k:ℝ)*(Real.log T/2)^(k-1)/(k.factorial:ℝ) := by ring
  unfold thetaMomentDensityDerivative thetaMomentDensityDerivativeBound
  have hA : thetaPrefactorDerivativeBound*
      (Real.log T/2)^k/(k.factorial:ℝ) =
      (thetaPrefactorDerivativeBound*(Real.log T/2)^k)/(k.factorial:ℝ) := by ring
  have hB : (k:ℝ)*(Real.log T/2)^(k-1)/(k.factorial:ℝ) =
      ((k:ℝ)*(Real.log T/2)^(k-1))/(k.factorial:ℝ) := by ring
  rw [hA,hB]
  exact hsum.trans_eq (by ring)

/-- Chain-rule derivative on the fixed unit mesh. -/
def thetaUnitMomentDerivative (T : ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  ((T-1:ℝ):ℂ)^2*thetaMomentDensityDerivative k (1+(T-1)*u)

/-- Explicit derivative constant on u in [0,1]. -/
def thetaUnitMomentDerivativeBound (T : ℝ) (k : ℕ) : ℝ :=
  (T-1)^2*thetaMomentDensityDerivativeBound T k

theorem thetaMomentUnitDerivativeBound_nonneg
    (T : ℝ) (k : ℕ) (hT : 1≤T) :
    0≤thetaUnitMomentDerivativeBound T k := by
  unfold thetaUnitMomentDerivativeBound
  exact mul_nonneg (sq_nonneg (T-1))
    (thetaMomentDensityDerivativeBound_nonneg T k hT)

theorem thetaMomentUnitDerivativeBound
    (T : ℝ) (k : ℕ) (hT : 1≤T) :
    MomentUnitDerivativeBound T k where
  L := thetaUnitMomentDerivativeBound T k
  L_nonneg := thetaMomentUnitDerivativeBound_nonneg T k hT
  derivative := thetaUnitMomentDerivative T k
  hasDerivWithin := by
    intro u hu
    have hu0 : 0≤u := hu.1
    have hu1 : u≤1 := hu.2
    have ht : 1≤1+(T-1)*u := by
      have h := mul_nonneg (sub_nonneg.mpr hT) hu0
      linarith
    have htT : 1+(T-1)*u≤T := by
      have h := mul_le_mul_of_nonneg_left hu1 (sub_nonneg.mpr hT)
      linarith
    have hPath : HasDerivAt (fun v : ℝ => 1+(T-1)*v) (T-1) u := by
      convert (hasDerivAt_const u (1:ℝ)).add
        ((hasDerivAt_id u).const_mul (T-1)) using 1 <;> ring
    have hDensity := (momentDensity_hasDerivAt k (1+(T-1)*u) ht).comp u hPath
    have hScaled := hDensity.const_mul ((T-1:ℝ):ℂ)
    have hTarget : HasDerivAt (unitMomentIntegrand T k) (thetaUnitMomentDerivative T k u) u := by
      simpa [unitMomentIntegrand,thetaUnitMomentDerivative,
        mul_assoc,mul_left_comm,mul_comm] using hScaled
    exact hTarget.hasDerivWithinAt
  derivative_norm := by
    intro u hu
    have hu0 : 0≤u := hu.1
    have hu1 : u≤1 := hu.2
    have ht : 1≤1+(T-1)*u := by
      have h := mul_nonneg (sub_nonneg.mpr hT) hu0
      linarith
    have htT : 1+(T-1)*u≤T := by
      have h := mul_le_mul_of_nonneg_left hu1 (sub_nonneg.mpr hT)
      linarith
    have h := thetaMomentDensityDerivative_norm_bound T
      (1+(T-1)*u) k hT ht htT
    unfold thetaUnitMomentDerivative thetaUnitMomentDerivativeBound
    rw [norm_mul]
    have hcast : ‖((T-1:ℝ):ℂ)^2‖=(T-1)^2 := by
      simp [norm_pow,Complex.norm_ofReal,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hT)]
    rw [hcast]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg (T-1))

/-- The derivative-certified V53 entry is now generated without a free
    moment-density derivative or Lipschitz bound. Node evaluation remains
    an explicit finite numerical input. -/
def certifiedMomentQuadrature
    (T : ℝ) (k : ℕ) (hT : 1≤T)
    (J : ℕ) (hJ : 0<J) (η : ℝ) (hη : 0≤η)
    (values : ℕ → ℂ)
    (heval : ∀ j, j<J,
      ‖values j-unitMomentIntegrand T k (unitNode J j)‖≤η) :
    CertifiedMomentQuadrature T k where
  derivative := thetaMomentUnitDerivativeBound T k hT
  J := J
  J_pos := hJ
  η := η
  η_nonneg := hη
  value := values
  node_error := heval

theorem THETA_MOMENT_DERIVATIVE_TO_COEFFICIENT_ENCLOSURE
    (T : ℝ) (k : ℕ) (hT : 1≤T)
    (J : ℕ) (hJ : 0<J) (η : ℝ) (hη : 0≤η)
    (values : ℕ → ℂ)
    (heval : ∀ j, j<J,
      ‖values j-unitMomentIntegrand T k (unitNode J j)‖≤η) :
    ‖(certifiedMomentQuadrature T k hT J hJ η hη values heval).toMomentEntry.coefficient-
      thetaMoment T k‖ ≤
        thetaUnitMomentDerivativeBound T k/(J:ℝ)+η :=
  (certifiedMomentQuadrature T k hT J hJ η hη values heval).COEFFICIENT_ENCLOSURE hT

end MasterPackage.WeilThetaMomentDensityV55

#print axioms MasterPackage.WeilThetaMomentDensityV55.thetaMomentLogWeight_hasDerivAt
#print axioms MasterPackage.WeilThetaMomentDensityV55.momentDensity_hasDerivAt
#print axioms MasterPackage.WeilThetaMomentDensityV55.thetaMomentDensityDerivative_norm_bound
#print axioms MasterPackage.WeilThetaMomentDensityV55.thetaMomentUnitDerivativeBound
#print axioms MasterPackage.WeilThetaMomentDensityV55.THETA_MOMENT_DERIVATIVE_TO_COEFFICIENT_ENCLOSURE
