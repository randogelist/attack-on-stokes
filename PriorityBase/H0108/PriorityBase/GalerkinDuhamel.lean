import ModifiedNSE.InitialEnergy

/-! Exact Duhamel contributions of finite sets of input modes in the native
unforced periodic Galerkin equation. -/
namespace PriorityBase.GalerkinDuhamel
open ModifiedNSE MeasureTheory Set
noncomputable section
variable {d : ℕ}

def transport (S : Finset (Mode d)) (v : Coeff d) (k : Mode d) (i : Fin d) : ℂ :=
  ∑ r ∈ S, (∑ j, v r j * ((k j - r j : ℤ) : ℂ)) *
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * v (k-r) i

def rate (ν : ℝ) (k : Mode d) : ℝ := ν * (2*Real.pi)^2 * (latticeSq k : ℝ)

def weight (ν T : ℝ) (k : Mode d) (t : ℝ) : ℂ := Real.exp (rate ν k * (t-T))

/-- The contribution of the selected input modes to the Fourier coefficient at T.
The velocity factors in the integrand come from the full native trajectory. -/
def response {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ)
    (S : Finset (Mode d)) (T : ℝ) (k : Mode d) (i : Fin d) : ℂ :=
  ∫ t in (0:ℝ)..T, weight ν T k t * lerayMode k (transport S (g.coeff N t) k) i

theorem weight_le_one {ν T t : ℝ} (hν : 0 ≤ ν) (ht : t ≤ T) (k : Mode d) :
    ‖weight ν T k t‖ ≤ 1 := by
  have sq : 0 ≤ latticeSq k := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  have nonneg : 0 ≤ rate ν k := by dsimp [rate]; positivity
  simpa only [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos nonneg (sub_nonpos.mpr ht)))

theorem coeff_continuousOn {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) (k : Mode d) (i : Fin d) :
    ContinuousOn (fun t => g.coeff N t k i) (Ici 0) := by
  by_cases hk : k ∈ unitModes d N
  · exact fun t ht => (g.equation N t ht k hk i).continuousWithinAt
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Ici 0)).congr
      (fun t ht => g.support N t ht k hk i)

theorem integrand_continuousOn {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) (S : Finset (Mode d)) (T : ℝ) (k : Mode d) (i : Fin d) :
    ContinuousOn (fun t => weight ν T k t * lerayMode k (transport S (g.coeff N t) k) i) (Ici 0) := by
  have htr (j : Fin d) : ContinuousOn (fun t => transport S (g.coeff N t) k j) (Ici 0) := by
    apply continuousOn_finsetSum
    intro r _
    exact (((continuousOn_finsetSum Finset.univ (fun l _ =>
      (coeff_continuousOn g N r l).mul continuousOn_const)).mul continuousOn_const).mul
      continuousOn_const).mul (coeff_continuousOn g N (k-r) j)
  apply ContinuousOn.mul (f := weight ν T k) (by unfold weight; fun_prop)
  unfold lerayMode
  split_ifs
  · exact continuousOn_const
  · exact (htr i).sub ((continuousOn_const.mul (continuousOn_finsetSum Finset.univ
      (fun j _ => continuousOn_const.mul (htr j)))).div_const _)

/-- Variation of constants for the actual unforced ODE with the native initial data. -/
theorem coeff_add_response {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) {T : ℝ} (hT : 0 ≤ T) {k : Mode d} (hk : k ∈ unitModes d N) (i : Fin d) :
    g.coeff N T k i + response g N (unitModes d N) T k i = weight ν T k 0 * a k i := by
  let F (t : ℝ) := weight ν T k t * g.coeff N t k i
  let B (t : ℝ) := weight ν T k t * lerayMode k (transport (unitModes d N) (g.coeff N t) k) i
  have cont : ContinuousOn F (Icc 0 T) :=
    ((show Continuous (weight ν T k) by unfold weight; fun_prop).continuousOn.mul
      (coeff_continuousOn g N k i)).mono Icc_subset_Ici_self
  have der (t) (ht : t ∈ Ioo (0:ℝ) T) : HasDerivAt F (-B t) t := by
    have dw : HasDerivAt (weight ν T k) (weight ν T k t * (rate ν k : ℂ)) t := by
      change HasDerivAt (fun s : ℝ => ((Real.exp (rate ν k * (s-T)) : ℝ) : ℂ)) _ t
      simpa only [weight, id_eq, mul_one, Complex.ofReal_mul] using (((hasDerivAt_id t).sub_const T).const_mul (rate ν k)).exp.ofReal_comp
    have dv := (g.equation N t ht.1.le k hk i).hasDerivAt (Ici_mem_nhds ht.1)
    apply (dw.mul dv).congr_deriv
    change _ = -(weight ν T k t * lerayMode k (transportMode N (g.coeff N t) k) i)
    simp only [periodicGalerkinRhs, rate]
    ring
  have hi : IntervalIntegrable B volume 0 T := ((integrand_continuousOn g N (unitModes d N) T k i).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT cont der hi.neg
  rw [intervalIntegral.integral_neg] at eq
  have endW : weight ν T k T = 1 := by simp [weight]
  change -response g N (unitModes d N) T k i = F T - F 0 at eq
  simp only [F, endW, one_mul, g.initial N k i, if_pos hk] at eq
  linear_combination -eq

private theorem leray_add (k : Mode d) (u v : Fin d → ℂ) :
    lerayMode k (u+v) = lerayMode k u + lerayMode k v := by
  funext i
  by_cases hk : k = 0 <;> simp [lerayMode, hk, mul_add, Finset.sum_add_distrib, add_div]
  ring

theorem response_union {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ)
    {S U : Finset (Mode d)} (disj : Disjoint S U) {T : ℝ} (hT : 0 ≤ T)
    (k : Mode d) (i : Fin d) :
    response g N (S ∪ U) T k i = response g N S T k i + response g N U T k i := by
  have parts (v : Coeff d) : transport (S ∪ U) v k = transport S v k + transport U v k := by
    funext j
    exact Finset.sum_union disj
  unfold response
  simp_rw [parts, leray_add, Pi.add_apply, mul_add]
  apply intervalIntegral.integral_add <;>
    exact ((integrand_continuousOn g N _ T k i).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT

end
end PriorityBase.GalerkinDuhamel
