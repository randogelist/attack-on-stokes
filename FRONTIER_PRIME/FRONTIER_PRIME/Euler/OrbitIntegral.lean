import FRONTIER_PRIME.Euler.Normalization

/-! Exact change of variables, including the Jacobian at the complex places.
The translation v records the normalized logarithms of an ideal generator. -/
namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false
noncomputable section

variable {r c : ℕ}

theorem integral_archShift (f : LogSpace r c → ℝ) :
    (∫ u, (2 : ℝ)^c * f (archShift u)) = ∫ z, f z := by
  haveI : Measure.IsAddRightInvariant (volume : Measure (LogSpace r c)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let A := Prod.map (id : (Fin r → ℝ) → (Fin r → ℝ)) (fun v : Fin c → ℝ => (2 : ℝ) • v)
  let b : LogSpace r c := (fun _ => Real.log Real.pi / 2, fun _ => Real.log (2 * Real.pi))
  have hi : Function.Injective A := by
    intro x y he
    have hx := congrArg Prod.fst he
    refine Prod.ext hx ?_
    have h : (2 : ℝ) • x.2 = (2 : ℝ) • y.2 := congrArg Prod.snd he
    funext i
    have hh : (2 : ℝ) * x.2 i = 2 * y.2 i := congrFun h i
    linarith only [hh]
  have hc : Continuous A := by
    have hc₂ : Continuous (fun x : LogSpace r c => (2 : ℝ) • x.2) :=
      continuous_snd.const_smul (2 : ℝ)
    exact continuous_fst.prodMk hc₂
  have he : MeasurableEmbedding A := hc.measurableEmbedding hi
  have hmap : Measure.map A volume =
      ENNReal.ofReal ((2 : ℝ)^c)⁻¹ • (volume : Measure (LogSpace r c)) := by
    change Measure.map (Prod.map id (fun v : Fin c → ℝ => (2 : ℝ) • v))
      ((volume : Measure (Fin r → ℝ)).prod volume) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul _), Measure.map_id,
      Measure.map_addHaar_smul _ (by norm_num : (2 : ℝ) ≠ 0),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, abs_of_pos (by positivity),
      Measure.prod_smul_right] <;> rfl
  change (∫ u, (2 : ℝ)^c * f (A u + b)) = _
  rw [integral_const_mul, ← he.integral_map (fun v => f (v + b)), hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_add_right_eq_self, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem weightedLog_add (u v : LogSpace r c) :
    weightedLog (u + v) = weightedLog u + weightedLog v := by
  simp only [weightedLog, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
  ring

def orbitWeight (v : LogSpace r c) (x : ℝ) (u : LogSpace r c) : ℝ :=
  (2 : ℝ)^(r+c) * Real.exp (-Real.pi * minkowskiSquare (u + v)) *
    Real.exp (x * weightedLog u)

theorem orbit_integral (δ : ℝ) {N : ℕ} (hN : N ≠ 0)
    (v : LogSpace r c) (hv : weightedLog v = Real.log (N : ℝ) - δ / 2) (x : ℝ) :
    (∫ u, orbitWeight v x u) = logCell r c δ N x := by
  haveI : Measure.IsAddRightInvariant (volume : Measure (LogSpace r c)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let g (u : LogSpace r c) := (2 : ℝ)^c *
    (logWeight (archShift u) * Real.exp (x * logParameter δ N (archShift u)))
  have he (u : LogSpace r c) : orbitWeight v x u = g (u + v) := by
    unfold orbitWeight g
    rw [normalized_integrand, weightedLog_add, hv,
      show weightedLog u + (Real.log (N : ℝ) - δ / 2) + δ / 2 - Real.log (N : ℝ) =
        weightedLog u by ring]
  simp_rw [he]
  rw [integral_add_right_eq_self, logCell, if_neg hN]
  exact integral_archShift (fun z : LogSpace r c => logWeight z * Real.exp (x * logParameter δ N z))

end
end FrontierPrime.Expanded
