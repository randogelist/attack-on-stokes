import Spine.Bridges.StokesGraph
namespace AttackOnStokes.Bridges.StokesPulse
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem member {T t : ℝ} (v : V) :
    MemLp ((Ioc 0 t).indicator (fun _ : ℝ => v)) 2 (volume.restrict (Icc 0 T)) :=
  (memLp_const v).indicator measurableSet_Ioc

/-- A constant forcing applied up to the evaluation time. -/
def forcing (T t : ℝ) (v : V) : StokesGraph.TimeField V T :=
  (member (T:=T) (t:=t) v).toLp _

theorem forcing_ae (T t : ℝ) (v : V) :
    (fun r => forcing T t v r) =ᵐ[volume.restrict (Icc 0 T)] (Ioc 0 t).indicator (fun _ => v) :=
  (member (T:=T) (t:=t) v).coeFn_toLp

theorem forcing_sq {T t : ℝ} (ht : t ∈ Icc 0 T) (v : V) : ‖forcing T t v‖^2 = t*‖v‖^2 := by
  let f := forcing T t v
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have eq : (fun r => ⟪f r,f r⟫_ℝ) =ᵐ[volume.restrict (Icc 0 T)] (Ioc 0 t).indicator (fun _ => ‖v‖^2) := by
    filter_upwards [forcing_ae T t v] with r hr
    change ⟪forcing T t v r,forcing T t v r⟫_ℝ = _
    rw [hr]; by_cases h : r∈Ioc 0 t <;> simp [h,real_inner_self_eq_norm_sq]
  rw [integral_congr_ae eq,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))]
  simp [Real.volume_Ioc,ht.1]

/-- A uniform near-identity estimate makes the forced retarded solution
near (1+νt)a. The truncation after t is accounted for in the forcing. -/
theorem approximate {T t ν B : ℝ} (ht : t ∈ Icc 0 T) (hν : 0 ≤ ν)
    (J : V →L[ℝ] V) (E : ℝ → V →L[ℝ] V) (a z : V)
    (cont : Continuous fun s => E s (J a))
    (near : ∀ s ∈ Icc 0 (ν*t), ‖E s (J a)-a‖ ≤ B)
    (formula : J z = E (ν*t) (J a) + ∫ r in 0..t, E (ν*(t-r)) (forcing T t (ν • J a) r)) :
    ‖J z - (1+ν*t) • a‖ ≤ (1+ν*t)*B := by
  let y (r : ℝ) := E (ν*(t-r)) (J a)
  have hc : Continuous y := cont.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have fe : (∫ r in 0..t, E (ν*(t-r)) (forcing T t (ν • J a) r)) = ν • ∫ r in 0..t, y r := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict (forcing_ae T t (ν • J a))] with r hr hrr
    rw [uIoc_of_le ht.1] at hrr
    rw [hr ⟨hrr.1.le,hrr.2.trans ht.2⟩,indicator_of_mem hrr,map_smul]
  have K : ∫ r in 0..t, a = t • a := by simp
  have K' : (∫ r in 0..t, y r) - t • a = ∫ r in 0..t, y r-a := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (intervalIntegrable_const),K]
  have eb : ‖∫ r in 0..t, y r-a‖ ≤ t*B := by
    have hh : ∀ r ∈ uIoc 0 t, ‖y r-a‖ ≤ B := by
      intro r hr
      have hh : r ∈ Icc 0 t := (uIcc_of_le ht.1) ▸ uIoc_subset_uIcc hr
      apply near; exact ⟨mul_nonneg hν (sub_nonneg.mpr hh.2),mul_le_mul_of_nonneg_left (sub_le_self _ hh.1) hν⟩
    simpa [abs_of_nonneg ht.1,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [formula,fe,add_smul,one_smul,mul_smul]
  have er : E (ν*t) (J a) + ν • (∫ r in 0..t, y r) - (a+ν • t • a) =
      (E (ν*t) (J a)-a) + ν • ((∫ r in 0..t, y r)-t • a) := by rw [smul_sub]; abel
  rw [er,K']
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hν]
  calc
    _ ≤ B + ν*(t*B) := add_le_add (near _ (right_mem_Icc.mpr (mul_nonneg hν ht.1))) (mul_le_mul_of_nonneg_left eb hν)
    _ = _ := by ring

#print axioms approximate
end
end AttackOnStokes.Bridges.StokesPulse
