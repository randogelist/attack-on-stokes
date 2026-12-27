import MMSMPhysical.LocalNative.Deterministic.Spine.Spatial

/-!
D03, torus. Integer-order Parseval controls every Bessel lift in the
r7 carrier. Conversely the smooth core controls every polynomial
coefficient moment. The topology throughout is the D2_TORUS topology
of uniform physical jets. The jet estimates adapt O4PeriodicFrechetDatum
and LocalNative.Spine.PeriodicBounds.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open AttackOnStokes.Bridges.D2_TORUS
open scoped ENNReal Topology ComplexConjugate ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic

variable {d : ℕ}

namespace TorusOrders

private abbrev primes (d : ℕ) :=
  AttackOnStokes.Bridges.DomainFrechetIsomorphism.coordinatePrimes d

private theorem radius_sq (k : Mode d) :
    (lattice d).ρ k ^ 2 = 4 * Real.pi ^ 2 * Primes.squaredRadius k := by
  have he : (latticeSq k : ℝ) = Primes.squaredRadius k := by
    simp [latticeSq,Primes.squaredRadius]
  have hp : 0 ≤ (latticeSq k : ℝ) := by
    rw [he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ 2 = _
  rw [mul_pow,Real.sq_sqrt hp,he]
  ring

private theorem coord (k : Mode d) (i : Fin d) : |(k i : ℝ)| ≤ (lattice d).ρ k := by
  apply (sq_le_sq₀ (abs_nonneg _) ((lattice d).nonneg _)).mp
  rw [sq_abs, radius_sq]
  have hs : (k i : ℝ) ^ 2 ≤ Primes.squaredRadius k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  exact hs.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hs)
    (by nlinarith [Real.pi_gt_three]))

private theorem radius_zero {k : Mode d} (h : (lattice d).ρ k = 0) : k = 0 := by
  funext i
  have hc := coord k i
  rw [h] at hc
  change k i = 0
  exact_mod_cast (abs_nonpos_iff.mp hc)

private theorem fiber_bound (y : (lattice d).X) (k : Mode d) : ‖y.val k‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [(lattice d).mass]
  change _ ≤ ∫⁻ l, ENNReal.ofReal (‖y.val l‖ ^ 2) ∂Measure.count
  rw [lintegral_count, ENNReal.tsum_eq_iSup_sum]
  exact le_iSup_of_le ({k} : Finset (Mode d)) (by simp)

theorem moments {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (m : ℕ) (i : Fin d) :
    Summable (fun k => Primes.weight m k * ‖coefficients (lattice d) z k i‖) := by
  let n := m + (d+1)
  obtain ⟨y,hy⟩ := hz n
  apply LatticeMoments.moment_summable_of_power_bound
    (fun k => coefficients (lattice d) z k i) m (((d : ℝ) + 1) * ‖y‖)
  intro k
  let b := (lattice d).bessel k
  have hb : 1 ≤ b := (lattice d).one_le_bessel k
  have hp : 0 < b := zero_lt_one.trans_le hb
  have he : y.val k = b^n • z.val k := Measure.ae_count_iff.mp hy k
  have hv : b^n * ‖z.val k‖ ≤ ‖y‖ := by
    have H := fiber_bound y k
    rwa [he,norm_smul,Real.norm_of_nonneg (pow_nonneg hp.le n)] at H
  have hc (j : Fin d) : |(k j : ℝ)|^n ≤ b^n :=
    pow_le_pow_left₀ (abs_nonneg _) ((coord k j).trans (rho_le_bessel _ _)) _
  have hs : (∑ j, |(k j : ℝ)|^n) ≤ (d : ℝ) * b^n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)
  have hk : 1 + (∑ j, |(k j : ℝ)|^n) ≤ ((d : ℝ) + 1) * b^n := by
    linarith only [hs,show 1 ≤ b^n from one_le_pow₀ hb]
  have hf : ‖coefficients (lattice d) z k i‖ ≤ ‖z.val k‖ := by
    apply (PiLp.norm_apply_le (coefficients (lattice d) z k) i).trans
    have hg : 1 ≤ Real.sqrt (b ^ d) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (one_le_pow₀ hb))
    rw [coefficients,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hg)
  exact (mul_le_mul hk hf (norm_nonneg _) (by positivity)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by positivity))

theorem constraint {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore) :
    Primes.Constraint (fun k i => coefficients (lattice d) z k i) := by
  have hcar : (lattice d).good z.val := z.property
  unfold Chart.good at hcar
  have hg := Measure.ae_count_iff.mp hcar
  refine ⟨moments hz,?_,?_,?_⟩
  · intro i
    have h₀ := (hg 0).2.2 (by simp [lattice,latticeSq])
    simp [coefficients,h₀]
  · intro k i
    have he : (lattice d).bessel (-k) = (lattice d).bessel k := by
      simp only [Chart.bessel,(lattice d).even]
    simp only [coefficients,he,PiLp.smul_apply,(hg k).1 i]
    simp [Complex.real_smul,Complex.star_def]
  · intro k
    have hs : ∑ i, (k i : ℂ) * z.val k i = 0 := by
      apply mul_left_cancel₀ (show (2 : ℂ) * Real.pi ≠ 0 by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      rw [mul_zero,Finset.mul_sum]
      apply Eq.trans _ (hg k).2.1
      apply Finset.sum_congr rfl
      intro i _
      change _ = (((2 * Real.pi * (k i : ℝ)) : ℝ) : ℂ) * z.val k i
      push_cast
      ring
    simp only [coefficients,PiLp.smul_apply,Complex.real_smul]
    simp_rw [mul_left_comm (k _ : ℂ) (↑((Real.sqrt ((lattice d).bessel k ^ d))⁻¹) : ℂ),
      ← Finset.mul_sum,hs,mul_zero]

end TorusOrders

/-- D2's synthesis applies to every vector in the native all-order core. -/
theorem torusTransform (d : ℕ) : TorusTransform d := by
  intro z hz
  have hc := TorusOrders.constraint hz
  refine ⟨reconstructed_admissible hc,?_⟩
  intro k
  have he : Physical.coeff (torusVelocity z) =
      fun l i => coefficients (lattice d) z l i := reconstructed_coeff hc
  by_cases hk : k = 0
  · subst k
    have hcar : (lattice d).good z.val := z.property
    unfold Chart.good at hcar
    have hg := Measure.ae_count_iff.mp hcar 0
    rw [periodicCoeff,if_pos rfl,hg.2.2 (by simp [lattice,latticeSq]),smul_zero]
  rw [periodicCoeff,if_neg hk,weighted,he]
  have hw : frequencyWeight k = (lattice d).ρ k ^ (d-1) := rfl
  have he' : (WithLp.toLp 2 (fun i => coefficients (lattice d) z k i) : Fiber d) =
      coefficients (lattice d) z k := by ext i <;> rfl
  rw [hw,he',coefficients,smul_smul,ratio,div_eq_mul_inv]

theorem torusCoreLaw (hd : 2 ≤ d) : CoreLaw (torusModel d hd) :=
  torus_core hd (torusTransform d)

namespace TorusOrders

/-- All Bessel orders use the same coefficient family. -/
def raw (r : ℕ) (v : TorusCore d) (k : Mode d) : Fiber d :=
  weighted ((lattice d).bessel k ^ r) (Physical.coeff v.val k)

private theorem bessel_bound (k : Mode d) (r : ℕ) :
    (lattice d).bessel k ^ r ≤
      2^r * (((lattice d).ρ k ^ 2)^0 + ((lattice d).ρ k ^ 2)^r) := by
  let x := (lattice d).ρ k ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hb : (lattice d).bessel k ≤ 1 + x := by
    have he : (lattice d).bessel k ^ 2 = 1 + x := Real.sq_sqrt (by positivity)
    rw [← he,pow_two]
    exact le_mul_of_one_le_right ((lattice d).bessel_pos k).le ((lattice d).one_le_bessel k)
  change _ ≤ 2^r * (x^0 + x^r)
  rw [pow_zero]
  by_cases h : x ≤ 1
  · have hl : (lattice d).bessel k ≤ 2 := by linarith
    exact (pow_le_pow_left₀ ((lattice d).bessel_pos k).le hl _).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hx _)))
  · have hl : (lattice d).bessel k ≤ 2 * x := by linarith
    apply (pow_le_pow_left₀ ((lattice d).bessel_pos k).le hl r).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem partial_level (v : TorusCore d) (i : Fin d) (r : ℕ)
    (s : Finset (Mode d)) :
    (∑ k ∈ s, ((lattice d).ρ k ^ 2) ^ r * ‖Physical.coeff v.val k i‖ ^ 2) ≤
      physicalEnergyLevel v i r [] := by
  have h : HasSum (fun k : Mode d => ((lattice d).ρ k ^ 2) ^ r *
      ‖Physical.coeff v.val k i‖ ^ 2) (physicalEnergyLevel v i r []) := by
    simpa only [radius_sq,multiplier,List.map_nil,List.prod_nil,one_mul] using
      physicalEnergyLevel_hasSum v i r []
  exact sum_le_hasSum s (fun k _ => mul_nonneg (pow_nonneg (sq_nonneg _) r)
    (sq_nonneg _)) h

def jetSqBudget (v : TorusCore d) (i : Fin d) :
    ℕ → List (Fin d) → ℝ
  | 0,w => ‖jetMap v w i‖^2
  | n+1,w => ∑ j : Fin d, jetSqBudget v i n (j::w)

def jetSqTotal (v : TorusCore d) (n : ℕ) : ℝ :=
  ∑ i : Fin d, jetSqBudget v i n []

theorem jetSqBudget_nonneg (v : TorusCore d) (i : Fin d)
    (n : ℕ) (w : List (Fin d)) :
    0 ≤ jetSqBudget v i n w := by
  induction n generalizing w with
  | zero => exact sq_nonneg _
  | succ n ih =>
    exact Finset.sum_nonneg fun j _ => ih (j::w)

theorem jetSqTotal_nonneg (v : TorusCore d) (n : ℕ) :
    0 ≤ jetSqTotal v n :=
  Finset.sum_nonneg fun i _ => jetSqBudget_nonneg v i n []

/-- Use the native product Haar probability measure. -/
private theorem haar_probability (d : ℕ) :
    IsProbabilityMeasure (haarVolume d) := by
  change IsProbabilityMeasure
    (Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  infer_instance

private theorem physicalEnergy_jet_bound (v : TorusCore d)
    (i : Fin d) (n : ℕ) (w : List (Fin d)) :
    physicalEnergyLevel v i n w ≤ jetSqBudget v i n w := by
  induction n generalizing w with
  | zero =>
    let μ := haarVolume d
    letI : IsProbabilityMeasure μ := haar_probability d
    change (∫ x, ‖jetMap v w i x‖^2 ∂μ) ≤
      ‖jetMap v w i‖^2
    calc
      _ ≤ ∫ _ : Torus d, ‖jetMap v w i‖^2 ∂μ := by
        apply integral_mono_of_nonneg
          (.of_forall fun _ => sq_nonneg _) (integrable_const _)
        exact .of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
          ((jetMap v w i).norm_coe_le_norm x) 2
      _ = _ := by simp
  | succ n ih =>
    change (∑ j : Fin d, physicalEnergyLevel v i n (j::w)) ≤
      ∑ j : Fin d, jetSqBudget v i n (j::w)
    exact Finset.sum_le_sum fun j _ => ih (j::w)

private theorem jetSqBudget_tendsto {ι : Type*} (l : Filter ι)
    (v : ι → TorusCore d)
    (h : ∀ w i, Tendsto (fun z => ‖jetMap (v z) w i‖) l (𝓝 0))
    (i : Fin d) (n : ℕ) (w : List (Fin d)) :
    Tendsto (fun z => jetSqBudget (v z) i n w) l (𝓝 0) := by
  induction n generalizing w with
  | zero =>
    simpa only [jetSqBudget,zero_pow (by decide : (2:ℕ) ≠ 0)] using (h w i).pow 2
  | succ n ih =>
    have H := tendsto_finsetSum (Finset.univ : Finset (Fin d))
      (fun j _ => ih (j::w))
    simpa only [jetSqBudget,Finset.sum_const_zero] using H


def budget (v : TorusCore d) (r : ℕ) :=
  (2 : ℝ)^r * (jetSqTotal v 0 + jetSqTotal v r)

private theorem partial_bound (r : ℕ) (v : TorusCore d) (s : Finset (Mode d)) :
    (∑ k ∈ s, ‖raw r v k‖ ^ 2) ≤ budget v r := by
  have he (k : Mode d) : ‖raw r v k‖ ^ 2 =
      ∑ i, (lattice d).bessel k ^ r * ‖Physical.coeff v.val k i‖ ^ 2 := by
    rw [raw,weighted_sq (pow_nonneg ((lattice d).bessel_pos k).le _),Finset.mul_sum]
  simp_rw [he]
  unfold budget jetSqTotal
  rw [Finset.sum_comm,← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have aux (n : ℕ) := (partial_level v i n s).trans (physicalEnergy_jet_bound v i n [])
  have h := mul_le_mul_of_nonneg_left (add_le_add (aux 0) (aux r))
    (show (0 : ℝ) ≤ 2^r by positivity)
  apply le_trans _ h
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bessel_bound k r) (sq_nonneg _)

theorem mem (r : ℕ) (v : TorusCore d) : MemLp (raw r v) 2 (lattice d).μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_of_countable (raw r v)).aestronglyMeasurable).mpr
  apply integrable_count_iff.mpr
  have H := summable_of_sum_le (fun k : Mode d => sq_nonneg ‖raw r v k‖) (partial_bound r v)
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using H

private theorem good (r : ℕ) (v : TorusCore d) :
    (lattice d).good ((mem r v).toLp (raw r v)) := by
  let x := (mem r v).toLp (raw r v)
  have hx (k : Mode d) : x k = raw r v k := Measure.ae_count_iff.mp (mem r v).coeFn_toLp k
  change (lattice d).good x
  unfold Chart.good
  apply Measure.ae_count_iff.mpr
  intro k
  rw [hx (-k),hx k]
  have hc := physical_constrained (show Periodic.Admissible v.val from v.property)
  refine ⟨fun i => ?_,?_,fun h => ?_⟩
  · have he : (lattice d).bessel (-k) = (lattice d).bessel k := by
      simp only [Chart.bessel,(lattice d).even]
    change Real.sqrt ((lattice d).bessel (-k) ^ r) • Physical.coeff v.val (-k) i =
      conj (Real.sqrt ((lattice d).bessel k ^ r) • Physical.coeff v.val k i)
    rw [he,hc.2.2.1 k i]
    simp [Complex.real_smul,Complex.star_def]
  · let c : ℂ := 2 * Real.pi * (Real.sqrt ((lattice d).bessel k ^ r) : ℂ)
    calc
      _ = ∑ j : Fin d, c * ((k j : ℂ) * Physical.coeff v.val k j) := by
        apply Finset.sum_congr rfl
        intro j _
        change (((2 * Real.pi * (k j : ℝ)) : ℝ) : ℂ) *
          (Real.sqrt ((lattice d).bessel k ^ r) • Physical.coeff v.val k j) = _
        rw [Complex.real_smul]
        unfold c
        push_cast
        ring
      _ = 0 := by rw [← Finset.mul_sum,hc.2.2.2 k,mul_zero]
  · rw [radius_zero h]
    ext i
    simp [raw,weighted,hc.2.1]

def entry (r : ℕ) (v : TorusCore d) : (lattice d).X :=
  ⟨(mem r v).toLp (raw r v),good r v⟩

theorem entry_apply (r : ℕ) (v : TorusCore d) (k : Mode d) :
    (entry r v).val k = raw r v k :=
  Measure.ae_count_iff.mp (mem r v).coeFn_toLp k

theorem entry_bound (r : ℕ) (v : TorusCore d) : ‖entry r v‖^2 ≤ budget v r := by
  have hb : 0 ≤ budget v r := mul_nonneg (by positivity)
    (add_nonneg (jetSqTotal_nonneg _ _) (jetSqTotal_nonneg _ _))
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [(lattice d).mass]
  change (∫⁻ k, ENNReal.ofReal (‖(entry r v).val k‖^2) ∂Measure.count) ≤ _
  rw [lintegral_count, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  simp_rw [entry_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (partial_bound r v s)

theorem coeff_add (a b : TorusCore d) (k : Mode d) (i : Fin d) :
    Physical.coeff (a+b).val k i = Physical.coeff a.val k i + Physical.coeff b.val k i := by
  let P := primes d
  have H := congrArg (fun c : constrainedSpace P => c.val (P.index k) i)
    (map_add (fourierLinearEquiv P) a b)
  change Physical.coeff (a+b).val (P.valuation (P.index k)) i =
    Physical.coeff a.val (P.valuation (P.index k)) i +
    Physical.coeff b.val (P.valuation (P.index k)) i at H
  simpa using H

theorem coeff_smul (t : ℝ) (a : TorusCore d) (k : Mode d) (i : Fin d) :
    Physical.coeff (t • a).val k i = t • Physical.coeff a.val k i := by
  let P := primes d
  have H := congrArg (fun c : constrainedSpace P => c.val (P.index k) i)
    (map_smul (fourierLinearEquiv P) t a)
  change Physical.coeff (t • a).val (P.valuation (P.index k)) i =
    t • Physical.coeff a.val (P.valuation (P.index k)) i at H
  simpa using H

def entryL (r : ℕ) : TorusCore d →ₗ[ℝ] (lattice d).X where
  toFun := entry r
  map_add' a b := by
    apply Subtype.ext
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro k
    change (entry r (a+b)).val k = ((entry r a).val + (entry r b).val) k
    rw [Measure.ae_count_iff.mp (Lp.coeFn_add (entry r a).val (entry r b).val) k,
      Pi.add_apply,entry_apply,entry_apply,entry_apply]
    ext i
    simp only [raw,weighted,PiLp.add_apply,PiLp.smul_apply,PiLp.toLp_apply,coeff_add,smul_add]
  map_smul' t a := by
    apply Subtype.ext
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro k
    change (entry r (t • a)).val k = (t • (entry r a).val) k
    rw [Measure.ae_count_iff.mp (Lp.coeFn_smul t (entry r a).val) k,
      Pi.smul_apply,entry_apply,entry_apply]
    ext i
    simp only [raw,weighted,PiLp.smul_apply,PiLp.toLp_apply,coeff_smul]
    exact smul_comm _ _ _

theorem entry_continuous (r : ℕ) :
    Continuous[physicalTopology d,inferInstance] (entry (d := d) r) := by
  letI : TopologicalSpace (TorusCore d) := physicalTopology d
  have hi : Topology.IsInducing (fun v : TorusCore d => fun w i => jetMap v w i) := ⟨rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro v
  change Tendsto (entry r) (𝓝 v) (𝓝 (entry r v))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hid := hi.tendsto_nhds_iff.mp (tendsto_id : Tendsto id (𝓝 v) (𝓝 v))
  have jets (w : List (Fin d)) (i : Fin d) :
      Tendsto (fun a : TorusCore d => ‖jetMap (a-v) w i‖) (𝓝 v) (𝓝 0) := by
    simp only [jetMap_sub (primes d)]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hid w) i)
  have he (n : ℕ) : Tendsto (fun a : TorusCore d => jetSqTotal (a-v) n)
      (𝓝 v) (𝓝 0) := by
    have H := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ =>
      jetSqBudget_tendsto (𝓝 v) (fun a : TorusCore d => a-v) jets i n [])
    simpa only [jetSqTotal,Finset.sum_const_zero] using H
  have hb : Tendsto (fun a : TorusCore d => budget (a-v) r) (𝓝 v) (𝓝 0) := by
    simpa only [budget,add_zero,mul_zero] using ((he 0).add (he r)).const_mul ((2:ℝ)^r)
  have hl : Tendsto (fun a : TorusCore d => ‖entry r a-entry r v‖^2)
      (𝓝 v) (𝓝 0) := by
    apply squeeze_zero (fun a => sq_nonneg _) _ hb
    intro a
    have eq : entry r (a-v) = entry r a-entry r v := map_sub (entryL r) a v
    rw [← eq]
    exact entry_bound r _
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hl

theorem entry_smooth (v : TorusCore d) : entry d v ∈ (lattice d).smoothCore := by
  intro m
  refine ⟨entry (d + m*2) v,?_⟩
  apply Measure.ae_count_iff.mpr
  intro k
  rw [Chart.higherRaw,entry_apply,entry_apply,raw,raw,weighted,weighted,pow_add,pow_mul,
    Real.sqrt_mul (pow_nonneg ((lattice d).bessel_pos k).le _),
    Real.sqrt_sq (pow_nonneg ((lattice d).bessel_pos k).le _),smul_smul,mul_comm]

theorem entry_coeff (v : TorusCore d) (k : Mode d) (i : Fin d) :
    coefficients (lattice d) (entry d v) k i = Physical.coeff v.val k i := by
  rw [coefficients,entry_apply,raw,weighted,
    inv_smul_smul₀ (Real.sqrt_pos.mpr (pow_pos ((lattice d).bessel_pos k) d)).ne'] <;> rfl

theorem decode_entry (v : TorusCore d) : torusVelocity (entry d v) = v.val := by
  have he : (fun k i => coefficients (lattice d) (entry d v) k i) =
      Physical.coeff v.val := funext fun k => funext (entry_coeff v k)
  rw [torusVelocity,he]
  exact PhysicalFourierSynthesis.field_coeff v.val v.property

end TorusOrders

open TorusOrders

theorem torusRepresented (hd : 2 ≤ d) {u : Physical.Field d} (hu : Periodic.Admissible u) :
    (torusModel d hd).Represented u :=
  let v : TorusCore d := ⟨u,hu⟩
  ⟨entry d v,entry_smooth v,decode_entry v⟩

theorem torusLift_entry (hd : 2 ≤ d) (c : CoreLaw (torusModel d hd)) (v : TorusCore d) :
    periodicLift v.val = bridge (lattice d) (entry d v) := by
  have H := (c _ (entry_smooth v)).1
  change periodicLift (torusVelocity (entry d v)) = _ at H
  rwa [decode_entry] at H

theorem torusHigh_entry (hd : 2 ≤ d) (c : CoreLaw (torusModel d hd)) (v : TorusCore d) :
    (torusModel d hd).high v.val = entry d v := by
  change (lattice d).raise (periodicLift v.val) = _
  rw [torusLift_entry hd c,raise_bridge]

/-- Every periodic initial datum has the required order, and its trace
depends continuously on its actual jet topology. -/
theorem torusInitial (hd : 2 ≤ d) (c : CoreLaw (torusModel d hd)) :
    InitialFacts (torusModel d hd) where
  represented := by
    change ∀ a : TorusCore d, (torusModel d hd).Represented a.val
    exact fun a => torusRepresented hd a.property
  add := by
    change ∀ a b : TorusCore d, periodicLift (a+b).val = periodicLift a.val + periodicLift b.val
    intro a b
    have e : entry d (a+b) = entry d a + entry d b := map_add (entryL d) a b
    rw [torusLift_entry hd c,torusLift_entry hd c a,torusLift_entry hd c b,e,map_add]
  smul := by
    change ∀ (t : ℝ) (a : TorusCore d), periodicLift (t • a).val = t • periodicLift a.val
    intro t a
    have e : entry d (t • a) = t • entry d a := map_smul (entryL d) t a
    rw [torusLift_entry hd c,torusLift_entry hd c a,e,map_smul]
  trace := by
    letI : TopologicalSpace (TorusCore d) := physicalTopology d
    change Continuous (fun v : TorusCore d => (lattice d).lower ((torusModel d hd).high v.val))
    simp only [torusHigh_entry hd c]
    exact (lattice d).lower.continuous.comp (entry_continuous d)

theorem torusInitialNative (hd : 2 ≤ d) : InitialFacts (torusModel d hd) :=
  torusInitial hd (torusCoreLaw hd)


namespace TorusOrders

/- The space-time chart and jet induction here are the r7 compactness
argument of LocalNative.Spine.PeriodicBounds. Uniform continuity on the
compact cylinder upgrades that bound to continuity of every jet. -/
private abbrev SquaredChart (d : ℕ) := ℝ × (Fin d → ℝ)

private def cylinder (d : ℕ) (H : ℝ) : Set (SquaredChart d) := {z | z.1 ^ 2 < H}

private def point (x : Fin d → ℝ) : Periodic.Torus d :=
  fun j => (x j : UnitAddCircle)

private theorem point_cube (y : Periodic.Torus d) :
    ∃ x ∈ Icc (0 : Fin d → ℝ) (fun _ => 1), point x = y := by
  have h (j : Fin d) : ∃ r ∈ Icc (0 : ℝ) 1, (r : UnitAddCircle) = y j := by
    change y j ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1
    rw [show ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1 = univ by
      simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) 0]
    exact mem_univ _
  choose x hx he using h
  exact ⟨x, ⟨fun j => (hx j).1, fun j => (hx j).2⟩, funext he⟩

private def spatialJet (u : Physical.Velocity d) (i : Fin d) (w : List (Fin d))
    (z : SquaredChart d) : ℝ :=
  jets (fun y => u (z.1 ^ 2) y i) w (point z.2)

variable {ν H : ℝ} {a : Physical.Field d} {u : Physical.Velocity d}
  {p : Periodic.Pressure d}

private theorem smooth_jet (sol : Periodic.ClassicalOn ν a u p H)
    (i : Fin d) (w : List (Fin d)) :
    ContDiffOn ℝ ∞ (spatialJet u i w) (cylinder d H) := by
  have ho : IsOpen (cylinder d H) := by
    unfold cylinder
    exact isOpen_lt (continuous_fst.pow 2) continuous_const
  induction w with
  | nil =>
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
    let F (z : SquaredChart d) : ℝ × Periodic.Space d := (z.1 ^ 2, e z.2)
    have hf : ContDiff ℝ ∞ F :=
      (contDiff_fst.pow 2).prodMk (e.contDiff.comp contDiff_snd)
    have hm : MapsTo F (cylinder d H) (Ico 0 H ×ˢ (univ : Set (Periodic.Space d))) :=
      fun z hz => ⟨⟨sq_nonneg _, hz⟩, mem_univ _⟩
    exact (EuclideanSpace.proj i : Periodic.Space d →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (sol.smooth_velocity.comp hf.contDiffOn hm)
  | cons j w ih =>
    let v : SquaredChart d := (0, Pi.single j 1)
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ (spatialJet u i w)) (cylinder d H) :=
      ih.fderiv_of_isOpen ho (by simp)
    have hc : ContDiffOn ℝ ∞ (fun _ : SquaredChart d => v) (cylinder d H) :=
      contDiff_const.contDiffOn
    apply (hd.clm_apply hc).congr
    intro z hz
    have hl : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hg := ((ih.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hpath := hg.comp_hasDerivAt_of_eq 0 hl (by simp)
    have htor (r : ℝ) : point (z + r • v).2 =
        Function.update (point z.2) j (point z.2 j + (r : UnitAddCircle)) := by
      funext l
      by_cases h : l = j
      · subst l
        simp [point, v]
      · simp [point, v, Pi.single_eq_of_ne h, Function.update_of_ne h]
    have he (r : ℝ) : spatialJet u i w (z + r • v) =
        jets (fun y => u (z.1 ^ 2) y i) w
          (Function.update (point z.2) j (point z.2 j + (r : UnitAddCircle))) := by
      unfold spatialJet
      rw [htor]
      simp [v]
    change Periodic.coordinateDerivative (jets (fun y => u (z.1 ^ 2) y i) w)
      j (point z.2) = _
    unfold Periodic.coordinateDerivative
    simp_rw [← he]
    exact hpath.deriv


private def curve (sol : Periodic.ClassicalOn ν a u p H) (t : ℝ) : TorusCore d := by
  classical
  exact if ht : t ∈ Ico (0 : ℝ) H then ⟨u t,admissible_at sol ht⟩ else 0

private theorem curve_val (sol : Periodic.ClassicalOn ν a u p H) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) H) : (curve sol t).val = u t := by
  rw [curve,dif_pos ht]

private theorem jet_cont (sol : Periodic.ClassicalOn ν a u p H)
    (w : List (Fin d)) (i : Fin d) : ContinuousOn (fun s => jetMap (curve sol s) w i) (Ico 0 H) := by
  intro t ht
  obtain ⟨R,htR,hRH⟩ := exists_between ht.2
  have hR : 0 ≤ R := ht.1.trans htR.le
  let K := Icc (0 : ℝ) (Real.sqrt R) ×ˢ Icc (0 : Fin d → ℝ) (fun _ => 1)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hs : K ⊆ cylinder d H := by
    intro z hz
    have hb := pow_le_pow_left₀ hz.1.1 hz.1.2 2
    rw [Real.sq_sqrt hR] at hb
    exact hb.trans_lt hRH
  have hu := hk.uniformContinuousOn_of_continuous ((smooth_jet sol i w).continuousOn.mono hs)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,step⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  have hc : Tendsto Real.sqrt (𝓝[Ico 0 H] t) (𝓝 (Real.sqrt t)) :=
    (Real.continuous_sqrt.tendsto t).mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun s : ℝ => s) (𝓝[Ico 0 H] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : ∀ᶠ s in 𝓝[Ico (0 : ℝ) H] t, s < R := hid.eventually_lt_const htR
  filter_upwards [self_mem_nhdsWithin,hl,Metric.tendsto_nhds.mp hc δ hδ] with s hst hsR hdis
  change dist (jetMap (curve sol s) w i) (jetMap (curve sol t) w i) < ε
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro y
  obtain ⟨x,hx,rfl⟩ := point_cube y
  have hstep : dist (spatialJet u i w (Real.sqrt s,x))
      (spatialJet u i w (Real.sqrt t,x)) < ε/2 := by
    apply step
    · exact ⟨⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt hsR.le⟩,hx⟩
    · exact ⟨⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt htR.le⟩,hx⟩
    · simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hdis
  rw [ContinuousMap.sub_apply,jetMap_eq,jetMap_eq,curve_val sol hst,curve_val sol ht,
    ← Complex.ofReal_sub,Complex.norm_real]
  simpa only [spatialJet,Real.sq_sqrt hst.1,Real.sq_sqrt ht.1,dist_eq_norm] using hstep.le

theorem curve_cont (sol : Periodic.ClassicalOn ν a u p H) :
    letI : TopologicalSpace (TorusCore d) := physicalTopology d
    ContinuousOn (curve sol) (Ico 0 H) := by
  letI : TopologicalSpace (TorusCore d) := physicalTopology d
  have hi : Topology.IsInducing (fun v : TorusCore d => fun w i => jetMap v w i) := ⟨rfl⟩
  intro t ht
  apply hi.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro w
  apply tendsto_pi_nhds.mpr
  intro i
  exact jet_cont sol w i t ht

end TorusOrders

theorem torusContinuous (hd : 2 ≤ d) {ν H : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Periodic.Pressure d}
    (sol : Periodic.ClassicalOn ν a u p H) :
    ContinuousOn (fun s => (torusModel d hd).high (u s)) (Ico 0 H) := by
  letI : TopologicalSpace (TorusCore d) := physicalTopology d
  have hc : ContinuousOn (fun s => entry d (curve sol s)) (Ico 0 H) :=
    (entry_continuous d).comp_continuousOn (curve_cont sol)
  apply hc.congr
  intro t ht
  change (torusModel d hd).high (u t) = entry d (curve sol t)
  rw [← torusHigh_entry hd (torusCoreLaw hd),curve_val sol ht]

/-- The remaining torus tests concern the physical pressure formula and
the projected equation. Representation and graph continuity follow from
the regularity already in ClassicalOn. -/
structure TorusEquations (hd : 2 ≤ d) (P : ProductFacts (lattice d)) (ν : MMSM.RealViscosity) :
    Prop where
  pressure : ∀ (a : TorusCore d) (u : Physical.Velocity d) (p : Periodic.Pressure d) (H : ℝ),
    Periodic.ClassicalOn ν.val a.val u p H → ∀ t ∈ Ico (0 : ℝ) H, torusPressure (u t) = p t
  tested : ∀ (a : TorusCore d) (u : Physical.Velocity d) (p : Periodic.Pressure d) (H : ℝ),
    Periodic.ClassicalOn ν.val a.val u p H → ∀ t ∈ Ioo (0 : ℝ) H,
    let z := fun r => (torusModel d hd).high (u r)
    Rate (lattice d) ν z (forcing P z) t

theorem torusSlices (hd : 2 ≤ d) (P : ProductFacts (lattice d)) (ν : MMSM.RealViscosity)
    (h : TorusEquations hd P ν) : SliceFacts (torusModel d hd) P ν where
  represented := by
    intro a u p H sol t ht
    change Periodic.ClassicalOn ν.val (periodicInput (d:=d) a) u p H at sol
    exact torusRepresented hd (admissible_at sol ht)
  pressure a u p H sol _ t ht := h.pressure a u p H sol t ht
  continuous := by
    intro a u p H sol
    change Periodic.ClassicalOn ν.val (periodicInput (d:=d) a) u p H at sol
    exact torusContinuous hd sol
  tested a u p H sol t ht := h.tested a u p H sol t ht

end MMSMPhysical.LocalNative.Deterministic
end
