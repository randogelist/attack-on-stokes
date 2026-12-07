import MeasuremanPeriodicLimit
import ModifiedNSE.FourierRapid
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Extend

open Set Filter ModifiedNSE ModifiedNSE.Wiener ModifiedNSE.GalerkinCoefficientLimit
open ModifiedNSE.FourierEvolutionLimit ModifiedNSE.LatticeMoments
open scoped Topology NNReal Uniformity

namespace Measureman

variable {d : ℕ} {a : Physical.Field d} {ν : ℝ}

/-- The product of closed coefficient disks that bounds moments of order d+1.
It is compact for coordinatewise convergence of the Fourier coefficients. -/
private def momentBox (d : ℕ) (B : ℝ) : Set (Coeff d) :=
  univ.pi (fun p : Mode d => univ.pi (fun _ : Fin d =>
    Metric.closedBall (0 : ℂ) (B / wienerWeight (d+1) p)))

private theorem isCompact_momentBox (B : ℝ) : IsCompact (momentBox d B) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

private theorem mem_momentBox {B : ℝ} {v : Coeff d} :
    v ∈ momentBox d B ↔ ∀ p i, wienerWeight (d+1) p * ‖v p i‖ ≤ B := by
  simp only [momentBox,Set.mem_pi,Set.mem_univ,true_implies,Metric.mem_closedBall,dist_zero_right]
  exact forall_congr' fun p => forall_congr' fun i => by
    rw [le_div_iff₀ (zero_lt_one.trans_le (FourierRapid.weight_one_le _ p)),mul_comm]

/-- At fixed output frequency the full Fourier vector field is continuous on
the coefficient box. Its convolution tails have a summable majorant independent
of the point in the box. -/
private theorem continuousOn_rhs_box {B : ℝ} (hB : 0 ≤ B) (k : Mode d) (i : Fin d) :
    ContinuousOn (fun v : Coeff d => rhs ν v k i) (momentBox d B) := by
  let w := wienerWeight (d := d) (d+1)
  let c := ‖((2 * Real.pi : ℝ) : ℂ)‖
  have ht (i : Fin d) : ContinuousOn (fun v : Coeff d => transport v k i) (momentBox d B) := by
    apply continuousOn_tsum (u := fun p => ((d : ℝ)*B*B*c) * (w p)⁻¹)
    · intro p
      unfold term
      fun_prop
    · exact (inverse_weight_summable d).mul_left _
    · intro p v hv
      have hv' := mem_momentBox.mp hv
      let q := k-p
      have hcoord (j : Fin d) : ‖((k j - p j : ℤ) : ℂ)‖ ≤ w q := by
        have h1 := FourierRapid.coord_le_weight q j
        have h2 : wienerWeight 1 q ≤ w q := by
          change wienerWeight 1 q ≤ wienerWeight (d+1) q
          rw [show d+1=1+d by omega,FourierRapid.weight_orders_add]
          exact le_mul_of_one_le_right (weight_nonneg _ _) (FourierRapid.weight_one_le _ q)
        simpa only [q,Pi.sub_apply,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] using h1.trans h2
      have hp (j : Fin d) : ‖v p j‖ ≤ B * (w p)⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans_le (FourierRapid.weight_one_le _ _)),mul_comm]
        exact hv' p j
      have each (j : Fin d) : ‖v p j * ((k j - p j : ℤ) : ℂ)‖ * ‖v q i‖ ≤ B*(w p)⁻¹*B := by
        rw [norm_mul,mul_assoc]
        apply mul_le_mul (hp j) _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg hB (inv_nonneg.mpr (weight_nonneg _ _)))
        exact (mul_le_mul_of_nonneg_right (hcoord j) (norm_nonneg _)).trans (hv' q i)
      have hd := (mul_le_mul_of_nonneg_right (norm_sum_le Finset.univ
        (fun j : Fin d => v p j * ((k j - p j : ℤ) : ℂ))) (norm_nonneg (v q i)))
      rw [Finset.sum_mul] at hd
      have he := hd.trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j))
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
      simp only [term,norm_mul,Complex.norm_I,mul_one]
      calc
        _ = (‖∑ j, v p j * ((k j - p j : ℤ) : ℂ)‖ * ‖v q i‖) * c := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ = _ := by ring
  unfold rhs lerayMode
  split_ifs <;> fun_prop (disch := assumption)

private theorem uniform_coeff_family (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a)) (H : ℝ) :
    TendstoUniformlyOn g.coeff (coeff g) (cutoffs : Filter ℕ) (Icc 0 H) := by
  rw [tendstoUniformlyOn_iff_tendsto]
  change Tendsto _ _ (𝓤 (Mode d → Fin d → ℂ))
  simp only [Pi.uniformity,tendsto_iInf,tendsto_comap_iff,Function.comp_def]
  exact fun k i => tendstoUniformlyOn_iff_tendsto.mp (periodic_uniform_on_window ha hν hs g k i H)

private theorem periodic_box_bounds (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ N t, 0 ≤ t → g.coeff N t ∈ momentBox d B) ∧
      ∀ t, 0 ≤ t → coeff g t ∈ momentBox d B := by
  obtain ⟨B,hB,hX⟩ := periodic_uniform_all_orders a ha hν hs (d+1)
  have hbox (N : ℕ) (t : ℝ) (ht : 0 ≤ t) : g.coeff N t ∈ momentBox d B := by
    apply mem_momentBox.mpr
    intro p j
    have hm := partialMoment_le_X g N ht _ (weight_nonneg (d+1)) {p}
    rw [Finset.sum_singleton] at hm
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => norm_nonneg (g.coeff N t p l))
      (Finset.mem_univ j)) (weight_nonneg _ _)).trans (hm.trans (hX g N t ht))
  have hlim (t : ℝ) (ht : 0 ≤ t) : coeff g t ∈ momentBox d B :=
    (isCompact_momentBox B).isClosed.mem_of_tendsto
      (tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr (fun j => periodic_coeff_tendsto ha hν hs g ht p j))
      (.of_forall fun N => hbox N t ht)
  exact ⟨B,hB,hbox,hlim⟩

/-- The native Galerkin right hand sides converge uniformly on compact
forward windows to the full nonlinear Fourier equation at the fixed viscosity. -/
theorem periodic_uniform_rhs (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (k : Mode d) (i : Fin d) (H : ℝ) :
    TendstoUniformlyOn (fun N t => periodicGalerkinRhs ν N (g.coeff N t) k i)
      (fun t => rhs ν (coeff g t) k i) (cutoffs : Filter ℕ) (Icc 0 H) := by
  obtain ⟨B,hB,hbox,hlim⟩ := periodic_box_bounds ha hν hs g
  have U := ((isCompact_momentBox B).uniformContinuousOn_of_continuous
    (continuousOn_rhs_box (ν := ν) hB k i)).comp_tendstoUniformlyOn_eventually
    (.of_forall fun N t ht => hbox N t ht.1) (fun t ht => hlim t ht.1)
    (uniform_coeff_family ha hν hs g H)
  apply U.congr
  exact .of_forall fun N t ht => by
    change rhs ν (g.coeff N t) k i = periodicGalerkinRhs ν N (g.coeff N t) k i
    unfold rhs periodicGalerkinRhs
    rw [show transport (g.coeff N t) k = transportMode N (g.coeff N t) k by
      funext j; exact transport_eq_cutoff g N ht.1 k j]

theorem periodic_limit_continuous (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (k : Mode d) (i : Fin d) : ContinuousOn (fun t => coeff g t k i) (Ici 0) := by
  obtain ⟨K,hK⟩ := periodic_mode_lipschitz ha hν hs g k
  apply LipschitzOnWith.continuousOn (K := K)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  exact le_of_tendsto' ((periodic_coeff_tendsto ha hν hs g ht k i).dist
    (periodic_coeff_tendsto ha hν hs g hu k i)) (fun N => (hK N i).dist_le_mul t ht u hu)

/-- Every coefficient of the cofinal limit solves the untruncated nonlinear
Fourier equation, including the right derivative at the initial time. -/
theorem periodic_fourier_evolution (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (k : Mode d) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => coeff g s k i) (rhs ν (coeff g t) k i) (Ici 0) t := by
  let R (t : ℝ) := rhs ν (coeff g t) k i
  obtain ⟨B,hB,_,hlim⟩ := periodic_box_bounds ha hν hs g
  have hc : ContinuousOn (coeff g) (Ici 0) :=
    continuousOn_pi.mpr fun p => continuousOn_pi.mpr (periodic_limit_continuous ha hν hs g p)
  have hR : ContinuousOn R (Ici 0) := (continuousOn_rhs_box hB k i).comp hc hlim
  let f : ℝ → ℂ := fun s => coeff g s k i
  have heq : ∀ᶠ N in (cutoffs : Filter ℕ), ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r => g.coeff N r k i) (periodicGalerkinRhs ν N (g.coeff N s) k i)
        (Ici 0) s := by
    by_cases hk : k = 0
    · subst k
      apply Eventually.of_forall
      intro N s hs
      have hz (r : ℝ) (hr : 0 ≤ r) : g.coeff N r 0 i = 0 :=
        g.support N r hr 0 (by simp [unitModes]) i
      have hzero : periodicGalerkinRhs ν N (g.coeff N s) 0 i = 0 := by
        simp [periodicGalerkinRhs, lerayMode, hz s hs]
      rw [hzero]
      exact (hasDerivAt_const s (0 : ℂ)).hasDerivWithinAt.congr
        (fun r hr => hz r hr) (hz s hs)
    · filter_upwards [cutoffs_le_atTop (eventually_mem_unitModes hk)] with N hN
      exact fun s hs => g.equation N s hs k hN i
  have hpos (s : ℝ) (hspos : 0 < s) : HasDerivAt f (R s) s := by
    let H := s + 1
    have hsH : s < H := lt_add_of_pos_right s zero_lt_one
    refine hasDerivAt_of_tendstoUniformlyOn (f := fun N r => g.coeff N r k i)
      (s := Ioo 0 H) isOpen_Ioo ((periodic_uniform_rhs ha hν hs g k i H).mono Ioo_subset_Icc_self) ?_ ?_ ⟨hspos, hsH⟩
    · filter_upwards [heq] with N hN
      intro x hx
      exact (hN x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1)
    · intro x hx
      exact periodic_coeff_tendsto ha hν hs g hx.1.le k i
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    have hzero : (0 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (le_refl _)
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0 : ℝ))
    · exact fun s hs => (hpos s hs).differentiableAt.differentiableWithinAt
    · exact (periodic_limit_continuous ha hν hs g k i 0 hzero).mono Ioi_subset_Ici_self
    · exact self_mem_nhdsWithin
    · apply ((hR 0 hzero).mono Ioi_subset_Ici_self).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hpos s hs).deriv.symm
  · exact (hpos t h).hasDerivWithinAt

end Measureman

#print axioms Measureman.periodic_uniform_rhs

#print axioms Measureman.periodic_fourier_evolution
