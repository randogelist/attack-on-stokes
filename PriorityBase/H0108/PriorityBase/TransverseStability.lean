import MeasuremanPeriodicEnergy
import PriorityBase.EnstrophyBootstrap

/-! An arbitrary solenoidal reference and a perturbation in the finite
unit-torus Galerkin equation. All estimates use the native inverse angular
frequency mass. -/

namespace PriorityBase.TransverseStability
open ModifiedNSE ModifiedNSE.Wiener Measureman Set MeasureTheory
noncomputable section

variable {d : ℕ}

private def flux (N : ℕ) (u v : Coeff d) (k : Mode d) (i : Fin d) : ℂ :=
  ∑ p ∈ unitModes d N, (∑ j, (k j : ℂ) * u p j) *
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * v (k-p) i

/-- Bilinear projected transport with the derivative at the output mode. -/
def mixedTransport (N : ℕ) (u v : Coeff d) : Coeff d :=
  fun k => lerayMode k (flux N u v k)

theorem mixedTransport_self (N : ℕ) (v : Coeff d)
    (div : ∀ p : Mode d, ∑ j : Fin d, (p j : ℂ) * v p j = 0) :
    mixedTransport N v v = fun k => lerayMode k (transportMode N v k) := by
  have dot (p k : Mode d) : (∑ j, v p j * ((k j - p j : ℤ) : ℂ)) = ∑ j, (k j : ℂ) * v p j := by
    simp_rw [Int.cast_sub, mul_comm (v p _) _, sub_mul, Finset.sum_sub_distrib, div, sub_zero]
  funext k
  apply congrArg (lerayMode k)
  funext i
  simp only [transportMode,flux,dot]

private theorem angular_nonneg (k : Mode d) : 0 ≤ torusAngularFrequency k := by
  unfold torusAngularFrequency
  positivity

private theorem angular_coordinate (k : Mode d) (j : Fin d) :
    ‖(k j : ℂ)‖ ≤ Real.sqrt (latticeSq k : ℝ) := by
  have h : (k j)^2 ≤ latticeSq k :=
    Finset.single_le_sum (fun i _ => sq_nonneg (k i)) (Finset.mem_univ j)
  rw [← Complex.ofReal_intCast, Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_le_sqrt (by exact_mod_cast h)

private theorem projected_flux_bound (N : ℕ) (u v : Coeff d) (k : Mode d) :
    mass (mixedTransport N u v) k ≤ C d * torusAngularFrequency k *
      ∑ p ∈ unitModes d N, mass u p * mass v (k-p) := by
  have dot (p : Mode d) : ‖∑ j, (k j : ℂ) * u p j‖ ≤ Real.sqrt (latticeSq k : ℝ) * mass u p := by
    apply (norm_sum_le _ _).trans
    rw [mass,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (angular_coordinate k j) (norm_nonneg _))
  have piNorm : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have component (p : Mode d) (i : Fin d) :
      ‖(∑ j, (k j : ℂ) * u p j) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I * v (k-p) i‖ ≤
      torusAngularFrequency k * mass u p * ‖v (k-p) i‖ := by
    simp only [norm_mul, piNorm, Complex.norm_I, mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right (dot p) (by positivity : 0 ≤ 2*Real.pi)).trans_eq
      (by unfold torusAngularFrequency; ring)
  apply (leray_mass_le k (flux N u v k)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (C_pos d).le
  calc
    _ ≤ ∑ i, ∑ p ∈ unitModes d N, torusAngularFrequency k * mass u p * ‖v (k-p) i‖ :=
      Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => component p i)
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.mul_sum,mul_assoc]
      rfl

/-- The constant d+1 comes from the componentwise ℓ¹ norm in the native
Leray bound. The estimate has no dependence on the cutoff or on the size
of the transporting field. -/
theorem inverseMass_mixedTransport (N : ℕ) (u v : Coeff d)
    (support : ∀ k ∉ unitModes d N, ∀ i, v k i = 0) :
    periodicInverseMass N (mixedTransport N u v) ≤ C d * periodicMass N u * periodicMass N v := by
  classical
  let S := unitModes d N
  have shift (p : Mode d) : (∑ k ∈ S, mass v (k-p)) ≤ ∑ q ∈ S, mass v q := by
    let Q := S.image (fun k => k-p)
    have hQ : (∑ q ∈ Q, mass v q) = ∑ k ∈ S, mass v (k-p) :=
      Finset.sum_image fun _ _ _ _ h => sub_left_inj.mp h
    rw [← hQ]
    calc
      _ ≤ ∑ q ∈ Q ∪ S, mass v q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun q _ _ => mass_nonneg v q)
      _ = _ := (Finset.sum_subset Finset.subset_union_right (fun q _ hq => by simp [mass,support q hq])).symm
  have term (k : Mode d) : (torusAngularFrequency k)⁻¹ * mass (mixedTransport N u v) k ≤
      C d * ∑ p ∈ S, mass u p * mass v (k-p) := by
    by_cases h : torusAngularFrequency k = 0
    · simp only [h, inv_zero, zero_mul]
      exact mul_nonneg (C_pos d).le (Finset.sum_nonneg fun p _ => mul_nonneg (mass_nonneg u p) (mass_nonneg v _))
    apply (mul_le_mul_of_nonneg_left (projected_flux_bound N u v k) (inv_nonneg.mpr (angular_nonneg k))).trans_eq
    dsimp [S]
    field_simp
  apply (Finset.sum_le_sum (s := S) (fun k _ => term k)).trans
  rw [← Finset.mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (C_pos d).le
  rw [Finset.sum_comm,periodicMass,Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (shift p) (mass_nonneg u p)

private theorem leray_add (k : Mode d) (v w : Fin d → ℂ) :
    lerayMode k (v+w) = lerayMode k v + lerayMode k w := by
  classical
  funext i
  by_cases hk : k = 0
  · simp [lerayMode,hk]
  · simp only [lerayMode, if_neg hk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

private theorem mixed_add_left (N : ℕ) (u v w : Coeff d) :
    mixedTransport N (u+v) w = mixedTransport N u w + mixedTransport N v w := by
  funext k i
  have split : flux N (u+v) w k = flux N u w k + flux N v w k := by
    funext j
    simp [flux, mul_add, add_mul, Finset.sum_add_distrib]
  exact congrFun (congrArg (lerayMode k) split |>.trans (leray_add _ _ _)) i

private theorem mixed_add_right (N : ℕ) (u v w : Coeff d) :
    mixedTransport N u (v+w) = mixedTransport N u v + mixedTransport N u w := by
  funext k i
  have split : flux N u (v+w) k = flux N u v k + flux N u w k := by
    funext j
    simp [flux, mul_add, Finset.sum_add_distrib]
  exact congrFun (congrArg (lerayMode k) split |>.trans (leray_add _ _ _)) i

private theorem inverseMass_add_le (N : ℕ) (u v : Coeff d) :
    periodicInverseMass N (u+v) ≤ periodicInverseMass N u + periodicInverseMass N v := by
  unfold periodicInverseMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (angular_nonneg k))
  simp only [mass, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

set_option maxHeartbeats 900000 in
/-- Subtracting the two native projected transports costs only the mixed
interaction with the reference and the perturbation's quadratic term. -/
theorem inverseMass_transport_difference (N : ℕ) (u b : Coeff d)
    (solU : ∀ p : Mode d, ∑ j : Fin d, (p j : ℂ) * u p j = 0)
    (solB : ∀ p : Mode d, ∑ j : Fin d, (p j : ℂ) * b p j = 0)
    (suppU : ∀ k ∉ unitModes d N, ∀ i, u k i = 0)
    (suppB : ∀ k ∉ unitModes d N, ∀ i, b k i = 0) :
    periodicInverseMass N ((fun k => lerayMode k (transportMode N u k)) -
      (fun k => lerayMode k (transportMode N b k))) ≤
      C d * (2 * periodicMass N b * periodicMass N (u-b) + periodicMass N (u-b)^2) := by
  let w := u-b
  have suppW : ∀ k ∉ unitModes d N, ∀ i, w k i = 0 := by
    intro k hk i
    simp [w,suppU k hk,suppB k hk]
  have hu : u = b+w := by dsimp [w]; abel
  rw [← mixedTransport_self N u solU, ← mixedTransport_self N b solB]
  change periodicInverseMass N (mixedTransport N u u - mixedTransport N b b) ≤
    C d * (2 * periodicMass N b * periodicMass N w + periodicMass N w^2)
  have expansion : mixedTransport N u u - mixedTransport N b b =
      mixedTransport N b w + mixedTransport N w b + mixedTransport N w w := by
    rw [hu,mixed_add_left,mixed_add_right,mixed_add_right]
    abel
  rw [expansion]
  let bw := mixedTransport N b w
  let wb := mixedTransport N w b
  let ww := mixedTransport N w w
  calc
    periodicInverseMass N (bw + wb + ww) ≤
        periodicInverseMass N (bw + wb) + periodicInverseMass N ww := inverseMass_add_le N _ _
    _ ≤ (periodicInverseMass N bw + periodicInverseMass N wb) + periodicInverseMass N ww :=
      add_le_add_left (inverseMass_add_le N bw wb) _
    _ ≤ ((C d * periodicMass N b * periodicMass N w) + (C d * periodicMass N w * periodicMass N b)) +
        (C d * periodicMass N w * periodicMass N w) :=
      add_le_add (add_le_add (inverseMass_mixedTransport N b w suppW)
        (inverseMass_mixedTransport N w b suppB)) (inverseMass_mixedTransport N w w suppW)
    _ = _ := by ring

/-- The relative estimate applies at every nonnegative time and every cutoff
to two actual Galerkin towers at the same viscosity, with arbitrary data. -/
theorem paired_tower_transport_bound {ν : ℝ} {a b : Coeff d}
    (g : PeriodicGalerkinTower ν a) (f : PeriodicGalerkinTower ν b)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    periodicInverseMass N ((fun k => lerayMode k (transportMode N (g.coeff N t) k)) -
      (fun k => lerayMode k (transportMode N (f.coeff N t) k))) ≤
      C d * (2 * periodicMass N (f.coeff N t) * periodicMass N (g.coeff N t - f.coeff N t) +
        periodicMass N (g.coeff N t - f.coeff N t)^2) :=
  inverseMass_transport_difference N _ _ (g.solenoidal N t ht) (f.solenoidal N t ht)
    (g.support N t ht) (f.support N t ht)

private theorem angular_sq (k : Mode d) :
    (torusAngularFrequency k)^2 = (2 * Real.pi)^2 * (latticeSq k : ℝ) := by
  have hn : (0 : ℤ) ≤ latticeSq k := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  rw [torusAngularFrequency,mul_pow,Real.sq_sqrt (by exact_mod_cast hn)]

private theorem tower_cont {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) (k : Mode d) (i : Fin d) : Continuous (fun t : ℝ => g.coeff N (max t 0) k i) := by
  have hc : ContinuousOn (fun s => g.coeff N s k i) (Ici 0) := by
    by_cases hk : k ∈ unitModes d N
    · exact fun t ht => (g.equation N t ht k hk i).continuousWithinAt
    · exact continuousOn_const.congr (fun t ht => g.support N t ht k hk i)
  exact hc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)

private theorem projected_cont (N : ℕ) {v : ℝ → Coeff d}
    (h : ∀ k i, Continuous (fun t => v t k i)) (k : Mode d) (i : Fin d) :
    Continuous (fun t => lerayMode k (transportMode N (v t) k) i) := by
  classical
  by_cases hk : k = 0
  · simp only [lerayMode, if_pos hk, Pi.zero_apply]
    exact continuous_const
  · simp only [lerayMode, if_neg hk, transportMode]
    apply Continuous.sub
    · fun_prop (disch := assumption)
    · apply Continuous.div_const
      fun_prop (disch := assumption)

private theorem heat_energy {z F : ℝ → ℂ} (hz : Continuous z) (hF : Continuous F)
    {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ode : ∀ s ∈ Ioo 0 t, HasDerivAt z (F s - q • z s) s) :
    ‖z t‖ + q * (∫ s in 0..t, ‖z s‖) ≤ ‖z 0‖ + ∫ s in 0..t, ‖F s‖ := by
  have h := heatMode_dissipation_of_ode hq ht hz.continuousOn hF.continuousOn hF.measurable ode
  have int (g : ℝ → ℝ) (hg : Continuous g) (nonneg : ∀ s, 0 ≤ g s) :
      (∫⁻ s in Ioc 0 t, ENNReal.ofReal (g s)) = ENNReal.ofReal (∫ s in 0..t, g s) := by
    rw [intervalIntegral.integral_of_le ht]
    exact (ofReal_integral_eq_lintegral_ofReal ((hg.intervalIntegrable 0 t).1)
      (Filter.Eventually.of_forall nonneg)).symm
  simp only [← ENNReal.ofReal_mul hq, int (fun s => q * ‖z s‖)
    (continuous_const.mul hz.norm) (fun s => mul_nonneg hq (norm_nonneg _)),
    int _ hF.norm (fun s => norm_nonneg _), intervalIntegral.integral_const_mul,
    ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hq (intervalIntegral.integral_nonneg ht (fun s _ => norm_nonneg _))),
    ← ENNReal.ofReal_add (norm_nonneg _) (intervalIntegral.integral_nonneg ht (fun s _ => norm_nonneg _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg ht (fun s _ => norm_nonneg _)))).mp h

private theorem integral_mass (S : Finset (Mode d)) {t : ℝ}
    (w : Mode d → ℝ) (f : Mode d → Fin d → ℝ → ℝ)
    (hf : ∀ k i, Continuous (f k i)) :
    (∫ s in 0..t, ∑ k ∈ S, w k * ∑ i, f k i s) =
      ∑ k ∈ S, w k * ∑ i, ∫ s in 0..t, f k i s := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
      (fun i _ => (hf k i).intervalIntegrable 0 t)]
  · exact fun k _ => (continuous_const.mul (continuous_finsetSum _ (fun i _ => hf k i))).intervalIntegrable 0 t

/-- Integrated relative inverse-mass inequality for two actual Galerkin
trajectories. It applies without differentiating a norm at zero. -/
theorem paired_tower_energy {ν : ℝ} (hν : 0 ≤ ν) {a b : Coeff d}
    (g : PeriodicGalerkinTower ν a) (f : PeriodicGalerkinTower ν b)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let w := fun s => g.coeff N s - f.coeff N s
    periodicInverseMass N (w t) + ν * (∫ s in 0..t, periodicDissipation N (w s)) ≤
      periodicInverseMass N (w 0) + C d * ∫ s in 0..t,
        (2 * periodicMass N (f.coeff N s) * periodicMass N (w s) + periodicMass N (w s)^2) := by
  let G := fun s => g.coeff N (max s 0)
  let B := fun s => f.coeff N (max s 0)
  let W := fun s => G s - B s
  let F := fun s k i => lerayMode k (transportMode N (B s) k) i - lerayMode k (transportMode N (G s) k) i
  have cw (k : Mode d) (i : Fin d) : Continuous (fun s => W s k i) :=
    (tower_cont g N k i).sub (tower_cont f N k i)
  have cf (k : Mode d) (i : Fin d) : Continuous (fun s => F s k i) :=
    (projected_cont N (tower_cont f N) k i).sub (projected_cont N (tower_cont g N) k i)
  let r := @torusAngularFrequency d
  let S := unitModes d N
  have mode (k : Mode d) (hk : k ∈ S) (i : Fin d) :
      (r k)⁻¹ * ‖W t k i‖ + ν * r k * (∫ s in 0..t, ‖W s k i‖) ≤
      (r k)⁻¹ * ‖W 0 k i‖ + (r k)⁻¹ * ∫ s in 0..t, ‖F s k i‖ := by
    let q := ν * (r k)^2
    have ode (s : ℝ) (hs : s ∈ Ioo 0 t) :
        HasDerivAt (fun z => W z k i) (F s k i - q • W s k i) s := by
      have g' := (g.equation N s hs.1.le k hk i).hasDerivAt (Ici_mem_nhds hs.1)
      have f' := (f.equation N s hs.1.le k hk i).hasDerivAt (Ici_mem_nhds hs.1)
      have delta : periodicGalerkinRhs ν N (g.coeff N s) k i - periodicGalerkinRhs ν N (f.coeff N s) k i =
          F s k i - q • W s k i := by
        simp only [periodicGalerkinRhs,F,G,B,W,Pi.sub_apply,max_eq_left hs.1.le,q,r,angular_sq,
          Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
        ring
      rw [← delta]
      exact (g'.sub f').congr_of_eventuallyEq ((lt_mem_nhds hs.1).mono fun z hz => by
        simp [W,G,B,max_eq_left hz.le])
    have energy : ‖W t k i‖ + q * (∫ s in 0..t, ‖W s k i‖) ≤
        ‖W 0 k i‖ + ∫ s in 0..t, ‖F s k i‖ :=
      heat_energy (cw k i) (cf k i) (mul_nonneg hν (sq_nonneg _)) ht ode
    have cancel : (r k)⁻¹ * q = ν * r k := by
      dsimp [q]
      by_cases zero : r k = 0
      · simp [zero]
      · field_simp
    simpa only [mul_add, ← mul_assoc, cancel] using
      mul_le_mul_of_nonneg_left energy (show 0 ≤ (r k)⁻¹ from inv_nonneg.mpr (angular_nonneg k))
  have energy : periodicInverseMass N (W t) + ν * (∫ s in 0..t, periodicDissipation N (W s)) ≤
      periodicInverseMass N (W 0) + ∫ s in 0..t, periodicInverseMass N (F s) := by
    have h := Finset.sum_le_sum (s := S) (fun k hk =>
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => mode k hk i))
    unfold periodicInverseMass periodicDissipation mass
    rw [integral_mass _ r (fun k i s => ‖W s k i‖) (fun k i => (cw k i).norm),
      integral_mass _ (fun k => (r k)⁻¹) (fun k i s => ‖F s k i‖) (fun k i => (cf k i).norm)]
    simpa only [Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,r,S] using h
  let h := fun s => 2 * periodicMass N (B s) * periodicMass N (W s) + periodicMass N (W s)^2
  have forcing : (∫ s in 0..t, periodicInverseMass N (F s)) ≤ C d * (∫ s in 0..t, h s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht
    · exact (continuous_finsetSum _ fun k _ => continuous_const.mul
        (continuous_finsetSum _ fun i _ => (cf k i).norm)).intervalIntegrable _ _
    · have cb : Continuous (fun s => periodicMass N (B s)) :=
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ => (tower_cont f N k i).norm
      have cm : Continuous (fun s => periodicMass N (W s)) :=
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ => (cw k i).norm
      exact (continuous_const.mul (((continuous_const.mul cb).mul cm).add (cm.pow 2))).intervalIntegrable _ _
    · intro s hs
      have rev : periodicInverseMass N (F s) = periodicInverseMass N
          ((fun k => lerayMode k (transportMode N (g.coeff N s) k)) -
           (fun k => lerayMode k (transportMode N (f.coeff N s) k))) := by
        unfold periodicInverseMass mass
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [F,B,G,max_eq_left hs.1,Pi.sub_apply]
        exact norm_sub_rev _ _
      rw [rev]
      exact (by simpa only [h,W,G,B,max_eq_left hs.1] using paired_tower_transport_bound g f N hs.1)
  have total := energy.trans (add_le_add_right forcing _)
  have remap {P : ℝ → ℝ} (func : ℝ → ℝ) (on : ∀ s ∈ Icc 0 t, P s = func s) :
      (∫ s in 0..t, P s) = ∫ s in 0..t, func s := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact on s (by simpa only [uIcc_of_le ht] using hs)
  dsimp only
  rw [remap _ (P := fun s => periodicDissipation N (W s)) (fun s hs => by
    simp only [W,G,B,max_eq_left hs.1]; rfl),remap _ (P := h) (fun s hs => by
      simp only [h,W,G,B,max_eq_left hs.1]; rfl)] at total
  simpa only [W,G,B,max_eq_left ht,max_self] using total

/-- Absorb the perturbation's self-interaction into viscosity. The large
reference enters quadratically, multiplied by the inverse mass of the
difference. -/
theorem absorb_relative_transport (N : ℕ) (b w : Coeff d) {ν : ℝ} (hν : 0 < ν)
    (small : C d * periodicInverseMass N w ≤ ν/2) :
    C d * (2 * periodicMass N b * periodicMass N w + periodicMass N w^2) ≤
      (3*ν/4) * periodicDissipation N w +
        (4 * (C d)^2 / ν) * (periodicMass N b)^2 * periodicInverseMass N w := by
  let X := periodicInverseMass N w
  let A := periodicMass N b
  let m := periodicMass N w
  let Y := periodicDissipation N w
  let K := C d
  have x0 : 0 ≤ X := Finset.sum_nonneg fun k _ =>
    mul_nonneg (inv_nonneg.mpr (angular_nonneg k)) (mass_nonneg _ _)
  have a0 : 0 ≤ A := Finset.sum_nonneg fun k _ => mass_nonneg _ _
  have y0 : 0 ≤ Y := Finset.sum_nonneg fun k _ => mul_nonneg (angular_nonneg k) (mass_nonneg _ _)
  have k0 : 0 ≤ K := (C_pos d).le
  have interp : m^2 ≤ X*Y := periodic_mass_interpolation N w
  have mroot : m ≤ Real.sqrt X * Real.sqrt Y := by
    rw [← Real.sqrt_mul x0]
    exact (le_abs_self m).trans (Real.abs_le_sqrt interp)
  have mixed := mul_le_mul_of_nonneg_left mroot (show 0 ≤ 2*K*A by positivity)
  have dissip : K * m^2 ≤ (ν/2)*Y :=
    (mul_le_mul_of_nonneg_left interp k0).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right small y0)
  change K * (2*A*m + m^2) ≤ (3*ν/4)*Y + (4*K^2/ν)*A^2*X
  have hl : 2*K*A*(Real.sqrt X*Real.sqrt Y) ≤ ν/4*Y + (4*K^2/ν)*A^2*X := by
    have H := sq_nonneg (ν*Real.sqrt Y-4*K*A*Real.sqrt X)
    simp only [sub_sq,mul_pow,Real.sq_sqrt x0,Real.sq_sqrt y0] at H
    field_simp [hν.ne']
    linarith only [H]
  linarith only [mixed.trans hl,dissip]

/-- A small initial relative inverse mass controls two actual trajectories
on the entire finite window. Only the reference trajectory enters the
exponential; the viscosity gap also controls integrated dissipation. -/
theorem paired_tower_stability {ν : ℝ} (hν : 0 < ν) {a b : Coeff d}
    (g : PeriodicGalerkinTower ν a) (f : PeriodicGalerkinTower ν b)
    (N : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (small : periodicInverseMass N (g.coeff N 0 - f.coeff N 0) *
      Real.exp (∫ s in 0..H, (4*(C d)^2/ν) * (periodicMass N (f.coeff N s))^2) < ν / (2*C d)) :
    ∀ t ∈ Icc 0 H, periodicInverseMass N (g.coeff N t - f.coeff N t) +
      (ν/4) * (∫ s in 0..t, periodicDissipation N (g.coeff N s - f.coeff N s)) ≤
      periodicInverseMass N (g.coeff N 0 - f.coeff N 0) *
        Real.exp (∫ s in 0..t, (4*(C d)^2/ν) * (periodicMass N (f.coeff N s))^2) := by
  let W := fun s => g.coeff N s - f.coeff N s
  let X := fun s => periodicInverseMass N (W s)
  let Y := fun s => periodicDissipation N (W s)
  let A := fun s => periodicMass N (f.coeff N s)
  let M := fun s => periodicMass N (W s)
  let gain := fun s => (4*(C d)^2/ν) * A s^2
  let power := fun s => C d * (2*A s*M s + M s^2)
  let e := fun t => X 0 + ∫ s in 0..t, power s - ν*Y s
  have slice {σ : ℝ} {a : Coeff d} (v : PeriodicGalerkinTower σ a) (k : Mode d) (i : Fin d) :
      ContinuousOn (fun s => v.coeff N s k i) (Icc 0 H) :=
    (tower_cont v N k i).continuousOn.congr (fun s hs => by simp only [max_eq_left hs.1])
  have cw (k : Mode d) (i : Fin d) : ContinuousOn (fun s => W s k i) (Icc 0 H) :=
    (slice g k i).sub (slice f k i)
  have cy : ContinuousOn Y (Icc 0 H) := continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => (cw k i).norm)
  have ca : ContinuousOn A (Icc 0 H) := continuousOn_finsetSum _ fun k _ =>
    continuousOn_finsetSum _ fun i _ => (slice f k i).norm
  have cm : ContinuousOn M (Icc 0 H) := continuousOn_finsetSum _ fun k _ =>
    continuousOn_finsetSum _ fun i _ => (cw k i).norm
  have cr : ContinuousOn power (Icc 0 H) :=
    continuousOn_const.mul (((continuousOn_const.mul ca).mul cm).add (cm.pow 2))
  have dg : ContinuousOn gain (Icc 0 H) := continuousOn_const.mul (ca.pow 2)
  have ce' : ContinuousOn (fun s => power s - ν*Y s) (Icc 0 H) :=
    cr.sub (continuousOn_const.mul cy)
  have int {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 H)) {t : ℝ} (ht : t ∈ Icc 0 H) :
      IntervalIntegrable h volume 0 t :=
    (uIcc_of_le ht.1 ▸ hc.mono (Icc_subset_Icc_right ht.2) : ContinuousOn h (uIcc 0 t)).intervalIntegrable
  have ce : ContinuousOn e (Icc 0 H) := by
    apply continuousOn_const.add
    rw [← uIcc_of_le hH] at ce' ⊢
    exact intervalIntegral.continuousOn_primitive_interval ce'.integrableOn_Icc
  have maj {t : ℝ} (ht : t ∈ Icc 0 H) : X t ≤ e t := by
    have h := paired_tower_energy hν.le g f N ht.1
    change X t + ν * (∫ s in 0..t, Y s) ≤ X 0 + C d * (∫ s in 0..t, 2*A s*M s + M s^2) at h
    dsimp only [e]
    rw [intervalIntegral.integral_sub (f := power) (g := fun s => ν * Y s) (int cr ht) (int (continuousOn_const.mul cy) ht),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have init : e 0 = X 0 := by simp [e]
  have kpos := C_pos d
  have nX : 0 ≤ X 0 := Finset.sum_nonneg fun k _ =>
    mul_nonneg (inv_nonneg.mpr (angular_nonneg k)) (mass_nonneg _ _)
  have bg (s : ℝ) : 0 ≤ gain s := by dsimp [gain]; positivity
  have by' (s : ℝ) : 0 ≤ Y s := Finset.sum_nonneg fun k _ => mul_nonneg (angular_nonneg k) (mass_nonneg _ _)
  have ceDeriv (s : ℝ) (hs : s ∈ Ioo 0 H) : HasDerivAt e (power s - ν*Y s) s := by
    apply HasDerivAt.const_add (X 0)
    exact intervalIntegral.integral_hasDerivAt_right (int ce' ⟨hs.1.le,hs.2.le⟩)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (ce'.mono Ioo_subset_Icc_self) s hs)
      (ce'.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have eineq (s : ℝ) (hs : s ∈ Ioo 0 H) (cap : e s < ν/(2*C d)) :
      power s - ν*Y s + (ν/4) * Y s ≤ gain s * e s := by
    have before := maj (t := s) ⟨hs.1.le,hs.2.le⟩
    have smallW : C d * X s ≤ ν/2 := by
      have hh := (lt_div_iff₀ (show 0 < 2*C d by positivity)).mp (before.trans_lt cap)
      linarith
    have absorb := absorb_relative_transport N (f.coeff N s) (W s) hν smallW
    change power s ≤ (3*ν/4)*Y s + gain s*X s at absorb
    linarith only [absorb,mul_le_mul_of_nonneg_left before (bg s)]
  have ctrl := EnstrophyBootstrap.below_barrier (e := e) (e' := fun s => power s - ν*Y s)
    (b := gain) (z := Y) (ν := ν/4) (by positivity) (init ▸ nX)
    ce dg cy (fun s _ => bg s) (fun s _ => by' s) ceDeriv eineq
    (by simpa only [init] using small)
  intro t ht
  have estimate := (ctrl t ht).2
  rw [init] at estimate
  exact (add_le_add_left (maj ht) _).trans estimate

end
end PriorityBase.TransverseStability
