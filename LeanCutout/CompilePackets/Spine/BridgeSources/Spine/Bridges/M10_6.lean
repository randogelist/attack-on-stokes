import Spine.Bridges.ClockCalculus
import Spine.Bridges.M4_1
import Spine.Bridges.M4_2
import Spine.Bridges.M10_1

/-! # M10.6 · FORCED_CLOSED_CRITICAL_ADMISSION_BUDGET

Scope. An actual forced Stokes reference U and modified correction w exist on [0,T]. Use cutoff
θ=1 on [0,r²], r>0, κ=ν−K supₓ√x θ(x)>0 for x≥0, the native trilinear bounds and integrable
budget terms.

Registered identity. D(t)+κ∫₀ᵗe^{Θ(r)}‖w(r)‖²_Vdr≤D(0). Thus D(0)/r²≤1 gives θ(‖w‖²_H)=1
throughout the interval of existence.

Proof status in the dossier. Derived on the registered inputs. The finite-horizon readout uses
an actual modified solution, the stated trilinear constants and absolute continuity.
Prolongation and infinite-horizon integrability are extra conditions. This unit bound gives no
formula for Tr Πₛ.

Dossier: endpoints/subspines/M10.6.md
-/

namespace AttackOnStokes.Bridges.M10_6

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  kappa : ℝ
  radius : ℝ
  horizon : ℝ
  budget : ℝ → ℝ
  exponent : ℝ → ℝ
  dissipation : ℝ → ℝ
  normSq : ℝ → ℝ
  cutoff : ℝ → ℝ
  exactAt : ℝ → Prop
  matchedExtension : X → Prop
  extendsSolution : X → Prop
  weightedEnergyDt : ℝ → ℝ
  paidMixedTerms : ℝ → ℝ
  paidForce : ℝ → ℝ

variable {X : Type*} (ctx : Context X)

/-- The cutoff makes the quadratic correction dissipative after payment for the mixed terms. Inputs:
critical_young_square. -/
def step1 : Prop :=
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) ctx.horizon), ctx.weightedEnergyDt t +
    ctx.kappa * ctx.dissipation t ≤ ctx.paidMixedTerms t + ctx.paidForce t

/-- The backward tail in D cancels both positive contributions. Inputs: S1,
caloric_primitive_hasDerivAt, primitive_monotone_on_halfopen. -/
def step2 : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.budget t + ctx.kappa * (∫ r in (0 : ℝ)..t, Real.exp
    (ctx.exponent r) * ctx.dissipation r) ≤ ctx.budget 0

/-- The closed budget, including equality, gives an exact forced solution. Inputs: S2. -/
def step3 : Prop :=
  0 < ctx.radius → ctx.budget 0 / ctx.radius ^ 2 ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.cutoff
    (ctx.normSq t) = 1 ∧ ctx.exactAt t

/-- Prolongation through a finite endpoint uses the same solution and its endpoint trace. Inputs:
S2, CRITICAL_HHALF_STRONG_TRACE_OF_INTEGRAL_EVOLUTION. -/
def step4 : Prop :=
  ∀ v, ctx.matchedExtension v → ctx.extendsSolution v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx ∧ step4 ctx

end

end AttackOnStokes.Bridges.M10_6

namespace AttackOnStokes.Bridges.M10_6

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

/-- An equation on a closed time interval uses its one-sided endpoint derivatives. -/
def EvolvesOn {V F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (embed : V → F) (rhs : ℝ → V → F) (w : ℝ → V) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => embed (w r)) (rhs t (w t)) (Icc a b) t

/-- Pieces for the same modified equation join at a matching endpoint value.
At the join their one-sided derivatives both equal the same vector field. -/
theorem joinAtTrace {V F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {embed : V → F} {rhs : ℝ → V → F} {u v : ℝ → V} {s T b : ℝ}
    (hs : s ≤ T) (hb : T ≤ b) (hu : EvolvesOn embed rhs u s T)
    (hv : EvolvesOn embed rhs v T b) (matchAt : u T = v T) :
    ∃ U, EvolvesOn embed rhs U s b ∧ EqOn U u (Icc s T) ∧ EqOn U v (Icc T b) := by
  let U := fun t => if t ≤ T then u t else v t
  have left : EqOn U u (Icc s T) := fun t ht => if_pos ht.2
  have right : EqOn U v (Icc T b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · simp [U, matchAt]
    · exact if_neg h.not_ge
  have dl (t : ℝ) (ht : t ∈ Icc s T) :
      HasDerivWithinAt (fun r => embed (U r)) (rhs t (U t)) (Icc s T) t := by
    rw [left ht]
    exact (hu t ht).congr_of_mem (fun r hr => congrArg embed (left hr)) ht
  have dr (t : ℝ) (ht : t ∈ Icc T b) :
      HasDerivWithinAt (fun r => embed (U r)) (rhs t (U t)) (Icc T b) t := by
    rw [right ht]
    exact (hv t ht).congr_of_mem (fun r hr => congrArg embed (right hr)) ht
  refine ⟨U, ?_, left, right⟩
  intro t ht
  rcases lt_trichotomy t T with h | rfl | h
  · apply (dl t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
        with x hx h'
    exact ⟨hx.1, h'.le⟩
  · exact ((dl t ⟨hs, le_rfl⟩).union (dr t ⟨le_rfl, hb⟩)).mono (by
      intro r hr
      rcases le_total r t with h | h
      · exact Or.inl ⟨hr.1, h⟩
      · exact Or.inr ⟨h, hr.2⟩)
  · apply (dr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
        with x hx h'
    exact ⟨h'.le, hx.2⟩

section Correction

variable {V F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : M10_1.EnergyPivot V F H)

noncomputable def correctionRhs (ν : ℝ) (θ : ℝ → ℝ) (U : ℝ → V) (t : ℝ) (x : V) : F :=
  -(ν • p.stokes x) - θ (‖p.embed x‖ ^ 2) • p.convection x x -
    (p.convection (U t) x + p.convection x (U t)) - p.convection (U t) (U t)

noncomputable def mixedRate (κ K : ℝ) (U : ℝ → V) (t : ℝ) : ℝ :=
  2 * K ^ 2 / κ * ‖U t‖ ^ 2

noncomputable def sourceCost (κ : ℝ) (U : ℝ → V) (t : ℝ) : ℝ :=
  2 / κ * ‖p.convection (U t) (U t)‖ ^ 2

noncomputable def correctionContext (j : V →ₗ[ℝ] F) (ν κ K radius T : ℝ)
    (θ : ℝ → ℝ) (U w : ℝ → V) (force : ℝ → F) : Context (ℝ × (ℝ → V)) where
  kappa := κ
  radius := radius
  horizon := T
  budget := ClockCalculus.budget T (mixedRate κ K U) (fun t => ‖p.embed (w t)‖ ^ 2) (sourceCost p κ U)
  exponent := ClockCalculus.tail (mixedRate κ K U) T
  dissipation t := ‖w t‖ ^ 2
  normSq t := ‖p.embed (w t)‖ ^ 2
  cutoff := θ
  exactAt t := HasDerivWithinAt (fun r => j (U r + w r))
    (force t - ν • p.stokes (U t + w t) - p.convection (U t + w t) (U t + w t)) (Icc 0 T) t
  matchedExtension v := T < v.1 ∧ v.2 T = w T ∧ EvolvesOn j (correctionRhs p ν θ U) v.2 T v.1
  extendsSolution v := ∃ W, EvolvesOn j (correctionRhs p ν θ U) W 0 v.1 ∧
    EqOn W w (Icc 0 T) ∧ EqOn W v.2 (Icc T v.1)
  weightedEnergyDt := deriv (fun t => ‖p.embed (w t)‖ ^ 2)
  paidMixedTerms t := mixedRate κ K U t * ‖p.embed (w t)‖ ^ 2
  paidForce := sourceCost p κ U

/-- The dissipative margin is the viscosity minus the trilinear constant
times the supremum of the scalar cutoff profile on nonnegative energies. -/
noncomputable def cutoffMargin (ν K : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ν - K * sSup ((fun y : ℝ => Real.sqrt y * θ y) '' Ici 0)

theorem selfInteractionOfCutoff (ν K : ℝ) (hK : 0 ≤ K) (θ : ℝ → ℝ)
    (nonneg : ∀ y, 0 ≤ y → 0 ≤ θ y)
    (bounded : BddAbove ((fun y : ℝ => Real.sqrt y * θ y) '' Ici 0))
    (x : V) (trilinear : -p.duality (p.convection x x) x ≤ K * ‖p.embed x‖ * ‖x‖^2) :
    -θ (‖p.embed x‖ ^ 2) * p.duality (p.convection x x) x ≤
      (ν - cutoffMargin ν K θ) * ‖x‖^2 := by
  let y := ‖p.embed x‖ ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  have bound := le_csSup bounded
    (show Real.sqrt y * θ y ∈ (fun v : ℝ => Real.sqrt v * θ v) '' Ici 0 from ⟨y, hy, rfl⟩)
  have he : Real.sqrt y = ‖p.embed x‖ := Real.sqrt_sq (norm_nonneg _)
  rw [he] at bound
  calc
    _ ≤ θ y * (K * ‖p.embed x‖ * ‖x‖^2) := by
      simpa only [neg_mul, mul_neg] using mul_le_mul_of_nonneg_left trilinear (nonneg y hy)
    _ = K * (‖p.embed x‖ * θ y) * ‖x‖^2 := by ring
    _ ≤ _ := by
      rw [cutoffMargin, sub_sub_cancel]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound hK) (sq_nonneg _)

private theorem young_two (κ x y : ℝ) (hκ : 0 < κ) :
    2 * x * y ≤ κ * y ^ 2 / 2 + 2 / κ * x ^ 2 := by
  apply (mul_le_mul_iff_left₀ hκ).mp
  field_simp [hκ.ne']
  nlinarith only [sq_nonneg (κ * y - 2*x)]

/-- A closed finite-horizon certificate for an actual modified flow and
Stokes reference. The continuation statement joins a supplied local restart
in the same class and uses its same endpoint value. -/
theorem closedCorrectionBudget {ν κ K r T : ℝ} (lift : H →L[ℝ] F)
    (pivotLaw : ∀ v x, p.duality (lift v) x = ⟪p.embed x, v⟫_ℝ)
    (hκ : 0 < κ) (hT : 0 ≤ T) (θ : ℝ → ℝ) (U w : ℝ → V) (force : ℝ → F)
    (cutoff : ∀ x ∈ Icc 0 (r^2), θ x = 1)
    (stokes : EvolvesOn (fun x => lift (p.embed x)) (fun t x => force t - ν • p.stokes x) U 0 T)
    (modified : EvolvesOn (fun x => lift (p.embed x)) (correctionRhs p ν θ U) w 0 T)
    (smooth : ∀ᵐ t ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ (fun x => p.embed (w x)) t)
    (energyAC : AbsolutelyContinuousOnInterval (fun t => ‖p.embed (w t)‖ ^ 2) 0 T)
    (rateInt : IntervalIntegrable (mixedRate κ K U) volume 0 T)
    (dissInt : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume 0 T)
    (forceInt : IntervalIntegrable (sourceCost p κ U) volume 0 T)
    (selfBound : ∀ t ∈ Ioo 0 T, -θ (‖p.embed (w t)‖ ^ 2) *
      p.duality (p.convection (w t) (w t)) (w t) ≤ (ν-κ) * ‖w t‖ ^ 2)
    (mixedBound : ∀ t ∈ Ioo 0 T, -p.duality (p.convection (U t) (w t) +
      p.convection (w t) (U t)) (w t) ≤ K * ‖U t‖ * ‖p.embed (w t)‖ * ‖w t‖) :
    let j := lift.toLinearMap.comp p.embed
    let c := correctionContext p j ν κ K r T θ U w force
    conclusion c ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      deriv c.budget t ≤ -κ * Real.exp (c.exponent t) * c.dissipation t := by
  let j := lift.toLinearMap.comp p.embed
  let c := correctionContext p j ν κ K r T θ U w force
  let y := fun t => ‖p.embed (w t)‖ ^ 2
  let z := fun t => ‖w t‖ ^ 2
  let β := mixedRate κ K U
  let g := sourceCost p κ U
  have paid : step1 c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, smooth] with t ht diff
    have d := diff.hasDerivAt
    have hj := (lift.hasFDerivAt.comp_hasDerivAt t d)
    have hm := (modified t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hder := hj.unique hm
    have hy := d.norm_sq.deriv
    have hbalance : deriv y t = 2 * p.duality (correctionRhs p ν θ U t (w t)) (w t) := by
      rw [← hder, pivotLaw]
      exact hy
    have hs := selfBound t ht
    have hmixed := mixedBound t ht
    have hforce := p.force_bound (-(p.convection (U t) (U t))) (w t)
    simp only [map_neg, LinearMap.neg_apply, norm_neg] at hforce
    have ym := young_two κ (K * ‖U t‖ * ‖p.embed (w t)‖) ‖w t‖ hκ
    have yf := young_two κ ‖p.convection (U t) (U t)‖ ‖w t‖ hκ
    change deriv y t + κ * ‖w t‖ ^ 2 ≤ mixedRate κ K U t * ‖p.embed (w t)‖ ^ 2 + sourceCost p κ U t
    rw [hbalance]
    simp only [correctionRhs, map_sub, map_neg, map_smul, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, p.stokes_pair, mixedRate, sourceCost]
    simp only [div_eq_mul_inv] at ym yf ⊢
    nlinarith only [hs, hmixed, hforce, ym, yf]
  obtain ⟨decreasing, integrated⟩ :=
    ClockCalculus.integrated_budget hT β y z g energyAC rateInt dissInt forceInt paid
  have closed : step3 c := by
    intro hr hbudget t ht
    have h0 := (div_le_one (sq_pos_of_pos hr)).mp hbudget
    have hd := integrated t ht
    change ClockCalculus.budget T β y g t + κ * _ ≤ _ at hd
    have hp : 0 ≤ ∫ x in (0:ℝ)..t, Real.exp (ClockCalculus.tail β T x) * z x :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hD : ClockCalculus.budget T β y g t ≤ r ^ 2 := by
      change ClockCalculus.budget T β y g 0 ≤ r ^ 2 at h0
      linarith only [hd, h0, mul_nonneg hκ.le hp]
    have hθ : 0 ≤ ClockCalculus.tail β T t := by
      rw [ClockCalculus.tail_eq]
      apply intervalIntegral.integral_nonneg ht.2
      intro x _
      dsimp [β, mixedRate]
      positivity
    have hg : 0 ≤ ClockCalculus.tail (fun x => Real.exp (ClockCalculus.tail β T x) * g x) T t := by
      rw [ClockCalculus.tail_eq]
      apply intervalIntegral.integral_nonneg ht.2
      intro x _
      dsimp [g, sourceCost]
      positivity
    have hyle := mul_le_mul_of_nonneg_right (Real.one_le_exp hθ) (sq_nonneg ‖p.embed (w t)‖)
    have hcut : θ (y t) = 1 := cutoff _ ⟨sq_nonneg _, by
      change y t ≤ _
      change Real.exp (ClockCalculus.tail β T t) * y t + _ ≤ _ at hD
      change 1 * y t ≤ _ at hyle
      linarith only [hyle, hD, hg]⟩
    refine ⟨hcut, ?_⟩
    have sum := (stokes t ht).add (modified t ht)
    change HasDerivWithinAt (fun r => j (U r + w r)) _ _ _
    have trace : (fun r => j (U r + w r)) = (fun r => lift (p.embed (U r))) + (fun r => lift (p.embed (w r))) := by ext r; simp [j]
    rw [trace]
    convert sum using 1
    change force t - ν • p.stokes (U t + w t) - p.convection (U t + w t) (U t + w t) =
      _ + correctionRhs p ν θ U t (w t)
    simp only [correctionRhs, ← show y t = ‖p.embed (w t)‖ ^ 2 from rfl, hcut,
      one_smul, map_add, LinearMap.add_apply, smul_add]
    abel
  refine ⟨⟨paid, integrated, closed, ?_⟩, decreasing⟩
  rintro ⟨b, v⟩ ⟨hb, htrace, hv⟩
  exact joinAtTrace hT hb.le modified hv htrace.symm

end Correction

end AttackOnStokes.Bridges.M10_6

#print axioms AttackOnStokes.Bridges.M10_6.closedCorrectionBudget
