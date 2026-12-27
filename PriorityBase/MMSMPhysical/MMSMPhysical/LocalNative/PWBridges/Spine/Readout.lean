import MMSMPhysical.LocalNative.Deterministic.main

/-!
BX07, BX09 and BX10. The residual inputs below concern individual
spatial states. None asks for time regularity of a physical solution.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set Asymptotics
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open CXCore Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω} {ν : MMSM.RealViscosity}

/-- The domain has the actual subspace topology of solenoidal Schwartz data. -/
structure DatumLift (d : ℕ) where
  Z : WholeCore d →L[ℝ] (angular d).X
  core : ∀ a, Z a ∈ (angular d).smoothCore
  inversion : ∀ a, wholeVelocity (Z a) = fun x => (wholeInput a).value x

theorem wholeInitial (hd : 2 ≤ d) (c : WholeTransform d) (a : DatumLift d) :
    InitialFacts (wholeModel d hd) := by
  let v : WholeCore d → Euclidean.Field d := fun b x => (wholeInput b).value x
  have lift (b : WholeCore d) : angularLift (v b) = bridge (angular d) (a.Z b) := by
    have h := (whole_core hd c _ (a.core b)).1
    change angularLift (wholeVelocity (a.Z b)) = _ at h
    rw [a.inversion] at h
    exact h
  have high (b : WholeCore d) : (wholeModel d hd).high (v b) = a.Z b := by
    change (angular d).raise (angularLift (v b)) = _
    rw [lift, raise_bridge]
  constructor
  · change ∀ b : WholeCore d, (wholeModel d hd).Represented (v b)
    exact fun b => ⟨a.Z b, a.core b, a.inversion b⟩
  · change ∀ b e : WholeCore d, angularLift (v (b+e)) = angularLift (v b) + angularLift (v e)
    intro b e
    rw [lift, lift, lift, map_add, map_add]
  · change ∀ (r : ℝ) (b : WholeCore d), angularLift (v (r • b)) = r • angularLift (v b)
    intro r b
    rw [lift, lift, map_smul, map_smul]
  · change Continuous (fun b : WholeCore d => (angular d).lower ((wholeModel d hd).high (v b)))
    simp only [high]
    exact (angular d).lower.continuous.comp a.Z.continuous

namespace Observation
open Translation

/-- Bounded powers of the lowering map. -/
def dropOrder (M : Chart d Ω) : ℕ → M.X →L[ℝ] M.X
  | 0 => ContinuousLinearMap.id ℝ M.X
  | n+1 => M.lower.comp (dropOrder M n)

theorem lower_higher {z : M.X} (hz : z ∈ M.smoothCore) (n : ℕ) :
    M.lower (M.higher (n+1) z) = M.higher n z := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.lower_ae (M.higher (n+1) z), higher_spec M hz (n+1),
    higher_spec M hz n] with k hl h₁ h₂
  rw [hl,h₁,h₂,Chart.higherRaw,Chart.higherRaw,smul_smul,pow_succ',
    ← mul_assoc,inv_mul_cancel₀ (M.bessel_pos k).ne',one_mul]

theorem drop_higher {z : M.X} (hz : z ∈ M.smoothCore) (n j : ℕ) :
    dropOrder M n (M.higher (j+n) z) = M.higher j z := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change M.lower (dropOrder M n (M.higher (j+n.succ) z)) = _
    rw [show j+n.succ = (j+1)+n by omega, ih, lower_higher hz]

private theorem drop_le (M : Chart d Ω) (n : ℕ) (u : M.X) :
    ‖dropOrder M n u‖ ≤ ‖u‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans _ ih
    change ‖M.lower (dropOrder M n u)‖ ≤ _
    rw [← one_mul ‖dropOrder M n u‖]
    apply M.scale_bound _ _ zero_le_one
    filter_upwards [M.lower_ae (dropOrder M n u)] with k h
    rw [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (M.bessel_pos k).le)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (M.one_le_bessel k)) (norm_nonneg _)

variable (P : ProductFacts M)

def shifted (n : ℕ) (x : Fin d → ℝ) : M.X →L[ℝ] M.X :=
  (op P x).comp (dropOrder M n)

private theorem red_ae (h : Fin d → ℝ) (u : M.X) :
    ∀ᵐ k ∂M.μ, (reducedOp P h u).val k = reduced M h k • u.val k :=
  reducedRaw_ae P h u.val

/-- The derivative direction belongs to a finite-dimensional real space. -/
private def redLinear : (Fin d → ℝ) →ₗ[ℝ] M.X →L[ℝ] M.X where
  toFun := reducedOp P
  map_add' h k := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    apply Lp.ext
    change ∀ᵐ ξ ∂M.μ, (reducedOp P (h+k) u).val ξ =
      ((reducedOp P h u).val + (reducedOp P k u).val) ξ
    filter_upwards [red_ae P (h+k) u, red_ae P h u, red_ae P k u,
      Lp.coeFn_add (reducedOp P h u).val (reducedOp P k u).val] with ξ he hh hk ha
    rw [he,ha,Pi.add_apply,hh,hk,← add_smul]
    simp only [reduced,exponent_add,add_div]
  map_smul' c h := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    apply Lp.ext
    change ∀ᵐ ξ ∂M.μ, (reducedOp P (c • h) u).val ξ = (c • (reducedOp P h u).val) ξ
    filter_upwards [red_ae P (c • h) u, red_ae P h u,
      Lp.coeFn_smul c (reducedOp P h u).val] with ξ he hh hs
    have eq : (∑ j, M.k ξ j * (c • h) j) = c * ∑ j, M.k ξ j * h j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [he,hs,Pi.smul_apply,hh,← Complex.coe_smul,smul_smul]
    congr 1
    unfold reduced exponent
    rw [eq,Complex.ofReal_mul]
    ring

private def differential (n : ℕ) (x : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] M.X →L[ℝ] M.X :=
  ((ContinuousLinearMap.compL ℝ M.X M.X M.X).flip (shifted P (n+1) x)).comp
    (redLinear P).toContinuousLinearMap

private theorem phaseError (M : Chart d Ω) (x h : Fin d → ℝ) (k : Ω) :
    ‖χ M (x+h) k - χ M x k - exponent M h k * χ M x k‖ ≤ 3 * ‖exponent M h k‖^2 := by
  let z := exponent M h k
  have he : χ M (x+h) k = χ M x k * Complex.exp z :=
    (congrArg Complex.exp (exponent_add M x h k)).trans (Complex.exp_add _ _)
  rw [he,show χ M x k * Complex.exp z - χ M x k - exponent M h k * χ M x k =
    χ M x k * (Complex.exp z - 1 - z) by dsimp [z]; ring,norm_mul,unit,one_mul]
  change ‖Complex.exp z - 1 - z‖ ≤ 3 * ‖z‖^2
  by_cases hz : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le hz).trans (by nlinarith [sq_nonneg ‖z‖])
  have hu : ‖Complex.exp z‖ = 1 := unit M h k
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le (Complex.exp z) 1) (le_refl ‖z‖)).trans
  rw [hu,norm_one]
  nlinarith

private theorem boundError (x h : Fin d → ℝ) (u : M.X) :
    ‖op P (x+h) (M.lower (M.lower u)) - op P x (M.lower (M.lower u)) -
      reducedOp P h (op P x (M.lower u))‖ ≤ 3 * ((d : ℝ) * ‖h‖)^2 * ‖u‖ := by
  let v := op P (x+h) (M.lower (M.lower u))
  let w := op P x (M.lower (M.lower u))
  let y := reducedOp P h (op P x (M.lower u))
  apply M.scale_bound _ _ (by positivity)
  filter_upwards [Lp.coeFn_sub (v.val-w.val) y.val,Lp.coeFn_sub v.val w.val,
    op_ae P (x+h) (M.lower (M.lower u)),op_ae P x (M.lower (M.lower u)),
    red_ae P h (op P x (M.lower u)),op_ae P x (M.lower u),
    M.lower_ae (M.lower u),M.lower_ae u] with k hs ht ha hb hr ho hl hm
  change ‖((v.val - w.val) - y.val) k‖ ≤ _
  rw [hs,Pi.sub_apply,ht,Pi.sub_apply]
  dsimp only [v,w,y]
  have re : reduced M h k • (χ M x k • ((M.bessel k)⁻¹ • u.val k)) =
      (exponent M h k * χ M x k) • ((M.bessel k)⁻¹ • ((M.bessel k)⁻¹ • u.val k)) := by
    simp only [← Complex.coe_smul,smul_smul,Complex.ofReal_inv,reduced,div_eq_mul_inv]
    congr 1
    ring
  rw [ha,hb,hr,ho,hl,hm,re,← sub_smul,← sub_smul,norm_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (M.bessel_pos k).le)]
  have he := (phaseError M x h k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (exponent_bound P h k) 2) (by norm_num))
  have hk := M.bessel_pos k
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤
    (M.bessel k)⁻¹ * ((M.bessel k)⁻¹ * ‖u.val k‖))).trans
  exact le_of_eq (by field_simp [hk.ne'])

/- Establish the calculus statements in an arbitrary normed codomain.
This keeps the nested operator spaces out of the little-o conversion. -/
section Calculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : (Fin d → ℝ) → F} {A : (Fin d → ℝ) →L[ℝ] F} {x : Fin d → ℝ}

private theorem of_quadratic_error
    (err : ∀ h, ‖f (x+h) - f x - A h‖ ≤ 3 * ((d : ℝ) * ‖h‖)^2) :
    HasFDerivAt f A x := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply isLittleO_iff.mpr
  intro ε hε
  let c : ℝ := 3 * (d : ℝ)^2
  have hc : Tendsto (fun h : Fin d → ℝ => c * ‖h‖) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun h : Fin d → ℝ => c * ‖h‖) :=
      continuous_const.mul continuous_norm
    simpa only [norm_zero, mul_zero] using hcont.tendsto 0
  filter_upwards [hc.eventually_lt_const hε] with h hh
  apply (err h).trans
  rw [show 3 * ((d : ℝ) * ‖h‖)^2 = c * ‖h‖ * ‖h‖ by dsimp only [c]; ring]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

private theorem fderiv_value (hd : HasFDerivAt f A x) (h : Fin d → ℝ) :
    fderiv ℝ f x h = A h := by
  rw [hd.fderiv]

end Calculus

private theorem diff_shifted (n : ℕ) (x : Fin d → ℝ) :
    HasFDerivAt (shifted P (n+2)) (differential P n x) x := by
  refine of_quadratic_error (F := M.X →L[ℝ] M.X) (f := shifted P (n+2))
    (A := differential P n x) (x := x) ?_
  intro h
  let R : M.X →L[ℝ] M.X :=
    shifted P (n+2) (x+h) - shifted P (n+2) x - differential P n x h
  refine R.opNorm_le_bound (by positivity : 0 ≤ 3 * ((d : ℝ) * ‖h‖)^2) ?_
  intro v
  exact (boundError P x h (dropOrder M n v)).trans
    (mul_le_mul_of_nonneg_left (drop_le M n v) (by positivity))

/-- We spend one extra order so the base case follows from differentiability. -/
theorem shifted_smooth (j : ℕ) : ContDiff ℝ j (shifted P (j+2)) := by
  induction j with
  | zero =>
    apply contDiff_zero.mpr
    exact continuous_iff_continuousAt.mpr fun x => (diff_shifted P 0 x).continuousAt
  | succ j ih =>
    change ContDiff ℝ ((j : ℕ∞ω)+1) (shifted P (j+1+2))
    apply contDiff_succ_iff_fderiv_apply.mpr
    refine ⟨fun x => (diff_shifted P (j+1) x).differentiableAt,?_,?_⟩
    · simp
    · intro h
      have he : (fun x => fderiv ℝ (shifted P (j+1+2)) x h) =
          fun x => (reducedOp P h).comp (shifted P (j+2) x) := by
        funext x
        exact fderiv_value (F := M.X →L[ℝ] M.X) (diff_shifted P (j+1) x) h
      rw [he]
      exact ((ContinuousLinearMap.compL ℝ M.X M.X M.X) (reducedOp P h)).contDiff.comp ih

def coords (d : ℕ) : Euclidean.Space d →L[ℝ] (Fin d → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap

def observe (u : M.X) (x : Euclidean.Space d) : M.X :=
  op P (coords d x) (M.higher 1 u)

variable {s T t : ℝ} {z : ℝ → M.X}

theorem joint (hz : SmoothSlab M s T z) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Euclidean.Space d => observe P (z w.1) w.2)
      {w | w.1 ∈ tailSet s T} := by
  apply contDiffOn_infty.mpr
  intro j
  let S : Set (ℝ × Euclidean.Space d) := {w | w.1 ∈ tailSet s T}
  have ha : ContDiff ℝ j (fun w : ℝ × Euclidean.Space d =>
      shifted P (j+2) (coords d w.2)) :=
    (shifted_smooth P j).comp ((coords d).contDiff.comp contDiff_snd)
  have hc : ContDiffOn ℝ j (fun r => M.higher (1+(j+2)) (z r)) (Icc s T) :=
    (contDiffOn_infty.mp (hz.2 (1+(j+2)))) j
  have hb : ContDiffOn ℝ j (fun w : ℝ × Euclidean.Space d =>
      M.higher (1+(j+2)) (z w.1)) S :=
    hc.comp contDiff_fst.contDiffOn (fun _ hw => tail_mem hw)
  apply (ha.contDiffOn.clm_apply hb).congr
  intro w hw
  change op P (coords d w.2) (M.higher 1 (z w.1)) =
    op P (coords d w.2) (dropOrder M (j+2) (M.higher (1+(j+2)) (z w.1)))
  rw [drop_higher (hz.1 _ (tail_mem hw))]

theorem tail_nhds (ht : t ∈ tailSet s T) : Icc s T ∈ 𝓝[Ici (0 : ℝ)] t := by
  rcases ht.2.1 with h | h
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2.2)] with r hr hlt
    exact ⟨h.le.trans hr, hlt.le⟩
  · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h ht.2.2)

variable {P}

/-- A single strong time suffices. The derivative of the first higher
order is taken from the slab before any bounded operator is applied. -/
theorem first_rate (hz : SmoothSlab M s T z) (ht : t ∈ tailSet s T)
    (strong : StrongAt P ν z t) :
    ∃ y : M.X, HasDerivWithinAt (fun r => M.higher 1 (z r)) y (Ici 0) t ∧
      twice M (M.lower y) = timeRHS P ν (z t) := by
  have hd := ((hz.2 1).differentiableOn (by simp) t (tail_mem ht)).hasDerivWithinAt
  refine ⟨_, hd.mono_of_mem_nhdsWithin (tail_nhds ht), ?_⟩
  let L := (twice M).comp M.lower
  have he : HasDerivWithinAt (fun r => twice M (z r))
      (L (derivWithin (fun r => M.higher 1 (z r)) (Icc s T) t)) (Icc s T) t := by
    apply (L.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_mem _ (tail_mem ht)
    intro r hr
    change twice M (z r) = twice M (M.lower (M.higher (0+1) (z r)))
    rw [lower_higher (hz.1 r hr),M.higher_zero]
  have hu := uniqueDiffOn_Ici (0 : ℝ) t ht.1
  exact ((he.mono_of_mem_nhdsWithin (tail_nhds ht)).derivWithin hu).symm.trans
    (HasDerivWithinAt.derivWithin strong hu)

theorem read_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hz : SmoothSlab M s T z) (ht : t ∈ tailSet s T) {y : M.X}
    (hy : HasDerivWithinAt (fun r => M.higher 1 (z r)) y (Ici 0) t)
    (L : M.X →L[ℝ] F) (v : M.X → F) (hv : ∀ u ∈ M.smoothCore, v u = L (M.higher 1 u)) :
    derivWithin (fun r => v (z r)) (Ici 0) t = L y := by
  have h' := (L.hasFDerivAt.comp_hasDerivWithinAt t hy).mono
    (show Ici (0 : ℝ) ∩ Icc s T ⊆ Ici 0 from inter_subset_left)
  have ht' : t ∈ Ici (0 : ℝ) ∩ Icc s T := ⟨ht.1,tail_mem ht⟩
  have hc : HasDerivWithinAt (fun r => v (z r)) (L y) (Ici 0 ∩ Icc s T) t :=
    h'.congr_of_mem (fun r hr => hv _ (hz.1 _ hr.2)) ht'
  have hm : Ici (0 : ℝ) ∩ Icc s T ∈ 𝓝[Ici (0 : ℝ)] t :=
    inter_mem self_mem_nhdsWithin (tail_nhds ht)
  exact (hc.mono_of_mem_nhdsWithin hm).derivWithin (uniqueDiffOn_Ici _ _ ht.1)

end Observation
open Observation

structure TorusObservation (P : ProductFacts (lattice d)) where
  ell : (lattice d).X →L[ℝ] Periodic.Space d
  Q : (lattice d).X →L[ℝ] (lattice d).X →L[ℝ] ℝ
  velocity : ∀ u ∈ (lattice d).smoothCore, ∀ x,
    torusVelocity u (Periodic.quotientPoint x) = ell (observe P u x)
  pressure : ∀ u ∈ (lattice d).smoothCore, ∀ x,
    torusPressure (torusVelocity u) (Periodic.quotientPoint x) =
      Q (observe P u x) (observe P u x)
  mean : ∀ u ∈ (lattice d).smoothCore, (∫ x, torusPressure (torusVelocity u) x) = 0

structure WholeObservation (P : ProductFacts (angular d)) where
  ell : (angular d).X →L[ℝ] Euclidean.Space d
  Q : (angular d).X →L[ℝ] (angular d).X →L[ℝ] ℝ
  velocity : ∀ u ∈ (angular d).smoothCore, ∀ x, wholeVelocity u x = ell (observe P u x)
  pressure : ∀ u ∈ (angular d).smoothCore, ∀ x,
    wholeQ u x = Q (observe P u x) (observe P u x)
  div : ∀ u ∈ (angular d).smoothCore, ∀ x, Euclidean.divergence (wholeVelocity u) x = 0

def WholeForce {P : ProductFacts (angular d)} (a : WholeObservation P)
    (ν : MMSM.RealViscosity) : Prop :=
  ∀ u ∈ (angular d).smoothCore, ∀ y, twice (angular d) ((angular d).lower y) = timeRHS P ν u →
    ∀ x : Euclidean.Space d, a.ell (Translation.op P (coords d x) y) +
      fderiv ℝ (wholeVelocity u) x (wholeVelocity u x) + Euclidean.gradient (wholeQ u) x =
      ν.val • Euclidean.laplacian (wholeVelocity u) x

def TorusForce {P : ProductFacts (lattice d)} (a : TorusObservation P)
    (ν : MMSM.RealViscosity) : Prop :=
  ∀ u ∈ (lattice d).smoothCore, ∀ y, twice (lattice d) ((lattice d).lower y) = timeRHS P ν u →
    ∀ (x : Periodic.Space d) (i : Fin d),
    let b := Periodic.quotientPoint x
    a.ell (Translation.op P (coords d x) y) i +
      (∑ j, torusVelocity u b j * Periodic.coordinateDerivative (fun w => torusVelocity u w i) j b) +
      Periodic.coordinateDerivative (torusPressure (torusVelocity u)) i b =
      ν.val * ∑ j, Periodic.coordinateDerivative
        (fun w => Periodic.coordinateDerivative (fun v => torusVelocity u v i) j w) j b

theorem wholeTests {P : ProductFacts (angular d)} (a : WholeObservation P)
    (f : WholeForce a ν) : WholeTests P ν where
  velocity := by
    intro s T z hz
    apply (a.ell.contDiff.comp_contDiffOn (Observation.joint P hz)).congr
    exact fun w hw => a.velocity _ (hz.1 _ (tail_mem hw)) w.2
  pressure := by
    intro s T z hz
    have h := Observation.joint P hz
    apply ((a.Q.contDiff.comp_contDiffOn h).clm_apply h).congr
    exact fun w hw => a.pressure _ (hz.1 _ (tail_mem hw)) w.2
  div := a.div
  equation := by
    intro s T z hz t ht strong x
    obtain ⟨y,hy,he⟩ := first_rate hz ht strong
    have hd := read_deriv hz ht hy (a.ell.comp (Translation.op P (coords d x)))
      (fun u => wholeVelocity u x) (fun u hu => a.velocity u hu x)
    change derivWithin (fun r => wholeVelocity (z r) x) (Ici 0) t = _ at hd
    rw [hd]
    exact f _ (hz.1 _ (tail_mem ht)) y he x

theorem torusTests {P : ProductFacts (lattice d)} (a : TorusObservation P)
    (f : TorusForce a ν) : TorusTests P ν where
  velocity := by
    intro s T z hz
    apply (a.ell.contDiff.comp_contDiffOn (Observation.joint P hz)).congr
    exact fun w hw => a.velocity _ (hz.1 _ (tail_mem hw)) w.2
  pressure := by
    intro s T z hz
    have h := Observation.joint P hz
    apply ((a.Q.contDiff.comp_contDiffOn h).clm_apply h).congr
    exact fun w hw => a.pressure _ (hz.1 _ (tail_mem hw)) w.2
  zero := a.mean
  equation := by
    intro s T z hz t ht strong b i
    obtain ⟨y,hy,he⟩ := first_rate hz ht strong
    have lift (j : Fin d) : ∃ r : ℝ, (r : UnitAddCircle) = b j :=
      QuotientAddGroup.mk_surjective (b j)
    choose r hr using lift
    let x : Periodic.Space d := WithLp.toLp 2 r
    have hx : Periodic.quotientPoint x = b := funext hr
    subst b
    let C : Periodic.Space d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hd := read_deriv hz ht hy (C.comp (a.ell.comp (Translation.op P (coords d x))))
      (fun u => torusVelocity u (Periodic.quotientPoint x) i)
      (fun u hu => congrArg (fun w : Periodic.Space d => w i) (a.velocity u hu x))
    change derivWithin (fun r => torusVelocity (z r) (Periodic.quotientPoint x) i)
      (Ici 0) t = _ at hd
    rw [hd]
    exact f _ (hz.1 _ (tail_mem ht)) y he x i

end MMSMPhysical.LocalNative.PWBridges
end
