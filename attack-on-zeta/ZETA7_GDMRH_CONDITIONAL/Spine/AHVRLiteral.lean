import Mathlib
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import LanglandsAssembly.AHVRPNTSharpCutoffClosure

/-!
Literal input extraction from AHVR-4330-v6, source:
LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/
  AHVRDiagonal.lean (through resolventGram),
  AHVRSelfAdjoint.lean (through maximalMultiplication),
  AHVRCharacter.lean (completion, point, amplitude),
  AHVRBuild.lean (all seven CharacterWitness fields and the input Prop).
The original names and types are retained; only the principal xi reference
is redirected to the definitionally identical SharpCutoff formula.
Forward construction and the historical global RH assumptions are NOT
imported. No inhabitant of ArithmeticHilbertVectorResolvent is declared.
-/

namespace AHVR

open Set Filter
open scoped ENNReal Topology

noncomputable def resolventWeight (x τ a : ℝ) : ℝ :=
  1 / ((x - τ) ^ 2 + a ^ 2)

theorem resolventWeight_pos (x τ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < resolventWeight x τ a := by
  unfold resolventWeight
  positivity

/-- Decay at the reference point implies summability at every shifted point. -/
theorem resolventWeight_summable {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : Summable fun i => resolventWeight (γ i) τ a := by
  let C : ℝ := 2 + (1 + 2 * τ ^ 2) / a ^ 2
  have ha2 : 0 < a ^ 2 := by positivity
  have hc : 2 ≤ C := by
    have h : 0 ≤ (1 + 2 * τ ^ 2) / a ^ 2 := by positivity
    dsimp [C]
    linarith
  have hca : 1 + 2 * τ ^ 2 ≤ C * a ^ 2 := by
    dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ ha2.ne']
    linarith
  refine Summable.of_nonneg_of_le (fun i => (resolventWeight_pos (γ i) τ ha).le)
    (fun i => ?_) (hγ.mul_left C)
  have hden : 1 + (γ i) ^ 2 ≤ C * ((γ i - τ) ^ 2 + a ^ 2) := calc
    1 + (γ i) ^ 2 ≤ 2 * (γ i - τ) ^ 2 + (1 + 2 * τ ^ 2) := by
      nlinarith [sq_nonneg (γ i - 2 * τ)]
    _ ≤ C * (γ i - τ) ^ 2 + C * a ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hca
    _ = _ := (mul_add _ _ _).symm
  calc
    resolventWeight (γ i) τ a ≤ C / (1 + (γ i) ^ 2) := by
      unfold resolventWeight
      apply (div_le_div_iff₀ (show 0 < (γ i - τ) ^ 2 + a ^ 2 by positivity)
        (show 0 < 1 + (γ i) ^ 2 by positivity)).2
      simpa only [one_mul] using hden
    _ = C * (1 / (1 + (γ i) ^ 2)) := div_eq_mul_one_div _ _

noncomputable def diagonalFactor (x τ a : ℝ) : ℝ :=
  ((x - τ) ^ 2 + a ^ 2) / ((x - τ) ^ 2 + 1)

theorem diagonalFactor_pos (x τ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < diagonalFactor x τ a := by
  unfold diagonalFactor
  positivity

theorem diagonalFactor_eq (x τ a : ℝ) :
    diagonalFactor x τ a = 1 + (a ^ 2 - 1) * resolventWeight x τ 1 := by
  have h : (x - τ) ^ 2 + 1 ≠ 0 := by positivity
  simp only [diagonalFactor, resolventWeight, one_pow]
  field_simp [h] <;> ring

noncomputable def diagonalProduct {ι : Type*} (γ : ι → ℝ) (τ a : ℝ) : ℝ :=
  ∏' i, diagonalFactor (γ i) τ a

theorem diagonalLog_summable {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ a : ℝ) :
    Summable fun i => Real.log (diagonalFactor (γ i) τ a) := by
  simpa only [diagonalFactor_eq] using
    Real.summable_log_one_add_of_summable
      ((resolventWeight_summable hγ τ zero_lt_one).mul_left (a ^ 2 - 1))

theorem diagonalProduct_eq_exp {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    diagonalProduct γ τ a = Real.exp (∑' i, Real.log (diagonalFactor (γ i) τ a)) :=
  (Real.rexp_tsum_eq_tprod (fun i => diagonalFactor_pos (γ i) τ ha)
    (diagonalLog_summable hγ τ a)).symm

theorem diagonalFactor_hasProd {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    HasProd (fun i => diagonalFactor (γ i) τ a) (diagonalProduct γ τ a) := by
  rw [diagonalProduct_eq_exp hγ τ ha]
  exact Real.hasProd_of_hasSum_log (fun i => diagonalFactor_pos (γ i) τ ha)
    (diagonalLog_summable hγ τ a).hasSum

theorem diagonalProduct_pos {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : 0 < diagonalProduct γ τ a := by
  rw [diagonalProduct_eq_exp hγ τ ha]
  exact Real.exp_pos _

theorem diagonalProduct_one {ι : Type*} (γ : ι → ℝ) (τ : ℝ) :
    diagonalProduct γ τ 1 = 1 := by
  simp [diagonalProduct, diagonalFactor_eq]

/-- The trace of the positive diagonal kernel, expressed as its convergent
sum of eigenvalues whenever the reference inverse-square sum converges. -/
noncomputable def resolventTrace {ι : Type*} (γ : ι → ℝ) (τ a : ℝ) : ℝ :=
  ∑' i, resolventWeight (γ i) τ a

private theorem hasDerivAt_log_factor (x τ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => Real.log (diagonalFactor x τ t))
      (2 * y * resolventWeight x τ y) y := by
  have hd : HasDerivAt (fun t : ℝ => (x - τ) ^ 2 + t ^ 2) (2 * y) y := by
    have h := ((hasDerivAt_id y).fun_pow 2).const_add ((x - τ) ^ 2)
    simpa using h
  have hden : (x - τ) ^ 2 + 1 ≠ 0 := by positivity
  have hnum : (x - τ) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h := (hd.div_const ((x - τ) ^ 2 + 1)).log (diagonalFactor_pos x τ hy).ne'
  have hval : 2 * y * resolventWeight x τ y =
      (2 * y / ((x - τ) ^ 2 + 1)) / diagonalFactor x τ y := by
    unfold resolventWeight diagonalFactor
    field_simp [hden, hnum] <;> ring
  rw [hval]
  exact h

/-- The normalized diagonal product satisfies the resolvent-trace ODE on
the positive real axis. Local uniform domination justifies differentiation. -/
theorem diagonalProduct_hasDerivAt {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : HasDerivAt (diagonalProduct γ τ)
      (diagonalProduct γ τ a * (2 * a * resolventTrace γ τ a)) a := by
  have hh : 0 < a / 2 := by linarith
  have haI : a ∈ Set.Ioo (a / 2) (2 * a) := ⟨by linarith, by linarith⟩
  have hb i (y : ℝ) (hy : y ∈ Set.Ioo (a / 2) (2 * a)) :
      ‖2 * y * resolventWeight (γ i) τ y‖ ≤ 4 * a * resolventWeight (γ i) τ (a / 2) := by
    have hy0 := hh.trans hy.1
    have hw : resolventWeight (γ i) τ y ≤ resolventWeight (γ i) τ (a / 2) :=
      one_div_le_one_div_of_le (show 0 < (γ i - τ) ^ 2 + (a / 2) ^ 2 by positivity)
        (add_le_add (le_refl _) ((sq_le_sq₀ hh.le hy0.le).2 hy.1.le))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (show 0 ≤ 2 * y by positivity)
      (resolventWeight_pos (γ i) τ hy0).le)]
    exact mul_le_mul (by linarith [hy.2]) hw (resolventWeight_pos (γ i) τ hy0).le
      (by positivity)
  have hs := hasDerivAt_tsum_of_isPreconnected
    (g := fun i y => Real.log (diagonalFactor (γ i) τ y))
    (g' := fun i y => 2 * y * resolventWeight (γ i) τ y)
    ((resolventWeight_summable hγ τ hh).mul_left (4 * a))
    isOpen_Ioo isPreconnected_Ioo
    (fun i y hy => hasDerivAt_log_factor (γ i) τ (hh.trans hy.1)) hb
    haI (diagonalLog_summable hγ τ a) haI
  have hd := hs.exp
  rw [tsum_mul_left, ← diagonalProduct_eq_exp hγ τ ha] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with t ht
  exact diagonalProduct_eq_exp hγ τ ht

/-- Complex Hilbert space of square summable families of zero occurrences. -/
noncomputable abbrev OccurrenceSpace (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- The coordinate resolvent of the real diagonal at the non-real parameter
`τ + a I`. -/
noncomputable def resolventEntry (x τ a : ℝ) : ℂ :=
  (⟨x - τ, -a⟩ : ℂ)⁻¹

theorem norm_resolventEntry_sq (x τ a : ℝ) :
    ‖resolventEntry x τ a‖ ^ 2 = resolventWeight x τ a := by
  rw [resolventEntry, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [resolventWeight, one_div, pow_two]

theorem norm_resolventEntry_le (x τ : ℝ) {a : ℝ} (ha : 0 < a) :
    ‖resolventEntry x τ a‖ ≤ 1 / a := by
  apply (sq_le_sq₀ (norm_nonneg (resolventEntry x τ a)) (show 0 ≤ 1 / a by positivity)).mp
  rw [norm_resolventEntry_sq, div_pow, one_pow]
  exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (by nlinarith [sq_nonneg (x - τ)])

private noncomputable def diagonalLinear {ι : Type*} (c : ι → ℂ) (M : ℝ)
    (hc : ∀ i, ‖c i‖ ≤ M) : OccurrenceSpace ι →ₗ[ℂ] OccurrenceSpace ι where
  toFun v := ⟨fun i => c i * v i,
    ((lp.memℓp v).norm.const_mul M).mono fun i => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)⟩
  map_add' v w := by
    apply lp.ext
    funext i
    exact mul_add _ _ _
  map_smul' z v := by
    apply lp.ext
    funext i
    change c i * (z * v i) = z * (c i * v i)
    ring

/-- The actual bounded resolvent multiplier on occurrence-indexed complex ℓ². -/
noncomputable def diagonalResolvent {ι : Type*} (γ : ι → ℝ) (τ : ℝ) {a : ℝ}
    (ha : 0 < a) : OccurrenceSpace ι →L[ℂ] OccurrenceSpace ι := by
  let c := fun i => resolventEntry (γ i) τ a
  let R := diagonalLinear c (1 / a) (fun i => norm_resolventEntry_le (γ i) τ ha)
  apply R.mkContinuous (1 / a)
  intro v
  calc
    ‖R v‖ ≤ ‖(1 / a : ℝ) • v‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      change ‖c i * v i‖ ≤ ‖(1 / a : ℝ) • v i‖
      rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / a)]
      exact mul_le_mul_of_nonneg_right (norm_resolventEntry_le (γ i) τ ha) (norm_nonneg _)
    _ = (1 / a) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / a)]

theorem diagonalResolvent_apply {ι : Type*} (γ : ι → ℝ) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) (v : OccurrenceSpace ι) (i : ι) :
    diagonalResolvent γ τ ha v i = resolventEntry (γ i) τ a * v i := rfl

/-- Each column of the bounded operator is the corresponding scalar
resolvent times its unit coordinate vector. -/
theorem diagonalResolvent_single {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) (i : ι) :
    diagonalResolvent γ τ ha (lp.single 2 i 1) =
      lp.single 2 i (resolventEntry (γ i) τ a) := by
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j
    rw [diagonalResolvent_apply, lp.single_apply_self, lp.single_apply_self, mul_one]
  · rw [diagonalResolvent_apply, lp.single_apply_ne _ _ _ hj,
      lp.single_apply_ne _ _ _ hj, mul_zero]

/-- The sum of squared column norms of the Hilbert resolvent equals the
resolvent trace. This exhibits Hilbert–Schmidt summability on its canonical
basis and gives the diagonal trace of its Gram operator. -/
theorem diagonalResolvent_columns_hasSum {ι : Type*} [DecidableEq ι] {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    HasSum (fun i => ‖diagonalResolvent γ τ ha (lp.single 2 i 1)‖ ^ 2)
      (resolventTrace γ τ a) := by
  simpa only [resolventTrace, diagonalResolvent_single,
    lp.norm_single (show 0 < (2 : ℝ≥0∞) by norm_num), norm_resolventEntry_sq]
    using (resolventWeight_summable hγ τ ha).hasSum

/-- The positive Gram operator of the shifted Hilbert-space resolvent. -/
noncomputable def resolventGram {ι : Type*} (γ : ι → ℝ) (τ : ℝ) {a : ℝ}
    (ha : 0 < a) : OccurrenceSpace ι →L[ℂ] OccurrenceSpace ι :=
  (ContinuousLinearMap.adjoint (diagonalResolvent γ τ ha)).comp (diagonalResolvent γ τ ha)

end AHVR

noncomputable section
namespace AHVR

variable {ι : Type*}

private def coordinateMultiplication (γ : ι → ℝ) :
    OccurrenceSpace ι →ₗ[ℂ] PreLp (fun _ : ι => ℂ) where
  toFun x i := (γ i : ℂ) * x i
  map_add' x y := by
    funext i
    exact mul_add _ _ _
  map_smul' c x := by
    funext i
    change (γ i : ℂ) * (c * x i) = c * ((γ i : ℂ) * x i)
    ring

/-- The maximal multiplication domain consists of vectors whose weighted
coordinates are again square-summable. -/
def multiplicationDomain (γ : ι → ℝ) : Submodule ℂ (OccurrenceSpace ι) :=
  (lpSubmodule ℂ (fun _ : ι => ℂ) 2).comap (coordinateMultiplication γ)

theorem mem_multiplicationDomain (γ : ι → ℝ) (x : OccurrenceSpace ι) :
    x ∈ multiplicationDomain γ ↔ Memℓp (fun i => (γ i : ℂ) * x i) 2 := Iff.rfl

theorem mem_multiplicationDomain_of_coordinates (γ : ι → ℝ)
    (x w : OccurrenceSpace ι) (hw : ∀ i, w i = (γ i : ℂ) * x i) :
    x ∈ multiplicationDomain γ := by
  rw [mem_multiplicationDomain, ← funext hw]
  exact lp.memℓp (E := fun _ : ι => ℂ) (p := 2) w

def maximalMultiplication (γ : ι → ℝ) : OccurrenceSpace ι →ₗ.[ℂ] OccurrenceSpace ι where
  domain := multiplicationDomain γ
  toFun := {
    toFun := fun x => ⟨fun i => (γ i : ℂ) * x.val i, x.property⟩
    map_add' := fun x y => lp.ext <| funext fun i => mul_add _ _ _
    map_smul' := fun c x => by
      apply lp.ext
      funext i
      change (γ i : ℂ) * (c * x.val i) = c * ((γ i : ℂ) * x.val i)
      ring }

end AHVR

noncomputable section

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

/-- Normalization intended for primitive characters. -/
def completion (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then LanglandsAssembly.AHVRPNTSharpCutoff.entireRiemannXi s
    else (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

def point (τ a : ℝ) : ℂ := ⟨1 / 2 + a, τ⟩

def amplitude (χ : DirichletCharacter ℂ N) (τ a : ℝ) : ℝ :=
  Complex.normSq (completion χ (point τ a)) /
    Complex.normSq (completion χ (point τ 1))

theorem completion_differentiable (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (completion χ) := by
  classical
  by_cases hχ : χ = 1
  · have hbranch : completion χ = LanglandsAssembly.AHVRPNTSharpCutoff.entireRiemannXi := by
      funext s
      simp only [completion, if_pos hχ]
    rw [hbranch]
    exact LanglandsAssembly.AHVRPNTSharpCutoff.entireRiemannXi_differentiable
  · have hbranch : completion χ =
        fun s : ℂ => (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s := by
      funext s
      simp only [completion, if_neg hχ]
    have hpow : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ (z / 2)) :=
      (differentiable_id.div_const (2 : ℂ)).const_cpow (.inl (NeZero.ne (N : ℂ)))
    rw [hbranch]
    exact hpow.mul (DirichletCharacter.differentiable_completedLFunction hχ)


theorem completion_eq_sharp (χ : DirichletCharacter ℂ N) :
    completion χ = LanglandsAssembly.AHVRPNTSharpCutoff.completion χ := by
  classical
  funext s
  by_cases hχ : χ = 1 <;>
    simp only [completion, LanglandsAssembly.AHVRPNTSharpCutoff.completion,
      hχ, if_true, if_false]

end AHVR.Character

namespace AHVR

open scoped Classical

variable {N : ℕ} [NeZero N]

/-- One self-adjoint diagonal realization for the entire arithmetic amplitude of χ.
The reference trace uses the canonical orthonormal basis of the occurrence space.
Its two-sided resolvent is identified in `shiftedMultiplication_resolvent` and
`resolvent_shiftedMultiplication`. -/
structure CharacterWitness (χ : DirichletCharacter ℂ N) (ι : Type) (γ : ι → ℝ) : Prop where
  selfAdjoint : IsSelfAdjoint (maximalMultiplication γ)
  referenceSummable : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)
  referenceCoordinates : ∀ (v : OccurrenceSpace ι) (i : ι),
    resolventGram γ 0 zero_lt_one v i = (((1 : ℝ) / (1 + (γ i) ^ 2)) : ℂ) * v i
  referenceTrace : HasSum (fun i => RCLike.re (inner ℂ
    (lp.single 2 i 1 : OccurrenceSpace ι)
    (resolventGram γ 0 zero_lt_one (lp.single 2 i 1)))) (resolventTrace γ 0 1)
  normalized : ∀ τ, Character.amplitude χ τ 1 = 1
  determinant : ∀ τ a, 0 < a → Character.amplitude χ τ a = diagonalProduct γ τ a
  ode : ∀ τ a (ha : 0 < a), HasDerivAt (Character.amplitude χ τ)
    (2 * a * (∑' i, ‖diagonalResolvent γ τ ha (lp.single 2 i 1)‖ ^ 2) *
      Character.amplitude χ τ a) a

/-- A single Hilbert space and a single self-adjoint multiplication operator per
primitive character suffice for every vertical translate and positive width. -/
def ArithmeticHilbertVectorResolvent : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∃ (ι : Type) (γ : ι → ℝ), CharacterWitness χ ι γ

end AHVR

