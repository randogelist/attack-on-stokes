import MMSMPhysical.CXCore.main
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
LA-BX05. Real transverse Fourier coordinates. The carrier and multiplier
arguments adapt the FourierTrace comparison to the native r5 data. In
particular, no comparison package is imported. On R^d we keep the angular
coordinate and incorporate the inverse volume factor in the measure.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace MMSMPhysical.LocalNative

abbrev Fiber (d : ℕ) := EuclideanSpace ℂ (Fin d)

structure Chart (d : ℕ) (Ω : Type) [MeasurableSpace Ω] [AddCommGroup Ω] where
  μ : Measure Ω
  reflect : ∀ {p : Ω → Prop}, (∀ᵐ z ∂μ, p z) → ∀ᵐ z ∂μ, p (-z)
  k : Ω → Fin d → ℝ
  ρ : Ω → ℝ
  nonneg : ∀ z, 0 ≤ ρ z
  meas : Measurable ρ
  even : ∀ z, ρ (-z) = ρ z

namespace Chart

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω] (M : Chart d Ω)

abbrev Full := Lp (Fiber d) 2 M.μ

/-- Zero radius is excluded in the periodic carrier. In Euclidean
coordinates the extra clause is vacuous almost everywhere. -/
def good (x : M.Full) : Prop :=
  ∀ᵐ z ∂M.μ, (∀ j, x (-z) j = conj (x z j)) ∧
    (∑ j, (M.k z j : ℂ) * x z j) = 0 ∧ (M.ρ z = 0 → x z = 0)

def carrier : Submodule ℝ M.Full where
  carrier := {x | M.good x}
  zero_mem' := by
    have e := Lp.coeFn_zero (E := Fiber d) (p := 2) (μ := M.μ)
    filter_upwards [e, M.reflect e] with z h h'
    rw [h, h']
    simp
  add_mem' {x y} hx hy := by
    have e := Lp.coeFn_add x y
    filter_upwards [hx, hy, e, M.reflect e] with z a b h h'
    rw [h, h']
    refine ⟨fun j => ?_, ?_, fun hz => ?_⟩
    · simp [a.1 j, b.1 j]
    · simp [mul_add, Finset.sum_add_distrib, a.2.1, b.2.1]
    · simp [a.2.2 hz, b.2.2 hz]
  smul_mem' c x hx := by
    have e := Lp.coeFn_smul c x
    filter_upwards [hx, e, M.reflect e] with z a h h'
    rw [h, h']
    refine ⟨fun j => ?_, ?_, fun hz => ?_⟩
    · simp [a.1 j, Complex.real_smul]
    · simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul]
      simp_rw [mul_left_comm (↑(M.k z _) : ℂ) (↑c : ℂ), ← Finset.mul_sum, a.2.1, mul_zero]
    · simp [a.2.2 hz]

theorem closed : IsClosed (M.carrier : Set M.Full) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have ha : ∀ᵐ z ∂M.μ, ∀ n, (∀ j, u (φ n) (-z) j = conj (u (φ n) z j)) ∧
      (∑ j, (M.k z j : ℂ) * u (φ n) z j) = 0 ∧ (M.ρ z = 0 → u (φ n) z = 0) :=
    ae_all_iff.mpr (fun n => hu (φ n))
  filter_upwards [ha, hφ, M.reflect hφ] with z a h h'
  have ci (j : Fin d) : Continuous (fun v : Fiber d => v j) := PiLp.continuous_apply 2 _ j
  refine ⟨fun j => ?_, ?_, fun hz => ?_⟩
  · apply tendsto_nhds_unique ((ci j).continuousAt.tendsto.comp h')
    exact ((Complex.continuous_conj.comp (ci j)).continuousAt.tendsto.comp h).congr
      (fun n => ((a n).1 j).symm)
  · have c : Continuous (fun v : Fiber d => ∑ j, (M.k z j : ℂ) * v j) := by fun_prop
    exact tendsto_nhds_unique (c.continuousAt.tendsto.comp h)
      (tendsto_const_nhds.congr (fun n => (a n).2.1.symm))
  · exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun n => ((a n).2.2 hz).symm))

instance : CompleteSpace M.carrier := M.closed.completeSpace_coe

abbrev X := ↥M.carrier

def window : WindowSpace where
  X := M.X

theorem norm_sq (x : M.Full) : ‖x‖ ^ 2 = ∫ z, ‖x z‖ ^ 2 ∂M.μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem mass (x : M.X) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖x.val z‖ ^ 2) ∂M.μ := by
  change ENNReal.ofReal (‖x.val‖ ^ 2) = _
  rw [M.norm_sq]
  exact ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp x.val).integrable_norm_pow (p := 2) (by decide)) (.of_forall fun _ => sq_nonneg _)

/-- The coordinate is selected only when the prescribed function has
a representative in the closed carrier. Otherwise launch at zero. -/
def encode (f : Ω → Fiber d) : M.X := by
  classical
  exact if h : ∃ x : M.X, x.val =ᵐ[M.μ] f then h.choose else 0

theorem encode_eq (f : Ω → Fiber d) (x : M.X) (hx : x.val =ᵐ[M.μ] f) :
    M.encode f = x := by
  have h : ∃ y : M.X, y.val =ᵐ[M.μ] f := ⟨x, hx⟩
  rw [encode, dif_pos h]
  exact Subtype.ext (Lp.ext (h.choose_spec.trans hx.symm))

theorem encode_bound (f : Ω → Fiber d) :
    ENNReal.ofReal (‖M.encode f‖ ^ 2) ≤ ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂M.μ := by
  by_cases h : ∃ x : M.X, x.val =ᵐ[M.μ] f
  · obtain ⟨x, hx⟩ := h
    rw [M.encode_eq f x hx, M.mass]
    exact le_of_eq (lintegral_congr_ae (hx.mono fun _ hz =>
      congrArg (fun w : Fiber d => ENNReal.ofReal (‖w‖ ^ 2)) hz))
  · rw [encode, dif_neg h]
    simp

structure Symbol where
  g : Ω → ℝ
  mem : MemLp g ∞ M.μ
  even : ∀ z, g (-z) = g z

private def op (g : M.Symbol) : M.Full →L[ℝ] M.Full :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber d)).holderL M.μ ∞ 2 2 (g.mem.toLp g.g)

private theorem op_ae (g : M.Symbol) (x : M.Full) :
    ∀ᵐ z ∂M.μ, M.op g x z = g.g z • x z := by
  have he := (ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber d)).coeFn_holder
    (r := 2) (g.mem.toLp g.g) x
  filter_upwards [he, g.mem.coeFn_toLp] with z h hz
  exact h.trans (by rw [hz]; rfl)

def act (g : M.Symbol) : M.X →L[ℝ] M.X :=
  (M.op g).restrict (fun x hx => by
    have e := M.op_ae g x
    filter_upwards [hx, e, M.reflect e] with z a h h'
    rw [h, h', g.even]
    refine ⟨fun j => ?_, ?_, fun hz => ?_⟩
    · simp [a.1 j, Complex.real_smul]
    · simp only [PiLp.smul_apply, Complex.real_smul]
      simp_rw [mul_left_comm (↑(M.k z _) : ℂ) (↑(g.g z) : ℂ), ← Finset.mul_sum, a.2.1, mul_zero]
    · simp [a.2.2 hz])

theorem act_ae (g : M.Symbol) (x : M.X) :
    ∀ᵐ z ∂M.μ, (M.act g x).val z = g.g z • x.val z := M.op_ae g x.val

theorem scale_bound (x y : M.X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᵐ z ∂M.μ, ‖y.val z‖ ≤ C * ‖x.val z‖) : ‖y‖ ≤ C * ‖x‖ := by
  change ‖y.val‖ ≤ C * ‖x.val‖
  rw [← Real.norm_of_nonneg hc, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h, Lp.coeFn_smul C x.val] with z hz hs
  simpa only [hs, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hz

theorem act_bound (g : M.Symbol) {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖g.g z‖ ≤ C) (x : M.X) :
    ‖M.act g x‖ ≤ C * ‖x‖ := by
  apply M.scale_bound _ _ hc
  filter_upwards [M.act_ae g x] with z hz
  rw [hz, norm_smul]
  exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

theorem act_diff (g f : M.Symbol) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖g.g z - f.g z‖ ≤ C) (x : M.X) :
    ‖M.act g x - M.act f x‖ ≤ C * ‖x‖ := by
  apply M.scale_bound _ _ hc
  filter_upwards [M.act_ae g x, M.act_ae f x,
    Lp.coeFn_sub (M.act g x).val (M.act f x).val] with z hg hf hs
  change ‖((M.act g x).val - (M.act f x).val) z‖ ≤ _
  rw [hs, Pi.sub_apply, hg, hf, ← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

end Chart

def lattice (d : ℕ) : Chart d (Mode d) where
  μ := Measure.count
  reflect h := Measure.ae_count_iff.mpr fun _ => Measure.ae_count_iff.mp h _
  k z j := 2 * Real.pi * z j
  ρ z := 2 * Real.pi * Real.sqrt (latticeSq z : ℝ)
  nonneg _ := by positivity
  meas := measurable_of_countable _
  even z := by simp [latticeSq]

/-- Nonzero ENNReal rescaling preserves null sets. -/
theorem ae_ennreal_smul_iff {α : Type*} [MeasurableSpace α] {c : ℝ≥0∞}
    {p : α → Prop} (hc : c ≠ 0) {μ : Measure α} :
    (∀ᵐ z ∂c • μ, p z) ↔ ∀ᵐ z ∂μ, p z :=
  Measure.ae_ennreal_smul_measure_iff hc

def angular (d : ℕ) : Chart d (Euclidean.Space d) where
  μ := ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume
  reflect := by
    intro p h
    have hp : ENNReal.ofReal (Euclidean.inverseVolumeFactor d) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by unfold Euclidean.inverseVolumeFactor; positivity)).ne'
    rw [ae_ennreal_smul_iff hp] at h ⊢
    exact (Measure.measurePreserving_neg (volume : Measure (Euclidean.Space d))).quasiMeasurePreserving.ae h
  k z j := z j
  ρ z := ‖z‖
  nonneg _ := norm_nonneg _
  meas := measurable_norm
  even := norm_neg

def weighted {d : ℕ} (a : ℝ) (u : Fin d → ℂ) : Fiber d :=
  Real.sqrt a • (WithLp.toLp 2 u : Fiber d)

theorem weighted_sq {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Fin d → ℂ) :
    ‖weighted a u‖ ^ 2 = a * ∑ j, ‖u j‖ ^ 2 := by
  rw [weighted, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt ha, EuclideanSpace.norm_sq_eq]

def periodicCoeff {d : ℕ} (u : Physical.Field d) (z : Mode d) : Fiber d :=
  if z = 0 then 0 else weighted (frequencyWeight z) (Physical.coeff u z)

def periodicLift {d : ℕ} (u : Physical.Field d) : (lattice d).X :=
  (lattice d).encode (periodicCoeff u)

theorem periodicLift_eq {d : ℕ} (u : Physical.Field d) (x : (lattice d).X)
    (hx : ∀ z, x.val z = periodicCoeff u z) : periodicLift u = x :=
  (lattice d).encode_eq _ x (Filter.Eventually.of_forall hx)

theorem periodic_bound {d : ℕ} (u : Physical.Field d) :
    ENNReal.ofReal (‖periodicLift u‖ ^ 2) ≤ Physical.charge u := by
  apply ((lattice d).encode_bound (periodicCoeff u)).trans
  change (∫⁻ z, ENNReal.ofReal (‖periodicCoeff u z‖ ^ 2) ∂Measure.count) ≤ _
  rw [lintegral_count, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  apply le_trans _ (Physical.partial_charge_le u S)
  have he : (∑ z ∈ S, ‖periodicCoeff u z‖ ^ 2) =
      spectralSquare (S.erase 0) (Physical.coeff u) := by
    rw [← Finset.sum_erase (s := S) (a := 0)
      (f := fun z => ‖periodicCoeff u z‖ ^ 2) (by simp [periodicCoeff])]
    unfold spectralSquare
    apply Finset.sum_congr rfl
    intro z hz
    rw [periodicCoeff, if_neg (Finset.mem_erase.mp hz).1, weighted_sq (frequencyWeight_nonneg z),
      Finset.mul_sum]
    simp only [Complex.normSq_eq_norm_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), he]

def angularCoeff {d : ℕ} (u : Euclidean.Field d) (h : Euclidean.FiniteSlice u)
    (z : Euclidean.Space d) : Fiber d :=
  weighted (‖z‖ ^ (d - 1)) (Euclidean.angularFourier u h z)

def angularLift {d : ℕ} (u : Euclidean.Field d) : (angular d).X := by
  classical
  exact if h : Euclidean.FiniteSlice u then (angular d).encode (angularCoeff u h) else 0

theorem angularLift_eq {d : ℕ} (u : Euclidean.Field d) (h : Euclidean.FiniteSlice u)
    (x : (angular d).X) (hx : x.val =ᵐ[volume] angularCoeff u h) : angularLift u = x := by
  rw [angularLift, dif_pos h]
  exact (angular d).encode_eq _ x
    (Measure.ae_smul_measure hx (ENNReal.ofReal (Euclidean.inverseVolumeFactor d)))

theorem angular_bound {d : ℕ} (u : Euclidean.Field d) :
    ENNReal.ofReal (‖angularLift u‖ ^ 2) ≤ Euclidean.fieldCharge u := by
  by_cases h : Euclidean.FiniteSlice u
  · rw [angularLift, dif_pos h, Euclidean.fieldCharge_of_finite u h]
    apply ((angular d).encode_bound (angularCoeff u h)).trans
    change (∫⁻ z, ENNReal.ofReal (‖angularCoeff u h z‖ ^ 2)
      ∂(ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume)) ≤ _
    rw [lintegral_smul_measure, smul_eq_mul]
    unfold Euclidean.spectralCharge Euclidean.spectralMoment
    apply le_of_eq
    congr 1
    apply lintegral_congr
    intro z
    have hp : 0 ≤ ‖z‖ ^ (d - 1) := pow_nonneg (norm_nonneg _) _
    rw [angularCoeff, weighted_sq hp, ENNReal.ofReal_mul hp,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  · rw [angularLift, dif_neg h]
    simp

end MMSMPhysical.LocalNative
end
