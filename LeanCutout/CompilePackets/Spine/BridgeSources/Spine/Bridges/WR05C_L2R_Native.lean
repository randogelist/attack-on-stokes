import Spine.Bridges.StokesBand
import Spine.Bridges.WR05C_L2R
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace AttackOnStokes.Bridges.WR05C_L2R

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology ComplexConjugate

noncomputable section

abbrev Frequency (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Velocity (d : ℕ) := EuclideanSpace ℂ (Fin d)

def eigen {d : ℕ} (ξ : Frequency d) : ℝ := 4 * Real.pi^2 * ‖ξ‖^2

private theorem eigen_cont {d : ℕ} : Continuous (eigen (d:=d)) := by unfold eigen; fun_prop

@[simp] theorem eigen_neg {d : ℕ} (ξ : Frequency d) : eigen (-ξ) = eigen ξ := by simp [eigen]

theorem eigen_nonneg {d : ℕ} (ξ : Frequency d) : 0 ≤ eigen ξ := by unfold eigen; positivity

/-- The order s−1 norm uses Lebesgue frequencies with the Fourier convention exp(2πix·ξ). -/
def weight {d : ℕ} (s : ℝ) (ξ : Frequency d) := ENNReal.ofReal ((1+eigen ξ)^(s-1))

def freqMeasure (d : ℕ) (s : ℝ) : Measure (Frequency d) := volume.withDensity (weight s)

abbrev Field (d : ℕ) (s : ℝ) := Lp (Velocity d) 2 (freqMeasure d s)

private theorem ae_freq {d : ℕ} {s : ℝ} {p : Frequency d → Prop} :
    (∀ᵐ ξ ∂freqMeasure d s, p ξ) ↔ ∀ᵐ ξ, p ξ := by
  have hw : Measurable (weight (d:=d) s) := by
    unfold weight
    exact ENNReal.measurable_ofReal.comp ((measurable_const.add eigen_cont.measurable).pow measurable_const)
  rw [freqMeasure, ae_withDensity_iff hw]
  have hwpos (ξ : Frequency d) : weight s ξ ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith [eigen_nonneg ξ]) _)).ne'
  simp only [hwpos, ne_eq, not_false_eq_true, forall_const]

private theorem ae_reflect {d : ℕ} {s : ℝ} {p : Frequency d → Prop}
    (h : ∀ᵐ ξ ∂freqMeasure d s, p ξ) : ∀ᵐ ξ ∂freqMeasure d s, p (-ξ) := by
  apply ae_freq.mpr
  exact (Measure.measurePreserving_neg (volume : Measure (Frequency d))).quasiMeasurePreserving.ae (ae_freq.mp h)

def realTransverse {d : ℕ} {s : ℝ} (f : Field d s) : Prop :=
  ∀ᵐ ξ ∂freqMeasure d s, (∀ i, f (-ξ) i = conj (f ξ i)) ∧ ∑ i, (ξ i : ℂ) * f ξ i = 0

def supported {d : ℕ} {s : ℝ} (n : ℝ≥0∞) (f : Field d s) : Prop :=
  ∀ᵐ ξ ∂freqMeasure d s, n < ENNReal.ofReal (eigen ξ) → f ξ = 0

def bandSpace (d : ℕ) (s : ℝ) (n : ℝ≥0∞) : Submodule ℝ (Field d s) where
  carrier := {u | realTransverse u ∧ supported n u}
  zero_mem' := by
    have hz := Lp.coeFn_zero (E := Velocity d) (p := 2) (μ := freqMeasure d s)
    constructor
    · filter_upwards [hz, ae_reflect hz] with ξ h hr; rw [h,hr]; simp
    · filter_upwards [hz] with ξ h; rw [h]; simp
  add_mem' {x y} hx hy := by
    have he := Lp.coeFn_add x y
    constructor
    · filter_upwards [hx.1,hy.1,he,ae_reflect he] with ξ xξ yξ h hr
      constructor
      · intro i; rw [h,hr]; simp [xξ.1 i,yξ.1 i]
      · rw [h]; simp [mul_add,Finset.sum_add_distrib,xξ.2,yξ.2]
    · filter_upwards [hx.2,hy.2,he] with ξ xξ yξ h hn; rw [h]; simp [xξ hn,yξ hn]
  smul_mem' c x hx := by
    have he := Lp.coeFn_smul c x
    constructor
    · filter_upwards [hx.1,he,ae_reflect he] with ξ xξ h hr
      constructor
      · intro i; rw [h,hr]; simp [xξ.1 i, Complex.real_smul]
      · rw [h]; simp only [Pi.smul_apply,PiLp.smul_apply,Complex.real_smul]
        simp_rw [mul_left_comm (↑(ξ _) : ℂ) (↑c : ℂ), ← Finset.mul_sum, xξ.2, mul_zero]
    · filter_upwards [hx.2,he] with ξ xξ h hn; rw [h]; simp [xξ hn]

private theorem bandSpace_closed (d : ℕ) (s : ℝ) (n : ℝ≥0∞) : IsClosed (bandSpace d s n : Set (Field d s)) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have good : ∀ᵐ ξ ∂freqMeasure d s, ∀ j, (∀ i, u (φ j) (-ξ) i = conj (u (φ j) ξ i)) ∧
      ∑ i, (ξ i : ℂ) * u (φ j) ξ i = 0 := ae_all_iff.mpr (fun j => (hu (φ j)).1)
  have sup : ∀ᵐ ξ ∂freqMeasure d s, ∀ j, n < ENNReal.ofReal (eigen ξ) → u (φ j) ξ = 0 :=
    ae_all_iff.mpr (fun j => (hu (φ j)).2)
  constructor
  · filter_upwards [good,hφ,ae_reflect hφ] with ξ hg ht hr
    have ci (i : Fin d) : Continuous (fun z : Velocity d => z i) := PiLp.continuous_apply 2 _ i
    constructor
    · intro i; apply tendsto_nhds_unique ((ci i).continuousAt.tendsto.comp hr)
      exact ((Complex.continuous_conj.comp (ci i)).continuousAt.tendsto.comp ht).congr (fun j => (hg j).1 i |>.symm)
    · have hcont : Continuous (fun z : Velocity d => ∑ i, (ξ i : ℂ) * z i) := by fun_prop
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp ht) (tendsto_const_nhds.congr (fun j => (hg j).2.symm))
  · filter_upwards [sup,hφ] with ξ hg ht hn
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun j => (hg j hn).symm))

instance bandComplete (d : ℕ) (s : ℝ) (n : ℝ≥0∞) : CompleteSpace (bandSpace d s n) :=
  (bandSpace_closed d s n).completeSpace_coe

variable {d : ℕ} {s : ℝ}

private def scalarOp (g : Frequency d → ℝ) (hg : MemLp g ∞ (freqMeasure d s)) : Field d s →L[ℝ] Field d s :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Velocity d)).holderL (freqMeasure d s) ∞ 2 2 (hg.toLp g)

private theorem scalarOp_ae (g : Frequency d → ℝ) (hg : MemLp g ∞ (freqMeasure d s)) (x : Field d s) :
    ∀ᵐ ξ ∂freqMeasure d s, scalarOp g hg x ξ = g ξ • x ξ := by
  have he := (ContinuousLinearMap.lsmul ℝ ℝ (E := Velocity d)).coeFn_holder (r := 2) (hg.toLp g) x
  filter_upwards [he,hg.coeFn_toLp] with ξ h hξ
  exact h.trans (by rw [hξ]; rfl)

private theorem scalarOp_real {g : Frequency d → ℝ} (hg : MemLp g ∞ (freqMeasure d s))
    (heven : ∀ ξ, g (-ξ) = g ξ) (x : Field d s) (hx : realTransverse x) :
    realTransverse (scalarOp g hg x) := by
  have he := scalarOp_ae g hg x
  filter_upwards [hx,he,ae_reflect he] with ξ h hξ hr
  constructor
  · intro i; rw [hξ,hr,heven]; simp [h.1 i,Complex.real_smul]
  · rw [hξ]; simp only [PiLp.smul_apply,Complex.real_smul]
    simp_rw [mul_left_comm (↑(ξ _) : ℂ) (↑(g ξ) : ℂ), ← Finset.mul_sum, h.2, mul_zero]

private def symbol (n : ℕ) (ξ : Frequency d) : ℝ := min (eigen ξ) n

private theorem symbol_bdd (n : ℕ) : MemLp (symbol (d:=d) n) ∞ (freqMeasure d s) := by
  apply memLp_top_of_bound ((eigen_cont.min continuous_const).aestronglyMeasurable) n
  exact .of_forall fun ξ => by
    change ‖min (eigen ξ) (n:ℝ)‖ ≤ n
    rw [Real.norm_of_nonneg (le_min (eigen_nonneg ξ) (Nat.cast_nonneg n))]; exact min_le_right _ _

/-- Bounded generator on the genuine closed subspace of Hermitian, transverse,
band-supported Fourier coefficients. -/
def laplacian (n : ℕ) : bandSpace d s n →L[ℝ] bandSpace d s n :=
  (scalarOp (symbol n) (symbol_bdd n)).restrict (fun x hx => by
    constructor
    · exact scalarOp_real _ (by simp [symbol]) x hx.1
    · filter_upwards [hx.2,scalarOp_ae (symbol n) (symbol_bdd n) x] with ξ h he hn
      rw [he,h hn,smul_zero])

theorem laplacian_ae (n : ℕ) (x : bandSpace d s n) :
    ∀ᵐ ξ ∂freqMeasure d s, (laplacian n x).1 ξ = eigen ξ • x.1 ξ := by
  filter_upwards [x.2.2,scalarOp_ae (symbol n) (symbol_bdd n) x.1] with ξ hs h
  change scalarOp (symbol n) (symbol_bdd n) x.1 ξ = _
  rw [h]
  by_cases hn : eigen ξ ≤ n
  · simp [symbol,hn]
  · have e : (n : ℝ≥0∞) < ENNReal.ofReal (eigen ξ) := by
      exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)).mpr (lt_of_not_ge hn)
    rw [hs e,smul_zero,smul_zero]

private theorem laplacian_symm (n : ℕ) (x y : bandSpace d s n) :
    ⟪laplacian n x,y⟫_ℝ = ⟪x,laplacian n y⟫_ℝ := by
  change ⟪(laplacian n x).1,y.1⟫_ℝ = ⟪x.1,(laplacian n y).1⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [laplacian_ae n x,laplacian_ae n y] with ξ hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right]

private theorem laplacian_nonneg (n : ℕ) (x : bandSpace d s n) : 0 ≤ ⟪x,laplacian n x⟫_ℝ := by
  change 0 ≤ ⟪x.1,(laplacian n x).1⟫_ℝ
  rw [L2.inner_def]; apply integral_nonneg_of_ae
  filter_upwards [laplacian_ae n x] with ξ hx
  rw [hx,real_inner_smul_right]; exact mul_nonneg (eigen_nonneg _) real_inner_self_nonneg

private def cutoffSymbol (n : ℕ) (ξ : Frequency d) : ℝ := if eigen ξ ≤ n then 1 else 0

private theorem cutoff_bdd (n : ℕ) : MemLp (cutoffSymbol (d:=d) n) ∞ (freqMeasure d s) := by
  have hm : MeasurableSet {ξ : Frequency d | eigen ξ ≤ n} := measurableSet_le eigen_cont.measurable measurable_const
  have he : Measurable (cutoffSymbol (d:=d) n) := Measurable.ite hm measurable_const measurable_const
  exact memLp_top_of_bound he.aestronglyMeasurable 1 (.of_forall (fun ξ => by unfold cutoffSymbol; split <;> norm_num))

/-- The actual sharp Euclidean frequency projection P_n of a global solenoidal input. -/
def cutoff (n : ℕ) : bandSpace d s ⊤ →L[ℝ] bandSpace d s n :=
  (scalarOp (cutoffSymbol n) (cutoff_bdd n)).restrict (fun x hx => by
    constructor
    · exact scalarOp_real _ (by simp [cutoffSymbol]) x hx.1
    · filter_upwards [scalarOp_ae (cutoffSymbol n) (cutoff_bdd n) x] with ξ he hn
      have hh : ¬ eigen ξ ≤ n := by
        intro h
        have hh := ENNReal.ofReal_le_ofReal h
        exact hn.not_ge (by simpa using hh)
      simp [he,cutoffSymbol,hh])

theorem cutoff_ae (n : ℕ) (x : bandSpace d s ⊤) :
    ∀ᵐ ξ ∂freqMeasure d s, (cutoff n x).1 ξ = if eigen ξ ≤ n then x.1 ξ else 0 := by
  filter_upwards [scalarOp_ae (cutoffSymbol n) (cutoff_bdd n) x.1] with ξ h
  change scalarOp (cutoffSymbol n) (cutoff_bdd n) x.1 ξ = _
  rw [h]; unfold cutoffSymbol; split <;> simp

/-- Identification of the middle Hilbert energy with the physical Fourier weight. -/
theorem energy_fourier (n : ℕ) (x : bandSpace d s n) :
    StokesBand.energy (laplacian n) x =
      ∫ ξ, (1+eigen ξ)*‖x.1 ξ‖^2 ∂freqMeasure d s := by
  change ‖x.1‖^2 + ⟪x.1,(laplacian n x).1⟫_ℝ = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) x.1 x.1) (L2.integrable_inner (𝕜 := ℝ) x.1 _)]
  apply integral_congr_ae; filter_upwards [laplacian_ae n x] with ξ h
  rw [h,real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- The dissipative Hilbert norm has weight m² relative to H^(s−1),
hence is exactly the registered H^(s+1) norm. -/
theorem higher_fourier (n : ℕ) (x : bandSpace d s n) :
    ‖x + laplacian n x‖^2 = ∫ ξ, (1+eigen ξ)^2*‖x.1 ξ‖^2 ∂freqMeasure d s := by
  change ‖x.1 + (laplacian n x).1‖^2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [laplacian_ae n x,Lp.coeFn_add x.1 (laplacian n x).1] with ξ h he
  rw [he]; change ⟪x.1 ξ + (laplacian n x).1 ξ,x.1 ξ + (laplacian n x).1 ξ⟫_ℝ = _
  rw [h,real_inner_self_eq_norm_sq]
  have heq : x.1 ξ + eigen ξ • x.1 ξ = (1 + eigen ξ) • x.1 ξ := by rw [add_smul,one_smul]
  rw [heq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

structure Input (d : ℕ) (s : ℝ) where
  ν : ℝ
  T : ℝ
  data : bandSpace d s ⊤
  force : ℝ → bandSpace d s ⊤
  forceLp : MemLp force 2 (volume.restrict (Icc 0 T))

variable (P : Input d s)

def bandForce (n : ℕ) (t : ℝ) := cutoff n (P.force t)

def solution (n : ℕ) : ℝ → bandSpace d s n :=
  StokesBand.path ((-P.ν) • laplacian n) (cutoff n P.data) (bandForce P n)

def velocity (n : ℕ) (r : ℝ) := bandForce P n r - P.ν • laplacian n (solution P n r)

private theorem data_and_ode (n : ℕ) (hT : 0 ≤ P.T) :
    solution P n 0 = cutoff n P.data ∧ AbsolutelyContinuousOnInterval (solution P n) 0 P.T ∧
      ∀ᵐ r, r ∈ Icc 0 P.T → HasDerivAt (solution P n) (velocity P n r) r := by
  have hf : MemLp (bandForce P n) 2 (volume.restrict (Icc 0 P.T)) := (cutoff n).comp_memLp' P.forceLp
  obtain ⟨h0,ha,hd⟩ := StokesBand.band_ode hT ((-P.ν) • laplacian n) (cutoff n P.data) hf
  refine ⟨h0,ha,?_⟩
  filter_upwards [hd] with r hdr hr
  simpa only [solution, velocity,smul_apply, neg_smul,sub_eq_add_neg] using hdr hr

def physicalContext (n : ℕ) : Context (∀ j : ℕ, ℝ → bandSpace d s j) where
  nu := P.ν
  horizon := P.T
  bandODE j z := z j 0 = cutoff j P.data ∧ AbsolutelyContinuousOnInterval (z j) 0 P.T ∧
    ∀ᵐ r, r ∈ Icc 0 P.T → HasDerivAt (z j) (bandForce P j r - P.ν • laplacian j (z j r)) r
  budget t := StokesBand.energy (laplacian n) (cutoff n P.data) +
    (∫ r in 0..t, ‖bandForce P n r‖^2) / P.ν
  energy t := StokesBand.energy (laplacian n) (solution P n t)
  derivativeSq t := ∫ r in 0..t, ‖velocity P n r‖^2
  laplaceSq t := ∫ r in 0..t, ‖laplacian n (solution P n r)‖^2
  dissipation t := ∫ r in 0..t, ‖solution P n r + laplacian n (solution P n r)‖^2

private theorem on_subinterval (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    AbsolutelyContinuousOnInterval (solution P n) 0 t ∧
    (∀ᵐ r, r ∈ Icc 0 t → HasDerivAt (solution P n) (velocity P n r) r) ∧
    MemLp (velocity P n) 2 (volume.restrict (Icc 0 t)) := by
  have hT := ht.1.trans ht.2
  obtain ⟨_,ha,hd⟩ := data_and_ode P n hT
  have hac := ha.mono (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT).symm ▸ ht))
  refine ⟨hac, ?_, ?_⟩
  · filter_upwards [hd] with r hr h; exact hr ⟨h.1,h.2.trans ht.2⟩
  · have hc : ContinuousOn (fun r => laplacian n (solution P n r)) (Icc 0 t) :=
      (laplacian n).continuous.comp_continuousOn ((uIcc_of_le ht.1) ▸ hac.continuousOn)
    have hm : MemLp (fun r => laplacian n (solution P n r)) 2 (volume.restrict (Icc 0 t)) :=
      (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Icc)).mpr
        ((hc.norm.pow 2).integrableOn_compact isCompact_Icc)
    exact ((cutoff n).comp_memLp' (P.forceLp.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))).sub (hm.const_smul P.ν)

/-- Exact equality including the endpoint increment of the unshifted
Laplacian quadratic form. -/
theorem unshifted_balance (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    (∫ r in 0..t, ‖bandForce P n r‖^2) = (∫ r in 0..t, ‖velocity P n r‖^2) +
      P.ν^2 * (∫ r in 0..t, ‖laplacian n (solution P n r)‖^2) +
      P.ν * (⟪solution P n t,laplacian n (solution P n t)⟫_ℝ - ⟪cutoff n P.data,laplacian n (cutoff n P.data)⟫_ℝ) := by
  obtain ⟨ha,hd,hv⟩ := on_subinterval P n ht
  have he := StokesBand.square_balance (ν := P.ν) ht.1 (laplacian n) (laplacian_symm n) ha hd hv
  simpa only [velocity,sub_add_cancel,(data_and_ode P n (ht.1.trans ht.2)).1] using he

theorem finite_band_conclusion (n : ℕ) (hν : 0 < P.ν) (hT : 0 ≤ P.T) :
    conclusion (physicalContext P n) := by
  refine ⟨fun j => ⟨solution P, data_and_ode P j hT⟩, ?_, ?_⟩
  · intro t ht
    have he := unshifted_balance P n ht
    change (∫ r in 0..t, ‖velocity P n r‖^2)/P.ν + P.ν*(∫ r in 0..t, ‖laplacian n (solution P n r)‖^2) ≤
      StokesBand.energy (laplacian n) (cutoff n P.data) + (∫ r in 0..t, ‖bandForce P n r‖^2)/P.ν
    rw [he]; unfold StokesBand.energy; field_simp
    nlinarith [laplacian_nonneg n (solution P n t), sq_nonneg ‖cutoff n P.data‖]
  · intro t ht
    obtain ⟨ha,hd,hv⟩ := on_subinterval P n ht
    have lo := StokesBand.energy_bound ht.1 hν (laplacian n) (laplacian_symm n) (laplacian_nonneg n) ha hd hv
    have hi := StokesBand.integrated_bound ht.1 hν (laplacian n) (laplacian_symm n) (laplacian_nonneg n) ha hd hv
    simpa only [physicalContext,velocity,sub_add_cancel,(data_and_ode P n hT).1] using And.intro lo hi

#print axioms finite_band_conclusion
#print axioms energy_fourier
#print axioms higher_fourier
#print axioms unshifted_balance

end
end AttackOnStokes.Bridges.WR05C_L2R

