import Spine.Bridges.SpectralTrace
import Spine.Bridges.WR05C_L5_TRACE
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace AttackOnStokes.Bridges.FourierTrace

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology ComplexConjugate

noncomputable section

abbrev Velocity (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Frequency realization of the physical scale. The positive weight controls
both neighboring inclusions in unweighted Hilbert coordinates. -/
structure Model (d : ℕ) (α : Type*) [MeasurableSpace α] where
  μ : Measure α
  reflect : α → α
  reflect_ae : ∀ {p : α → Prop}, (∀ᵐ ξ ∂μ, p ξ) → ∀ᵐ ξ ∂μ, p (reflect ξ)
  coord : α → Fin d → ℝ
  m : α → ℝ
  meas : Measurable m
  one_le : ∀ ξ, 1 ≤ m ξ
  even : ∀ ξ, m (reflect ξ) = m ξ

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

abbrev Field := Lp (Velocity d) 2 M.μ

def admissible (f : Field M) : Prop :=
  ∀ᵐ ξ ∂M.μ, (∀ i, f (M.reflect ξ) i = conj (f ξ i)) ∧ ∑ i, (M.coord ξ i : ℂ) * f ξ i = 0

def solenoidal : Submodule ℝ (Field M) where
  carrier := {u | admissible M u}
  zero_mem' := by
    have hz := Lp.coeFn_zero (E := Velocity d) (p := 2) (μ := M.μ)
    filter_upwards [hz,M.reflect_ae hz] with ξ h hr; rw [h,hr]; simp
  add_mem' {x y} hx hy := by
    have he := Lp.coeFn_add x y
    filter_upwards [hx,hy,he,M.reflect_ae he] with ξ xξ yξ h hr
    constructor
    · intro i; rw [h,hr]; simp [xξ.1 i,yξ.1 i]
    · rw [h]; simp [mul_add,Finset.sum_add_distrib,xξ.2,yξ.2]
  smul_mem' c x hx := by
    have he := Lp.coeFn_smul c x
    filter_upwards [hx,he,M.reflect_ae he] with ξ xξ h hr
    constructor
    · intro i; rw [h,hr]; simp [xξ.1 i,Complex.real_smul]
    · rw [h]; simp only [Pi.smul_apply,PiLp.smul_apply,Complex.real_smul]
      simp_rw [mul_left_comm (↑(M.coord ξ _) : ℂ) (↑c : ℂ), ← Finset.mul_sum, xξ.2, mul_zero]

theorem closed : IsClosed (solenoidal M : Set (Field M)) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have good : ∀ᵐ ξ ∂M.μ, ∀ j, (∀ i, u (φ j) (M.reflect ξ) i = conj (u (φ j) ξ i)) ∧
      ∑ i, (M.coord ξ i : ℂ) * u (φ j) ξ i = 0 := ae_all_iff.mpr (fun j => hu (φ j))
  filter_upwards [good,hφ,M.reflect_ae hφ] with ξ hg ht hr
  have ci (i : Fin d) : Continuous (fun z : Velocity d => z i) := PiLp.continuous_apply 2 _ i
  constructor
  · intro i; apply tendsto_nhds_unique ((ci i).continuousAt.tendsto.comp hr)
    exact ((Complex.continuous_conj.comp (ci i)).continuousAt.tendsto.comp ht).congr (fun j => (hg j).1 i |>.symm)
  · have hcont : Continuous (fun z : Velocity d => ∑ i, (M.coord ξ i : ℂ) * z i) := by fun_prop
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp ht) (tendsto_const_nhds.congr (fun j => (hg j).2.symm))

instance : CompleteSpace (solenoidal M) := (closed M).completeSpace_coe

/-- Bounded measurable even multipliers act on the real solenoidal Hilbert space. -/
structure Symbol where
  g : α → ℝ
  mem : MemLp g ∞ M.μ
  even : ∀ ξ, g (M.reflect ξ) = g ξ

private def scalarOp (g : Symbol M) : Field M →L[ℝ] Field M :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Velocity d)).holderL M.μ ∞ 2 2 (g.mem.toLp g.g)

private theorem scalarOp_ae (g : Symbol M) (x : Field M) :
    ∀ᵐ ξ ∂M.μ, scalarOp M g x ξ = g.g ξ • x ξ := by
  have he := (ContinuousLinearMap.lsmul ℝ ℝ (E := Velocity d)).coeFn_holder (r := 2) (g.mem.toLp g.g) x
  filter_upwards [he,g.mem.coeFn_toLp] with ξ h hξ
  exact h.trans (by rw [hξ]; rfl)

def multiplier (g : Symbol M) : solenoidal M →L[ℝ] solenoidal M := (scalarOp M g).restrict (fun x hx => by
  have he := scalarOp_ae M g x
  filter_upwards [hx,he,M.reflect_ae he] with ξ h hξ hr
  constructor
  · intro i; rw [hξ,hr,g.even]; simp [h.1 i,Complex.real_smul]
  · rw [hξ]; simp only [PiLp.smul_apply,Complex.real_smul]
    simp_rw [mul_left_comm (↑(M.coord ξ _) : ℂ) (↑(g.g ξ) : ℂ), ← Finset.mul_sum, h.2, mul_zero])

theorem multiplier_ae (g : Symbol M) (x : solenoidal M) :
    ∀ᵐ ξ ∂M.μ, (multiplier M g x).1 ξ = g.g ξ • x.1 ξ := scalarOp_ae M g x.1

def lower : Symbol M where
  g ξ := (Real.sqrt (M.m ξ))⁻¹
  mem := memLp_top_of_bound M.meas.sqrt.inv.aestronglyMeasurable 1 (.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (M.one_le ξ)))
  even ξ := by rw [M.even]

def cut (n : ℕ) : Symbol M where
  g ξ := if M.m ξ ≤ n then 1 else 0
  mem := memLp_top_of_bound ((Measurable.ite (measurableSet_le M.meas measurable_const)
    measurable_const measurable_const).aestronglyMeasurable) 1 (.of_forall fun ξ => by split <;> norm_num)
  even ξ := by rw [M.even]

def raise (n : ℕ) : Symbol M where
  g ξ := if M.m ξ ≤ n then Real.sqrt (M.m ξ) else 0
  mem := memLp_top_of_bound ((Measurable.ite (measurableSet_le M.meas measurable_const)
    M.meas.sqrt measurable_const).aestronglyMeasurable) (Real.sqrt n) (.of_forall fun ξ => by
      split
      · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; gcongr
      · simp)
  even ξ := by rw [M.even]

private theorem factor (n : ℕ) (x : solenoidal M) :
    multiplier M (raise M n) (multiplier M (lower M) x) = multiplier M (cut M n) x := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (raise M n) (multiplier M (lower M) x),multiplier_ae M (lower M) x,
    multiplier_ae M (cut M n) x] with ξ h h' hc
  rw [h,h',hc,smul_smul]
  have hpos := Real.sqrt_pos.mpr (zero_lt_one.trans_le (M.one_le ξ))
  by_cases hn : M.m ξ ≤ n <;> simp [raise, lower,cut,hn,hpos.ne']

private theorem square_norm (x : Field M) : ‖x‖^2 = ∫ ξ, ‖x ξ‖^2 ∂M.μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

private theorem contraction (n : ℕ) (x : solenoidal M) : ‖multiplier M (cut M n) x‖ ≤ ‖x‖ := by
  let y := (multiplier M (cut M n) x).1
  change ‖y‖ ≤ ‖x.1‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [square_norm,square_norm]
  apply integral_mono_ae ((Lp.memLp y).integrable_norm_pow (p:=2) (by decide)) ((Lp.memLp x.1).integrable_norm_pow (p:=2) (by decide))
  filter_upwards [multiplier_ae M (cut M n) x] with ξ h
  change ‖(multiplier M (cut M n) x).1 ξ‖^2 ≤ _
  rw [h]; by_cases hm : M.m ξ ≤ n <;> simp [cut,hm]

private theorem strong (x : solenoidal M) : Tendsto (fun n => multiplier M (cut M n) x) atTop (𝓝 x) := by
  let err (n : ℕ) (ξ : α) := if M.m ξ ≤ n then 0 else ‖x.1 ξ‖^2
  have h (n : ℕ) : ‖multiplier M (cut M n) x - x‖^2 = ∫ ξ, err n ξ ∂M.μ := by
    change ‖(multiplier M (cut M n) x).1 - x.1‖^2 = _
    rw [square_norm]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (multiplier M (cut M n) x).1 x.1,multiplier_ae M (cut M n) x] with ξ he hc
    rw [he]; change ‖(multiplier M (cut M n) x).1 ξ - x.1 ξ‖^2 = _
    rw [hc]; by_cases hm : M.m ξ ≤ n <;> simp [cut,err,hm]
  have hconv := tendsto_integral_of_dominated_convergence (μ:=M.μ) (F:=err) (f:=fun _ => 0) (fun ξ => ‖x.1 ξ‖^2)
    (fun n => (StronglyMeasurable.ite (measurableSet_le M.meas measurable_const) stronglyMeasurable_const ((Lp.stronglyMeasurable x.1).norm.pow 2)).aestronglyMeasurable) ((Lp.memLp x.1).integrable_norm_pow (p:=2) (by decide))
    (fun n => .of_forall fun ξ => by dsimp [err]; split <;> simp)
    (.of_forall fun ξ => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈M.m ξ⌉₊] with n hn
      simp [err,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn)])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  simpa only [integral_zero,Real.sqrt_zero,← h,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using he

private theorem raise_eq (n : ℕ) (ξ : α) : (raise M n).g ξ = (cut M n).g ξ * Real.sqrt (M.m ξ) := by
  by_cases hn : M.m ξ ≤ n <;> simp [raise,cut,hn]

private theorem pairing (n : ℕ) (x y : solenoidal M) :
    ⟪multiplier M (raise M n) x,multiplier M (cut M n) (multiplier M (lower M) y)⟫_ℝ =
      ⟪multiplier M (cut M n) x,multiplier M (cut M n) y⟫_ℝ := by
  change ⟪(multiplier M (raise M n) x).1,(multiplier M (cut M n) (multiplier M (lower M) y)).1⟫_ℝ =
    ⟪(multiplier M (cut M n) x).1,(multiplier M (cut M n) y).1⟫_ℝ
  rw [L2.inner_def,L2.inner_def]; apply integral_congr_ae
  filter_upwards [multiplier_ae M (raise M n) x,multiplier_ae M (cut M n) (multiplier M (lower M) y),
    multiplier_ae M (lower M) y,multiplier_ae M (cut M n) x,multiplier_ae M (cut M n) y] with ξ hx hY hy hnx hny
  rw [hx,hY,hy,hnx,hny,smul_smul,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,raise_eq]
  dsimp only [lower]
  field_simp [(Real.sqrt_pos.mpr (zero_lt_one.trans_le (M.one_le ξ))).ne']

private theorem pairing_sub (n j : ℕ) (x y : solenoidal M) :
    ⟪multiplier M (raise M n) x - multiplier M (raise M j) x,
      multiplier M (cut M n) (multiplier M (lower M) y) - multiplier M (cut M j) (multiplier M (lower M) y)⟫_ℝ =
    ⟪multiplier M (cut M n) x - multiplier M (cut M j) x, multiplier M (cut M n) y - multiplier M (cut M j) y⟫_ℝ := by
  let r (n : ℕ) := multiplier M (raise M n) x
  let l := multiplier M (lower M) y
  let q (n : ℕ) (w : solenoidal M) := multiplier M (cut M n) w
  change ⟪(r n).1-(r j).1,(q n l).1-(q j l).1⟫_ℝ = ⟪(q n x).1-(q j x).1,(q n y).1-(q j y).1⟫_ℝ
  rw [L2.inner_def,L2.inner_def]; apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (r n).1 (r j).1,Lp.coeFn_sub (q n l).1 (q j l).1,
    Lp.coeFn_sub (q n x).1 (q j x).1,Lp.coeFn_sub (q n y).1 (q j y).1,
    multiplier_ae M (raise M n) x,multiplier_ae M (raise M j) x,multiplier_ae M (cut M n) l,
    multiplier_ae M (cut M j) l,multiplier_ae M (lower M) y,multiplier_ae M (cut M n) x,
    multiplier_ae M (cut M j) x,multiplier_ae M (cut M n) y,multiplier_ae M (cut M j) y] with ξ ha hb hc hd hRn hRj hLn hLj hl hnx hjx hny hjy
  rw [ha,hb,hc,hd]; simp only [Pi.sub_apply,r,q]
  rw [hRn,hRj,hLn,hLj,show l.1 ξ = _ from hl,hnx,hjx,hny,hjy]
  simp only [← sub_smul,smul_smul,real_inner_smul_left,real_inner_smul_right,raise_eq]
  dsimp only [lower]
  field_simp [(Real.sqrt_pos.mpr (zero_lt_one.trans_le (M.one_le ξ))).ne']

def scale : SpectralTrace.Scale (solenoidal M) where
  embed := multiplier M (lower M)
  cut n := multiplier M (cut M n)
  raise n := multiplier M (raise M n)
  factor := factor M
  contraction := contraction M
  strong := strong M
  pairing := pairing M
  pairing_sub := pairing_sub M

/-- Raw order-r Fourier coefficients in the L²-normalized chart. -/
def coefficients (r : ℝ) (x : solenoidal M) (ξ : α) : Velocity d :=
  M.m ξ^(-r/2) • x.1 ξ

theorem weighted_norm (r : ℝ) (x : solenoidal M) :
    ‖x‖^2 = ∫ ξ, M.m ξ^r * ‖coefficients M r x ξ‖^2 ∂M.μ := by
  rw [show ‖x‖^2 = ∫ ξ, ‖x.1 ξ‖^2 ∂M.μ from square_norm M x.1]
  apply integral_congr_ae; filter_upwards with ξ
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  rw [coefficients,norm_smul,mul_pow,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    ← Real.rpow_mul_natCast hp.le]
  rw [show (-r/2)*(2:ℕ) = -r by norm_num,Real.rpow_neg hp.le]
  field_simp [(Real.rpow_pos_of_pos hp r).ne']

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def euclidean (d : ℕ) : Model d (Euclidean d) where
  μ := volume
  reflect ξ := -ξ
  reflect_ae h := (Measure.measurePreserving_neg (volume : Measure (Euclidean d))).quasiMeasurePreserving.ae h
  coord ξ i := ξ i
  m ξ := 1 + 4*Real.pi^2*‖ξ‖^2
  meas := by fun_prop
  one_le ξ := by linarith [show 0 ≤ 4*Real.pi^2*‖ξ‖^2 by positivity]
  even ξ := by simp

abbrev Lattice (d : ℕ) := {k : Fin d → ℤ // k ≠ 0}

def latticeEigen {d : ℕ} (k : Lattice d) : ℝ := 4 * Real.pi^2 * ∑ i, (k.1 i : ℝ)^2

private theorem gap {d : ℕ} (k : Lattice d) : 1 ≤ latticeEigen k := by
  have hex : ∃ i, k.1 i ≠ 0 := by
    by_contra! h; exact k.2 (funext h)
  obtain ⟨i,hi⟩ := hex
  have hi' : (1:ℤ) ≤ k.1 i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  have hsq : (1:ℝ) ≤ (k.1 i : ℝ)^2 := by exact_mod_cast hi'
  have hg := Finset.single_le_sum (f:=fun a : Fin d => (k.1 a : ℝ)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  unfold latticeEigen
  have hpi : 1 ≤ 4 * Real.pi^2 := by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi - 3)]
  exact one_le_mul_of_one_le_of_one_le hpi (hsq.trans hg)

/-- Counting measure on the actual nonzero unit torus lattice. The Boolean
selects m=λ (true) or m=1+λ (false). -/
def periodic (d : ℕ) (homogeneous : Bool) : Model d (Lattice d) where
  μ := Measure.count
  reflect k := ⟨-k.1,neg_ne_zero.mpr k.2⟩
  reflect_ae h := Measure.ae_count_iff.mpr (fun k => Measure.ae_count_iff.mp h _)
  coord k i := k.1 i
  m k := (if homogeneous then 0 else 1) + latticeEigen k
  meas := measurable_of_countable _
  one_le k := by cases homogeneous <;> simp <;> linarith [gap k]
  even k := by simp [latticeEigen]


/-- Every physical coefficient array whose order-r weighted amplitude is in L²
and satisfies the two reality and transversality constraints has a representative in the chart. -/
theorem of_coefficients (r : ℝ) (g : α → Velocity d)
    (hg : MemLp (fun ξ => M.m ξ^(r/2) • g ξ) 2 M.μ)
    (hr : ∀ᵐ ξ ∂M.μ, (∀ i, g (M.reflect ξ) i = conj (g ξ i)) ∧ ∑ i, (M.coord ξ i : ℂ) * g ξ i = 0) :
    ∃ x : solenoidal M, coefficients M r x =ᵐ[M.μ] g := by
  let a := hg.toLp (fun ξ => M.m ξ^(r/2) • g ξ)
  have he : ∀ᵐ ξ ∂M.μ, a ξ = M.m ξ^(r/2) • g ξ := hg.coeFn_toLp
  have ha : a ∈ solenoidal M := by
    filter_upwards [hr,he,M.reflect_ae he] with ξ h hξ href
    constructor
    · intro i; rw [href,hξ,M.even]; simp [h.1 i,Complex.real_smul]
    · rw [hξ]; simp only [PiLp.smul_apply,Complex.real_smul]
      simp_rw [mul_left_comm (↑(M.coord ξ _) : ℂ) (↑(M.m ξ^(r/2)) : ℂ),← Finset.mul_sum,h.2,mul_zero]
  refine ⟨⟨a,ha⟩,?_⟩
  filter_upwards [he] with ξ h
  change M.m ξ^(-r/2) • (a ξ) = _
  rw [h,smul_smul,← Real.rpow_add (zero_lt_one.trans_le (M.one_le ξ)),show -r/2+r/2 = 0 by ring,Real.rpow_zero,one_smul]

theorem adjacent_coefficients (r : ℝ) (x : solenoidal M) :
    coefficients M r (multiplier M (lower M) x) =ᵐ[M.μ] coefficients M (r+1) x := by
  filter_upwards [multiplier_ae M (lower M) x] with ξ he
  unfold coefficients; rw [he,smul_smul]
  dsimp only [lower]
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hp.le,← Real.rpow_add hp]
  congr 2; ring

structure Input where
  s : ℝ
  T : ℝ
  positive : 0 < T
  /-- Unweighted unitary coordinates for the order-(s+1) trajectory. -/
  value : ℝ → solenoidal M
  /-- Unweighted unitary coordinates for its order-(s−1) distributional derivative. -/
  rate : ℝ → solenoidal M
  valueLp : MemLp value 2 (volume.restrict (Icc 0 T))
  rateLp : MemLp rate 2 (volume.restrict (Icc 0 T))
  weak : WeakTime.WeakDerivativeOn T (fun r => (scale M).embed ((scale M).embed (value r))) rate

def physicalContext (P : Input M) (z : ℕ → ℝ → solenoidal M) (p : ℝ → solenoidal M) :
    WR05C_L5_TRACE.Context (solenoidal M) where
  horizon := P.T
  centralSq := SpectralTrace.timeSq P.T (fun r => (scale M).embed (P.value r))
  lowerDt := Real.sqrt (SpectralTrace.timeSq P.T P.rate)
  upper := Real.sqrt (SpectralTrace.timeSq P.T P.value)
  cutoff := z
  absolutelyContinuousOnSlab f := AbsolutelyContinuousOnInterval f 0 P.T
  represents f := f =ᵐ[volume.restrict (Icc 0 P.T)] fun r => (scale M).embed (P.value r)
  representative := p

/-- Each native cutoff is identified a.e. with χP applied to the middle
coordinates. The representative and time evaluation come from the weak derivative. -/
def HasTrace (P : Input M) : Prop :=
    ∃ z p, (∀ n, z n =ᵐ[volume.restrict (Icc 0 P.T)]
      fun r => multiplier M (cut M n) ((scale M).embed (P.value r))) ∧
        WR05C_L5_TRACE.conclusion (physicalContext M P z p) ∧
          ∀ᵐ r ∂volume.restrict (Icc 0 P.T), coefficients M P.s (p r) =ᵐ[M.μ] coefficients M (P.s+1) (P.value r)

theorem native_conclusion (P : Input M) : HasTrace M P := by
  obtain ⟨z,p,hz,hcont,hrep,hbound,hunique⟩ :=
    SpectralTrace.exists_trace (scale M) P.positive P.valueLp P.rateLp P.weak
  refine ⟨z,p,fun n => (hz n).2,⟨fun n => (hz n).1,hbound,hcont,hrep,hunique⟩,?_⟩
  filter_upwards [hrep] with r hr
  rw [hr]; exact adjacent_coefficients M P.s (P.value r)

theorem euclidean_trace {d : ℕ} (P : Input (euclidean d)) : HasTrace (euclidean d) P := native_conclusion (euclidean d) P

theorem periodic_trace {d : ℕ} (h : Bool) (P : Input (periodic d h)) : HasTrace (periodic d h) P := native_conclusion (periodic d h) P

#print axioms native_conclusion
#print axioms euclidean_trace
#print axioms periodic_trace
#print axioms weighted_norm
#print axioms of_coefficients
#print axioms adjacent_coefficients

end
end AttackOnStokes.Bridges.FourierTrace

