import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Spine.Bridges.EH03
namespace AttackOnStokes.Bridges.EH03
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
noncomputable section

/-- Fourier convolution of velocity with its gradient. The incoming velocity
frequency is k-l. This formula applies to Haar volume and lattice counting measure. -/
def convection {K E F V : Type*} [Sub K] [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure K}
    (B : E →L[ℝ] F →L[ℝ] V) (u : Lp E 2 μ) (g : Lp F 2 μ) (k : K) : V :=
  ∫ l, B (u (k-l)) (g l) ∂μ

theorem convection_bound {K E F V : Type*} [Sub K] [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure K}
    (B : E →L[ℝ] F →L[ℝ] V) (u : Lp E 2 μ) (g : Lp F 2 μ) (k : K)
    (pres : MeasurePreserving (fun l => k-l) μ μ) :
    ‖convection B u g k‖ ≤ ‖B‖ * ‖u‖ * ‖g‖ := by
  let v := Lp.compMeasurePreserving (fun l => k-l) pres u
  have he : (B.holder 1 v g : K → V) =ᵐ[μ] fun l => B (u (k-l)) (g l) := by
    filter_upwards [B.coeFn_holder (r := 1) v g,Lp.coeFn_compMeasurePreserving u pres] with l hl hv
    exact hl.trans (by rw [show v l = u (k-l) from hv])
  calc
    ‖convection B u g k‖ = ‖L1.integral (B.holder 1 v g)‖ := by
      rw [L1.integral_eq_integral]; exact congrArg norm (integral_congr_ae he.symm)
    _ ≤ ‖B.holder 1 v g‖ := L1.norm_integral_le _
    _ ≤ ‖B‖ * ‖v‖ * ‖g‖ := B.norm_holder_apply_apply_le _ _
    _ = _ := by rw [show ‖v‖ = ‖u‖ from Lp.norm_compMeasurePreserving u pres]

/-- Initial and forcing weights after applying the registered observable once. -/
def datumWeight (d : ℕ) (freqSq : ℝ) : ℝ := (1+freqSq) ^ (-(d:ℝ)/2)
def forceWeight (d : ℕ) (freqSq : ℝ) : ℝ := (1+freqSq) ^ (-((d:ℝ)+2)/2)

theorem euclidean_force_integrable (d : ℕ) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) => forceWeight d (4*Real.pi^2*‖k‖^2)) := by
  have dim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d:ℝ)+2 := by simp
  refine (integrable_rpow_neg_one_add_norm_sq (μ := volume) dim).mono' ?_ (.of_forall fun k => ?_)
  · unfold forceWeight; apply Measurable.aestronglyMeasurable; fun_prop
  · unfold forceWeight
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by have := Nat.cast_nonneg (α:=ℝ) d; linarith)
    nlinarith only [Real.pi_gt_three, sq_nonneg ‖k‖, mul_nonneg (show 0 ≤ 4*Real.pi^2-1 by nlinarith [Real.pi_gt_three]) (sq_nonneg ‖k‖)]

/-- The same forcing weight is summable on every full-rank dual lattice, in
particular on the standard integer lattice of the unit torus. -/
theorem periodic_force_summable {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    Summable (fun k : L => forceWeight d (4*Real.pi^2*‖k‖^2)) := by
  classical
  have rank : Module.finrank ℤ L = d := by rw [ZLattice.rank ℝ L]; simp
  have h := ZLattice.summable_norm_rpow L (-((d:ℝ)+2)) (by rw [rank]; linarith)
  have singleton := (hasSum_ite_eq (0 : L) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (by positivity) _) ?_ (h.add singleton)
  intro k
  by_cases hk : k = 0
  · subst k; simp [forceWeight]; positivity
  · simp only [hk,if_false,add_zero]
    have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    calc
      _ ≤ (‖k‖ ^ 2) ^ (-((d:ℝ)+2)/2) := by
        apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn) _ (by have := Nat.cast_nonneg (α:=ℝ) d; linarith)
        nlinarith only [mul_nonneg (show 0 ≤ 4*Real.pi^2-1 by nlinarith [Real.pi_gt_three]) (sq_nonneg ‖k‖)]
      _ = ‖k‖ ^ (-((d:ℝ)+2)) := by
        rw [← Real.rpow_natCast ‖k‖ 2, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring

section Trace
variable {K V : Type*} [MeasurableSpace K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure K}

/-- The square-root trace multiplier is everywhere positive and at most one. -/
def traceAmp (d : ℕ) (e : ℝ) : ℝ := (1+e) ^ (-(d:ℝ)/4)

theorem traceAmp_pos (d : ℕ) {e : ℝ} (he : 0 ≤ e) : 0 < traceAmp d e :=
  Real.rpow_pos_of_pos (by linarith) _

theorem traceAmp_le_one (d : ℕ) {e : ℝ} (he : 0 ≤ e) : traceAmp d e ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by have := Nat.cast_nonneg (α:=ℝ) d; linarith)

theorem traceAmp_sq (d : ℕ) {e : ℝ} (he : 0 ≤ e) : traceAmp d e ^ 2 = datumWeight d e := by
  unfold traceAmp datumWeight
  rw [← Real.rpow_mul_natCast (show 0 ≤ 1+e by linarith)]
  congr 1; push_cast; ring

variable (d : ℕ) (e : K → ℝ) (hm : Measurable e) (hp : ∀ k, 0 ≤ e k)
include hm hp in
private theorem amp_bdd : MemLp (fun k => traceAmp d (e k)) ∞ μ := by
  apply memLp_top_of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable; unfold traceAmp; fun_prop
  · exact .of_forall fun k => by rw [Real.norm_of_nonneg (traceAmp_pos d (hp k)).le]; exact traceAmp_le_one d (hp k)

def traceFilter : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E:=V)).holderL μ ∞ 2 2 ((amp_bdd d e hm hp).toLp _)

theorem traceFilter_ae (a : Lp V 2 μ) :
    (traceFilter d e hm hp a : K → V) =ᵐ[μ] fun k => traceAmp d (e k) • a k := by
  let w := (amp_bdd (μ:=μ) d e hm hp).toLp _
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E:=V)).coeFn_holder (r:=2) w a,
    (amp_bdd (μ:=μ) d e hm hp).coeFn_toLp] with k hk hw
  change _ = _ at hw
  exact hk.trans (congrArg (· • a k) hw)

theorem traceFilter_injective : Function.Injective (traceFilter (μ:=μ) (V:=V) d e hm hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply Lp.ext
  filter_upwards [traceFilter_ae d e hm hp a, Lp.coeFn_zero (E:=V) (p:=2) (μ:=μ)] with k h hzero
  rw [ha,hzero] at h
  rw [hzero]
  exact (smul_eq_zero.mp h.symm).resolve_left (traceAmp_pos d (hp k)).ne'

theorem traceFilter_sq (a : Lp V 2 μ) :
    ‖traceFilter d e hm hp a‖^2 = ∫ k, datumWeight d (e k) * ‖a k‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [traceFilter_ae d e hm hp a] with k h
  rw [h,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_of_nonneg (traceAmp_pos d (hp k)).le,traceAmp_sq d (hp k)]

theorem traceFilter_sq_le (a : Lp V 2 μ) : ‖traceFilter d e hm hp a‖^2 ≤ ‖a‖^2 := by
  have ha := L2.integrable_inner (𝕜 := ℝ) a a
  rw [traceFilter_sq,← real_inner_self_eq_norm_sq (x:=a),L2.inner_def]
  refine integral_mono_of_nonneg ?_ ha ?_
  · exact .of_forall fun k => by change 0 ≤ (1+e k)^(-(d:ℝ)/2) * ‖a k‖ ^ 2; have := hp k; positivity
  · apply Eventually.of_forall; intro k; dsimp only; rw [real_inner_self_eq_norm_sq,← traceAmp_sq d (hp k)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [traceAmp_le_one d (hp k),traceAmp_pos d (hp k)])

end Trace

section Force
variable {K F : Type*} [Sub K] [MeasurableSpace K] {μ : Measure K}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}
abbrev Velocity (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Physical symbol of the Leray projection. At zero its range is the full fibre. -/
def leray (ξ : Velocity d) : Velocity d →L[ℂ] Velocity d := (ℂ ∙ ξ)ᗮ.starProjection

theorem leray_bound (ξ v : Velocity d) : ‖leray ξ v‖ ≤ ‖v‖ :=
  (ℂ ∙ ξ)ᗮ.norm_starProjection_apply_le v

/-- Sums over the velocity index in the convection tensor amount to applying
the derivative matrix to the velocity vector. -/
def contraction (d : ℕ) : Velocity d →L[ℝ] (Velocity d →L[ℝ] Velocity d) →L[ℝ] Velocity d :=
  ContinuousLinearMap.apply ℝ (Velocity d)

variable (d : ℕ) (e : K → ℝ) (hp : ∀ k, 0 ≤ e k) (wave : K → Velocity d)
    (B : Velocity d →L[ℝ] F →L[ℝ] Velocity d)
    (pres : ∀ k : K, MeasurePreserving (fun l => k-l) μ μ)

def forceMass (f : K → Velocity d) := ∫ k, forceWeight d (e k) * ‖f k‖ ^ 2 ∂μ

omit [Sub K] in
include hp in
theorem forceMass_nonneg (f : K → Velocity d) : 0 ≤ forceMass (μ:=μ) d e f :=
  integral_nonneg fun k => mul_nonneg (Real.rpow_nonneg (by linarith [hp k]) _) (sq_nonneg _)

include hp pres in
theorem forceMass_le (weightInt : Integrable (fun k => forceWeight d (e k)) μ)
    (u : Lp (Velocity d) 2 μ) (g : Lp F 2 μ) (f : K → Velocity d)
    (law : ∀ᵐ k ∂μ, f k = -leray (wave k) (convection B u g k)) :
    forceMass (μ:=μ) d e f ≤ (∫ k, forceWeight d (e k) ∂μ) * ‖B‖^2 * ‖u‖^2 * ‖g‖^2 := by
  let c := ‖B‖ * ‖u‖ * ‖g‖
  calc
    _ ≤ ∫ k, forceWeight d (e k) * c^2 ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun k => ?_) (weightInt.mul_const _) ?_
      · exact mul_nonneg (Real.rpow_nonneg (by linarith [hp k]) _) (sq_nonneg _)
      · filter_upwards [law] with k hk
        have h : ‖f k‖ ≤ c := by rw [hk,norm_neg]; exact (leray_bound _ _).trans (convection_bound B u g k (pres k))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
          (Real.rpow_nonneg (by linarith [hp k]) _)
    _ = _ := by rw [integral_mul_const]; dsimp [c]; ring

include hp pres in
/-- Integrate the projected Fourier convolution on the unforced graph hit
with the ordinary energy inequality from its own initial trace. -/
theorem slabForce (weightInt : Integrable (fun k => forceWeight d (e k)) μ)
    (T ν : ℝ) (hν : 0 < ν) (a : Lp (Velocity d) 2 μ)
    (u : ℝ → Lp (Velocity d) 2 μ) (g : ℝ → Lp F 2 μ) (f : ℝ → K → Velocity d)
    (law : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ k ∂μ, f t k = -leray (wave k) (convection B (u t) (g t) k))
    (kinetic : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖u t‖^2 ≤ ‖a‖^2)
    (hgrad : IntegrableOn (fun t => ‖g t‖^2) (Ioc 0 T))
    (diss : 2*ν*(∫ t in Ioc 0 T, ‖g t‖^2) ≤ ‖a‖^2) :
    (∫ t in Ioc 0 T, forceMass (μ:=μ) d e (f t)) / ν ≤
      ((∫ k, forceWeight d (e k) ∂μ) * ‖B‖^2 / (2*ν^2)) * ‖a‖^4 := by
  let C := (∫ k, forceWeight d (e k) ∂μ) * ‖B‖^2
  have hc : 0 ≤ C := mul_nonneg (integral_nonneg (fun k => Real.rpow_nonneg (by linarith [hp k]) _)) (sq_nonneg _)
  have bound : (∫ t in Ioc 0 T, forceMass (μ:=μ) d e (f t)) ≤
      C * ‖a‖^2 * (∫ t in Ioc 0 T, ‖g t‖^2) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun t => forceMass_nonneg d e hp _) (hgrad.const_mul _) ?_
    filter_upwards [law,kinetic] with t hl he
    exact (forceMass_le d e hp wave B pres weightInt _ _ _ hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc) (sq_nonneg _))
  have hd := (le_div_iff₀ (show 0 < 2*ν by positivity)).mpr (by linarith only [diss] :
    (∫ t in Ioc 0 T, ‖g t‖ ^ 2) * (2 * ν) ≤ ‖a‖ ^ 2)
  calc
    _ ≤ (C * ‖a‖^2 * (‖a‖^2 / (2*ν))) / ν := div_le_div_of_nonneg_right
      (bound.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hc (sq_nonneg _)))) hν.le
    _ = _ := by dsimp [C]; ring

end Force

section Graph
variable {K X : Type*} [MeasurableSpace K] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {μ : Measure K} {d : ℕ}

private def operatorSize {U F V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : U →L[ℝ] F →L[ℝ] V) : ℝ := ‖B‖

def crit (d : ℕ) : ℝ := (d:ℝ)/2-1
def sigma (d : ℕ) (e : ℝ) : ℝ := (1+e)^(-((d:ℝ)-1))
def eigen (ξ : EuclideanSpace ℝ (Fin d)) : ℝ := 4*Real.pi^2*‖ξ‖^2
def wave (ξ : EuclideanSpace ℝ (Fin d)) : Velocity d := WithLp.toLp 2 (fun i => (ξ i : ℂ))

/-- Fourier-coordinate statements for the registered graph isometry and real
observable W. Their inputs are the trace, linear forcing, and scalar multiplier,
prior to any estimate on an unforced hit. -/
structure FourierGraph (μ : Measure K) (ξ : K → EuclideanSpace ℝ (Fin d)) (ν T : ℝ)
    (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  data : X → Lp (Velocity d) 2 μ
  force : X → ℝ → K → Velocity d
  W : X → X
  metric : ∀ u v, ⟪u,v⟫_ℝ =
    (∫ k, (1+eigen (ξ k))^crit d * ⟪data u k, data v k⟫_ℝ ∂μ) +
    (∫ t in Ioc 0 T, ∫ k, (1+eigen (ξ k))^(crit d-1) * ⟪force u t k,force v t k⟫_ℝ ∂μ) / ν
  dataW : ∀ u, ∀ᵐ k ∂μ, data (W u) k = sigma d (eigen (ξ k)) • data u k
  forceW : ∀ u, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ k ∂μ,
    force (W u) t k = sigma d (eigen (ξ k)) • force u t k

variable {ξ : K → EuclideanSpace ℝ (Fin d)} {ν T : ℝ}
    (G : FourierGraph μ ξ ν T X) (meas : Measurable ξ)

include meas in
private theorem eigen_meas : Measurable (fun k => eigen (ξ k)) := by unfold eigen; fun_prop
omit [MeasurableSpace K] in
private theorem eigen_pos (k : K) : 0 ≤ eigen (ξ k) := by unfold eigen; positivity

theorem weightedNumerator (u : X) :
    ⟪u,G.W u⟫_ℝ =
      ‖traceFilter d (fun k => eigen (ξ k)) (eigen_meas meas) eigen_pos (G.data u)‖^2 +
      (∫ t in Ioc 0 T, forceMass (μ:=μ) d (fun k => eigen (ξ k)) (G.force u t)) / ν := by
  rw [G.metric,traceFilter_sq]
  congr 1
  · apply integral_congr_ae; filter_upwards [G.dataW u] with k hk
    rw [hk,real_inner_smul_right,real_inner_self_eq_norm_sq,← mul_assoc]
    congr 1; unfold sigma crit datumWeight
    rw [← Real.rpow_add (show 0 < 1+eigen (ξ k) by linarith [eigen_pos (ξ:=ξ) k])]
    congr 1; ring
  · congr 1
    apply integral_congr_ae; filter_upwards [G.forceW u] with t ht
    apply integral_congr_ae; filter_upwards [ht] with k hk
    rw [hk,real_inner_smul_right,real_inner_self_eq_norm_sq,← mul_assoc]
    congr 1; unfold sigma crit forceWeight
    rw [← Real.rpow_add (show 0 < 1+eigen (ξ k) by linarith [eigen_pos (ξ:=ξ) k])]
    congr 1; ring

def fourierContext (u : ℕ → X) : Context X where
  seq := u
  negativeForcing p := (∫ t in Ioc 0 T, forceMass (μ:=μ) d (fun k => eigen (ξ k)) (G.force p t)) / ν
  energyBound p := ((∫ k, forceWeight d (eigen (ξ k)) ∂μ) * (operatorSize (F:=Velocity d →L[ℝ] Velocity d) (contraction d))^2 / (2*ν^2)) * ‖G.data p‖^4
  observable := G.W

/-- Only the equation and ordinary energy inequality for the same trajectory
are needed here; the weighted numerator bounds are deductions. -/
structure Unforced [Sub K] (w : X) where
  velocity : ℝ → Lp (Velocity d) 2 μ
  gradient : ℝ → Lp (Velocity d →L[ℝ] Velocity d) 2 μ
  equation : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ k ∂μ,
    G.force w t k = -leray (wave (ξ k)) (convection (contraction d) (velocity t) (gradient t) k)
  energy : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖velocity t‖^2 ≤ ‖G.data w‖^2
  gradientL2 : IntegrableOn (fun t => ‖gradient t‖^2) (Ioc 0 T)
  dissipation : 2*ν*(∫ t in Ioc 0 T, ‖gradient t‖^2) ≤ ‖G.data w‖^2

include meas in
theorem physicalEscape [Sub K] (hν : 0 < ν)
    (pres : ∀ k : K, MeasurePreserving (fun l => k-l) μ μ)
    (mass : Integrable (fun k => forceWeight d (eigen (ξ k))) μ)
    (u : ℕ → X) (hit : ∀ n, Unforced G (u n)) (a : Lp (Velocity d) 2 μ) (ha : a ≠ 0)
    (traceLimit : Tendsto (fun n => G.data (u n)) atTop (𝓝 a)) :
    step1 (fourierContext G u) ∧ conclusion (fourierContext G u) := by
  let e (k : K) := eigen (ξ k)
  have he (k : K) : 0 ≤ e k := eigen_pos k
  have hm : Measurable e := eigen_meas meas
  let R := traceFilter (μ:=μ) (V:=Velocity d) d e hm he
  let C := (∫ k, forceWeight d (e k) ∂μ) * (operatorSize (F:=Velocity d →L[ℝ] Velocity d) (contraction d))^2 / (2*ν^2)
  have hc : 0 ≤ C := by
    exact div_nonneg (mul_nonneg (integral_nonneg (fun k => Real.rpow_nonneg (by linarith [he k]) _))
      (sq_nonneg _)) (by positivity)
  have est : step1 (fourierContext G u) := by
    intro n; exact slabForce d e he _ _ pres mass T ν hν (G.data (u n)) (hit n).velocity (hit n).gradient _
      (hit n).equation (hit n).energy (hit n).gradientL2 (hit n).dissipation
  refine ⟨est,ofNumeratorBounds _ ?_ ?_⟩
  · obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ traceLimit).exists_norm_le
    have hu (n : ℕ) : ‖G.data (u n)‖ ≤ M := hM _ ⟨n,rfl⟩
    refine ⟨1 + M^2 + C*M^4,by positivity,?_⟩
    intro n
    change ⟪u n,G.W (u n)⟫_ℝ ≤ _
    rw [weightedNumerator G meas]
    have h1 := (traceFilter_sq_le d e hm he (G.data (u n))).trans (pow_le_pow_left₀ (norm_nonneg _) (hu n) 2)
    have h2 := (est n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu n) 4) hc)
    change ‖R (G.data (u n))‖^2 ≤ M^2 at h1
    change _ / ν ≤ C*M^4 at h2
    change ‖R (G.data (u n))‖^2 + _ ≤ 1 + M^2 + C*M^4
    exact (add_le_add h1 h2).trans (by linarith)
  · have nonzero : R a ≠ 0 := fun h => ha (traceFilter_injective d e hm he (h.trans R.map_zero.symm))
    have hpos : 0 < ‖R a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr nonzero)
    have converges : Tendsto (fun n => ‖R (G.data (u n))‖^2) atTop (𝓝 (‖R a‖^2)) :=
      ((R.continuous.tendsto a).comp traceLimit).norm.pow 2
    refine ⟨‖R a‖^2/2,by positivity,?_⟩
    filter_upwards [converges.eventually (lt_mem_nhds (show ‖R a‖^2/2 < ‖R a‖^2 by linarith))] with n hn
    change _ ≤ ⟪u n,G.W (u n)⟫_ℝ
    rw [weightedNumerator G meas]
    exact hn.le.trans (le_add_of_nonneg_right (div_nonneg (integral_nonneg fun t => forceMass_nonneg d e he _) hν.le))

end Graph

/-- Lebesgue-frequency realization on ℝᵈ. -/
theorem euclideanEscape {d : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ν T : ℝ} (G : FourierGraph volume (id : EuclideanSpace ℝ (Fin d) → _) ν T X)
    (hν : 0 < ν) (u : ℕ → X) (hit : ∀ n, Unforced G (u n))
    (a : Lp (Velocity d) 2 volume) (ha : a ≠ 0) (h : Tendsto (fun n => G.data (u n)) atTop (𝓝 a)) :
    step1 (fourierContext G u) ∧ conclusion (fourierContext G u) :=
  physicalEscape G measurable_id hν (fun k => volume.measurePreserving_sub_left k)
    (euclidean_force_integrable d) u hit a ha h

/-- Counting-frequency realization on the torus, including the unit lattice. -/
theorem periodicEscape {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ν T : ℝ} (G : FourierGraph Measure.count ((↑) : L → EuclideanSpace ℝ (Fin d)) ν T X)
    (hν : 0 < ν) (u : ℕ → X) (hit : ∀ n, Unforced G (u n))
    (a : Lp (Velocity d) 2 Measure.count) (ha : a ≠ 0) (h : Tendsto (fun n => G.data (u n)) atTop (𝓝 a)) :
    step1 (fourierContext G u) ∧ conclusion (fourierContext G u) := by
  apply physicalEscape G measurable_subtype_coe hν _ _ u hit a ha h
  · intro k
    exact Measure.count.measurePreserving_sub_left k
  · apply integrable_count_iff.mpr
    refine (periodic_force_summable L).congr fun k => ?_
    symm; exact Real.norm_of_nonneg (Real.rpow_nonneg (by unfold eigen; positivity) _)

#print axioms periodicEscape
#print axioms euclideanEscape
end
end AttackOnStokes.Bridges.EH03
