import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Spine.Bridges.CriticalMetric
import Spine.Bridges.CriticalEndpoint

namespace AttackOnStokes.Bridges.CriticalInhomogeneous
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalMetric
open scoped ENNReal InnerProductSpace Topology

noncomputable section
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)

/-- Comparison of the Bessel radius to the kinetic and homogeneous
radii, valid even where the Euclidean Laplacian vanishes. -/
private theorem weight (r : ℕ) (k : Ω) :
    M.m k^((r:ℝ)/2) ≤ (2:ℝ)^r*(1+(physical M b).ρ k^r) := by
  let ρ := (physical M b).ρ k
  have hp := zero_lt_one.trans_le (M.one_le k)
  have ws : ρ^2 = wave M b k := Real.sq_sqrt (wave_nonneg M b k)
  have cap : M.m k ≤ 1+ρ^2 := by
    rw [ws]; change M.m k ≤ 1+(M.m k-(if b then 1 else 0))
    cases b <;> norm_num
  have den : (Real.sqrt (M.m k))^r = M.m k^((r:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]; congr 1; ring
  rw [← den]
  change (Real.sqrt (M.m k))^r ≤ 2^r*(1+ρ^r)
  have nn : 0 ≤ ρ := (physical M b).nonneg k
  by_cases h : ρ ≤ 1
  · have h2 := pow_le_pow_left₀ nn h 2
    have low : Real.sqrt (M.m k) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith⟩
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) low r).trans (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg nn r]))
  · have h1 : 1 ≤ ρ := (lt_of_not_ge h).le
    have h2 := one_le_pow₀ h1 (n:=2)
    have high : Real.sqrt (M.m k) ≤ 2*ρ := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    calc _ ≤ (2*ρ)^r := pow_le_pow_left₀ (Real.sqrt_nonneg _) high _
         _ = _ := mul_pow _ _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem symbols (r : ℕ) (k : Ω) :
    (1:ℝ) ≤ 2^r*(((symbol (kinetic M) r).g k)^2+((symbol (physical M b) r).g k)^2) := by
  let W := M.m k^((r:ℝ)/2)
  have hW : 0<W := Real.rpow_pos_of_pos (zero_lt_one.trans_le (M.one_le _)) _
  apply (le_of_mul_le_mul_right _ hW)
  have ksq : ((symbol (kinetic M) r).g k)^2*W=1 := by simpa [kinetic,W] using symbol_sq (kinetic M) r k
  have psq : ((symbol (physical M b) r).g k)^2*W=(physical M b).ρ k^r := symbol_sq (physical M b) r k
  rw [one_mul,mul_assoc,add_mul,ksq,psq]
  exact weight M b r k

private theorem norm_energy (v : H M) : ‖v‖^2 = ∫ k, ‖v.1 k‖^2 ∂M.μ := by
  change ‖v.1‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

/-- The native inhomogeneous order-r/2 norm is controlled by its two
physical readings, ordinary kinetic and homogeneous order r/2. -/
theorem square (r : ℕ) (v : H M) :
    ‖v‖^2 ≤ 2^r*(‖Q (kinetic M) r v‖^2+‖Q (physical M b) r v‖^2) := by
  let A := Q (kinetic M) r v
  let B := Q (physical M b) r v
  have int (w : H M) : Integrable (fun k => ‖w.1 k‖^2) M.μ := (Lp.memLp w.1).integrable_norm_pow (p:=2) (by decide)
  rw [norm_energy M v,norm_energy M A,norm_energy M B,←integral_add (int A) (int B),←integral_const_mul]
  apply integral_mono_ae (int v) (((int A).add (int B)).const_mul _)
  filter_upwards [multiplier_ae M (symbol (kinetic M) r) v,multiplier_ae M (symbol (physical M b) r) v] with k hk hp
  change ‖v.1 k‖^2 ≤ 2^r*(‖A.1 k‖^2+‖B.1 k‖^2)
  rw [show A.1 k=_ from hk,show B.1 k=_ from hp]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hs := mul_le_mul_of_nonneg_right (symbols M b r k) (sq_nonneg ‖v.1 k‖)
  simpa only [one_mul,mul_assoc,add_mul] using hs

/-- On finite horizons the kinetic bound supplies the low frequencies
left out of the homogeneous quartic budget. This gives membership in the
exact time L⁴ space used by the endpoint continuation theorem. -/
theorem finite_quartic (r : ℕ) {T E : ℝ} (hT : 0<T) (q : ℝ → H M)
    (meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 T)))
    (kin : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖Q (kinetic M) r (q t)‖^2≤E)
    (hom : IntegrableOn (fun t => ‖Q (physical M b) r (q t)‖^4) (Ioo 0 T)) :
    MemLp q 4 (volume.restrict (Ioo 0 T)) ∧
      (∫ t in Ioo 0 T, ‖q t‖^4) ≤ 2*(2^(2*r))*(T*E^2 + ∫ t in Ioo 0 T, ‖Q (physical M b) r (q t)‖^4) := by
  let g (t : ℝ) := ‖Q (physical M b) r (q t)‖^2
  let c : ℝ := 2*2^(2*r)
  have hc : 0≤c := by dsimp [c]; positivity
  have dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖q t‖^4 ≤ c*(E^2+‖Q (physical M b) r (q t)‖^4) := by
    filter_upwards [kin] with t ht
    have H := (square M b r (q t)).trans (mul_le_mul_of_nonneg_left (add_le_add_left ht _) (by positivity))
    have L := pow_le_pow_left₀ (sq_nonneg _) H 2
    have eq : ((2:ℝ)^r)^2=2^(2*r) := by rw [←pow_mul,Nat.mul_comm]
    rw [mul_pow,eq] at L
    have add : (E+g t)^2 ≤ 2*(E^2+(g t)^2) := by nlinarith only [sq_nonneg (E-g t)]
    have cap := mul_le_mul_of_nonneg_left add (show (0:ℝ)≤2^(2*r) by positivity)
    dsimp only [g] at cap
    dsimp only [c]
    calc ‖q t‖^4 = (‖q t‖^2)^2 := by ring
         _ ≤ _ := L
         _ ≤ _ := cap
         _ = _ := by ring
  let f (t : ℝ) := c*(E^2+‖Q (physical M b) r (q t)‖^4)
  have con : IntegrableOn (fun _ : ℝ => E^2) (Ioo 0 T) := integrableOn_const (by simp)
  have hi : IntegrableOn f (Ioo 0 T) := (con.add hom).const_mul _
  have small : IntegrableOn (fun t => ‖q t‖^4) (Ioo 0 T) :=
    hi.mono' (meas.norm.pow 4) (by filter_upwards [dom] with t ht; rwa [Real.norm_of_nonneg (by positivity)])
  have ml := (integrable_norm_rpow_iff meas (by norm_num : (4:ℝ≥0∞)≠0) (by norm_num)).mp (by simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,IntegrableOn] using small)
  refine ⟨ml,(integral_mono_ae small hi dom).trans_eq ?_⟩
  change (∫ t in Ioo 0 T,c*(E^2+‖Q (physical M b) r (q t)‖^4)) = _
  rw [integral_const_mul,integral_add con hom,setIntegral_const,Measure.real_def,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hT.le,smul_eq_mul]

private theorem kinetic_symbol (r : ℕ) (k : Ω) : (symbol (kinetic M) r).g k = M.m k^(-(r:ℝ)/4) := by
  have hp := zero_lt_one.trans_le (M.one_le k)
  change Real.sqrt ((1:ℝ)^r / (M.m k^((r:ℝ)/2))) = _
  rw [one_pow,one_div,←Real.rpow_neg hp.le,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
  congr 1; ring

/-- Kinetic energy of the midpoint readout agrees exactly with kinetic
energy of the H^s trace of the same high-order physical field. -/
theorem kinetic_mid (r : ℕ) (x : H M) :
    Q (kinetic M) (r+1) (SpectralInterpolation.middle M x) = Q (kinetic M) r (J M x) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (symbol (kinetic M) (r+1)) (SpectralInterpolation.middle M x),
    multiplier_ae M (SpectralInterpolation.half M) x,multiplier_ae M (symbol (kinetic M) r) (J M x),
    multiplier_ae M (lower M) x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_smul,smul_smul,kinetic_symbol,kinetic_symbol]
  congr 1
  have hp := zero_lt_one.trans_le (M.one_le k)
  change M.m k^(-((r+1:ℕ):ℝ)/4)*M.m k^(-(1/4:ℝ))=M.m k^(-(r:ℝ)/4)*(Real.sqrt (M.m k))⁻¹
  rw [Real.sqrt_eq_rpow,←Real.rpow_neg hp.le,←Real.rpow_add hp,←Real.rpow_add hp]
  congr 1; push_cast; ring

/-- Uniform integrals on every strictly shorter horizon control the
open endpoint, even for a path initially given only on those prefixes. -/
theorem uniform_quartic {V : Type*} [NormedAddCommGroup V] {T C : ℝ} (hT : 0<T) (q : ℝ → V)
    (bounds : ∀ S ∈ Ioo 0 T, MemLp q 4 (volume.restrict (Ioo 0 S)) ∧ (∫ t in Ioo 0 S,‖q t‖^4)≤C) :
    MemLp q 4 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨S,_,si,lim⟩ := exists_seq_strictMono_tendsto' hT
  let μ := volume.restrict (Ioo 0 T)
  have cover : AECover μ atTop (fun n => Ioo (0:ℝ) (S n)) :=
    aecover_Ioo_of_Ioo tendsto_const_nhds lim
  have res (n : ℕ) : μ.restrict (Ioo 0 (S n))=volume.restrict (Ioo 0 (S n)) := by
    rw [show μ=volume.restrict (Ioo 0 T) from rfl,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl (si n).2.le)]
  have hm : AEStronglyMeasurable q μ := cover.aestronglyMeasurable (fun n => by rw [res]; exact (bounds _ (si n)).1.1)
  have hi : Integrable (fun t => ‖q t‖^4) μ := by
    apply cover.integrable_of_integral_bounded_of_nonneg_ae C
    · intro n; unfold IntegrableOn; rw [res]
      exact (bounds _ (si n)).1.integrable_norm_pow (p:=4) (by decide)
    · exact .of_forall fun _ => by positivity
    · exact .of_forall fun n => by rw [res]; exact (bounds _ (si n)).2
  exact (integrable_norm_rpow_iff hm (by norm_num : (4:ℝ≥0∞)≠0) (by norm_num)).mp (by simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using hi)

/-- On every actual local nonlinear graph the critical half-order
readout has the kinetic norm of its continuous H^s trace a.e. -/
theorem prefix_kinetic {ν T : ℝ} {a : H M} {B : H M →L[ℝ] H M →L[ℝ] H M} (hν : 0<ν)
    {u q : ℝ → H M} (p : CriticalEndpoint.prefixes M b B hν T a u q) (r : ℕ) {S : ℝ} (hS : S ∈ Ioo 0 T) :
    AEStronglyMeasurable q (volume.restrict (Ioo 0 S)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 S), Q (kinetic M) (r+1) (q t) = Q (kinetic M) r (u t) := by
  obtain ⟨x,_,_,tr,mid⟩ := p S hS.1 hS.2
  have leμ := volume.restrict_mono_set (show Ioo (0:ℝ) S ⊆ Icc 0 S from Ioo_subset_Icc_self)
  have hm := (SpectralInterpolation.middle M).continuous.comp_aestronglyMeasurable (Lp.memLp x.1.2.1).1
  refine ⟨(hm.congr mid).mono_measure leμ,?_⟩
  apply Filter.Eventually.filter_mono (ae_mono leμ)
  filter_upwards [mid,StokesEvaluation.trace_ae (scale M) hS.1 x,ae_restrict_mem measurableSet_Icc] with t he ht hr
  rw [← he,←tr hr,show CriticalEndpoint.trace M hS.1 x t=J M (x.1.2.1 t) from ht]
  exact kinetic_mid M r _

/-- Uniform homogeneous estimates on the actual strict prefixes and
a uniform physical kinetic trace bound imply the inhomogeneous L⁴
continuation criterion all the way up to a finite maximal lifetime. -/
theorem criterion {ν T E C : ℝ} (hT : 0<T) (hν : 0<ν) {a : H M} {B : H M →L[ℝ] H M →L[ℝ] H M}
    {u q : ℝ → H M} (p : CriticalEndpoint.prefixes M b B hν T a u q) (r : ℕ)
    (kin : ∀ t ∈ Ico 0 T, ‖Q (kinetic M) r (u t)‖^2 ≤ E)
    (hom : ∀ S ∈ Ioo 0 T, IntegrableOn (fun t => ‖Q (physical M b) (r+1) (q t)‖^4) (Ioo 0 S) ∧
      (∫ t in Ioo 0 S, ‖Q (physical M b) (r+1) (q t)‖^4) ≤ C) :
    MemLp q 4 (volume.restrict (Ioo 0 T)) := by
  apply uniform_quartic (C:=2*2^(2*(r+1))*(T*E^2+C)) hT
  intro S hS
  obtain ⟨meas,read⟩ := prefix_kinetic M b hν p r hS
  have bound : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖Q (kinetic M) (r+1) (q t)‖^2≤E := by
    filter_upwards [read,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=S))] with t he ht
    rw [he]; exact kin t ⟨ht.1.le,ht.2.trans hS.2⟩
  obtain ⟨hl,hu⟩ := finite_quartic M b (r+1) hS.1 q meas bound (hom S hS).1
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hS.2.le (sq_nonneg _)) (hom S hS).2) (by positivity))⟩

#print axioms criterion
#print axioms kinetic_mid
#print axioms prefix_kinetic
#print axioms uniform_quartic
#print axioms square
#print axioms finite_quartic
end
end AttackOnStokes.Bridges.CriticalInhomogeneous
