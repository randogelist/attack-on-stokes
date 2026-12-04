import Spine.Bridges.O5_FourierDissipation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # O5: closed unbounded multiplier and Borel gradient realization

For any measurable finite scalar symbol, its L² multiplication graph
is the intersection of closed bounded-multiplier constraints. Its
first projection is injective. Lusin--Souslin therefore gives a Borel
domain and a Borel totalization of the unique multiplier value,
without a choice of weak trajectories.

For the actual Euclidean MMSM charge, finiteness of wholeSq d 2
implies each coordinate Fourier derivative belongs to L². The
inverse Plancherel transform gives its unique complex L² realization
with the exact sum of derivative energies. Real-part extraction
defines the candidate real gradient map.

The remaining native test calibration is stated explicitly: identify
this real map with weakGradient, identify its complexification with
the complex reconstruction, and supply the periodic counterpart.
No compiler pass, global regularity, or A-tier admission is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter FourierTransform LineDeriv
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

section Multiplier

variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure A)

private theorem boundedSymbol_memLp (b : A → ℂ) (hb : Measurable b)
    (K : ℝ) (hK : ∀ x, ‖b x‖ ≤ K) (f : Lp E 2 μ) :
    MemLp (fun x => b x • f x) 2 μ := by
  apply (f.memLp.norm.const_mul K).mono'
    (hb.aestronglyMeasurable.smul f.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

/-- Genuine bounded multiplication on L² equivalence classes. -/
def boundedSymbolProduct (b : A → ℂ) (hb : Measurable b)
    (K : ℝ) (hK : ∀ x, ‖b x‖ ≤ K) (f : Lp E 2 μ) : Lp E 2 μ :=
  (boundedSymbol_memLp μ b hb K hK f).toLp (fun x => b x • f x)

theorem boundedSymbolProduct_ae (b : A → ℂ) (hb : Measurable b)
    (K : ℝ) (hK : ∀ x, ‖b x‖ ≤ K) (f : Lp E 2 μ) :
    (fun x => boundedSymbolProduct μ b hb K hK f x) =ᵐ[μ]
      fun x => b x • f x :=
  MemLp.coeFn_toLp _

theorem boundedSymbolProduct_continuous (b : A → ℂ) (hb : Measurable b)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ x, ‖b x‖ ≤ K) :
    Continuous (boundedSymbolProduct (E:=E) μ b hb K hK) := by
  have H : LipschitzWith (⟨K,hK0⟩ : ℝ≥0)
      (boundedSymbolProduct (E:=E) μ b hb K hK) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    rw [dist_eq_norm,dist_eq_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [boundedSymbolProduct_ae μ b hb K hK f,
      boundedSymbolProduct_ae μ b hb K hK g,
      Lp.coeFn_sub (boundedSymbolProduct μ b hb K hK f)
        (boundedSymbolProduct μ b hb K hK g), Lp.coeFn_sub f g]
      with x hf hg hsub hfg
    rw [hsub,hf,hg,hfg,← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
  exact H.continuous

variable (σ : A → ℂ) (hσ : Measurable σ)

def symbolMask (N : ℕ) (x : A) : ℂ :=
  if ‖σ x‖ ≤ (N:ℝ) then 1 else 0

def clippedSymbol (N : ℕ) (x : A) : ℂ :=
  if ‖σ x‖ ≤ (N:ℝ) then σ x else 0

theorem symbolMask_measurable (N : ℕ) : Measurable (symbolMask σ N) :=
  Measurable.ite (measurableSet_le hσ.norm measurable_const)
    measurable_const measurable_const

theorem clippedSymbol_measurable (N : ℕ) : Measurable (clippedSymbol σ N) :=
  Measurable.ite (measurableSet_le hσ.norm measurable_const) hσ measurable_const

theorem symbolMask_bound (N : ℕ) (x : A) : ‖symbolMask σ N x‖ ≤ 1 := by
  unfold symbolMask
  split_ifs <;> simp

theorem clippedSymbol_bound (N : ℕ) (x : A) : ‖clippedSymbol σ N x‖ ≤ (N:ℝ) := by
  unfold clippedSymbol
  split_ifs with h
  · exact h
  · simp

def maskProduct (N : ℕ) : Lp E 2 μ → Lp E 2 μ :=
  boundedSymbolProduct μ (symbolMask σ N) (symbolMask_measurable σ hσ N)
    1 (symbolMask_bound σ N)

def clipProduct (N : ℕ) : Lp E 2 μ → Lp E 2 μ :=
  boundedSymbolProduct μ (clippedSymbol σ N) (clippedSymbol_measurable σ hσ N)
    N (clippedSymbol_bound σ N)

theorem maskProduct_continuous (N : ℕ) :
    Continuous (maskProduct (E:=E) μ σ hσ N) :=
  boundedSymbolProduct_continuous _ _ _ _ zero_le_one _

theorem clipProduct_continuous (N : ℕ) :
    Continuous (clipProduct (E:=E) μ σ hσ N) :=
  boundedSymbolProduct_continuous _ _ _ _ (Nat.cast_nonneg N) _

/-- The actual, potentially unbounded, multiplication relation. -/
def spectralMultiplierGraph : Set (Lp E 2 μ × Lp E 2 μ) :=
  {z | ∀ᵐ x ∂μ, z.2 x = σ x • z.1 x}

theorem spectralMultiplierGraph_iff (f g : Lp E 2 μ) :
    (f,g) ∈ spectralMultiplierGraph μ σ ↔
      ∀ N : ℕ, maskProduct μ σ hσ N g = clipProduct μ σ hσ N f := by
  constructor
  · intro h N
    apply Lp.ext
    filter_upwards [h,
      boundedSymbolProduct_ae μ (symbolMask σ N)
        (symbolMask_measurable σ hσ N) 1 (symbolMask_bound σ N) g,
      boundedSymbolProduct_ae μ (clippedSymbol σ N)
        (clippedSymbol_measurable σ hσ N) N (clippedSymbol_bound σ N) f]
      with x hx hg hf
    change maskProduct μ σ hσ N g x = clipProduct μ σ hσ N f x
    change maskProduct μ σ hσ N g x = _ at hg
    change clipProduct μ σ hσ N f x = _ at hf
    rw [hg,hf,hx]
    by_cases hN : ‖σ x‖ ≤ (N:ℝ)
    · simp [symbolMask,clippedSymbol,hN]
    · simp [symbolMask,clippedSymbol,hN]
  · intro h
    have H (N : ℕ) : ∀ᵐ x ∂μ,
        symbolMask σ N x • g x = clippedSymbol σ N x • f x := by
      filter_upwards [
        boundedSymbolProduct_ae μ (symbolMask σ N)
          (symbolMask_measurable σ hσ N) 1 (symbolMask_bound σ N) g,
        boundedSymbolProduct_ae μ (clippedSymbol σ N)
          (clippedSymbol_measurable σ hσ N) N (clippedSymbol_bound σ N) f]
        with x hg hf
      change maskProduct μ σ hσ N g x = _ at hg
      change clipProduct μ σ hσ N f x = _ at hf
      rw [← hg,← hf,h N]
    change ∀ᵐ x ∂μ, g x = σ x • f x
    filter_upwards [ae_all_iff.mpr H] with x hx
    obtain ⟨N,hN⟩ := exists_nat_ge ‖σ x‖
    simpa [symbolMask,clippedSymbol,hN] using hx N

theorem spectralMultiplierGraph_closed :
    IsClosed (spectralMultiplierGraph (E:=E) μ σ) := by
  have he : spectralMultiplierGraph (E:=E) μ σ =
      ⋂ N : ℕ, {z : Lp E 2 μ × Lp E 2 μ |
        maskProduct μ σ hσ N z.2 = clipProduct μ σ hσ N z.1} := by
    ext z
    exact (spectralMultiplierGraph_iff μ σ hσ z.1 z.2).trans
      (by simp only [mem_iInter,mem_setOf_eq])
  rw [he]
  exact isClosed_iInter fun N =>
    isClosed_eq ((maskProduct_continuous μ σ hσ N).comp continuous_snd)
      ((clipProduct_continuous μ σ hσ N).comp continuous_fst)

theorem spectralMultiplierGraph_trace_inj :
    Set.InjOn (Prod.fst : Lp E 2 μ × Lp E 2 μ → Lp E 2 μ)
      (spectralMultiplierGraph μ σ) := by
  rintro ⟨f,g⟩ hf ⟨a,b⟩ ha h
  change f = a at h
  subst a
  apply Prod.ext rfl
  apply Lp.ext
  filter_upwards [hf,ha] with x hx hy
  exact hx.trans hy.symm

def spectralMultiplierDomain : Set (Lp E 2 μ) :=
  {f | ∃ g : Lp E 2 μ, (f,g) ∈ spectralMultiplierGraph μ σ}

theorem spectralMultiplierDomain_iff_memLp (f : Lp E 2 μ) :
    f ∈ spectralMultiplierDomain μ σ ↔ MemLp (fun x => σ x • f x) 2 μ := by
  constructor
  · rintro ⟨g,hg⟩
    exact g.memLp.ae_eq hg
  · intro hf
    exact ⟨hf.toLp _,hf.coeFn_toLp⟩

/-- The unique multiplier value, totalized by zero off its domain.
The off-domain value is not a finite-energy assertion. -/
def spectralMultiplierValue (f : Lp E 2 μ) : Lp E 2 μ := by
  classical
  exact if h : f ∈ spectralMultiplierDomain μ σ then Classical.choose h else 0

theorem spectralMultiplierValue_spec {f : Lp E 2 μ}
    (h : f ∈ spectralMultiplierDomain μ σ) :
    (f,spectralMultiplierValue μ σ f) ∈ spectralMultiplierGraph μ σ := by
  classical
  unfold spectralMultiplierValue
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem spectralMultiplierValue_eq {f g : Lp E 2 μ}
    (h : (f,g) ∈ spectralMultiplierGraph μ σ) :
    spectralMultiplierValue μ σ f = g :=
  congrArg Prod.snd (spectralMultiplierGraph_trace_inj μ σ
    (spectralMultiplierValue_spec μ σ ⟨g,h⟩) h rfl)

section Borel

variable [MeasurableSpace (Lp E 2 μ)] [BorelSpace (Lp E 2 μ)]
    [SecondCountableTopology (Lp E 2 μ)]
    [StandardBorelSpace (Lp E 2 μ)]
    [MeasurableSpace.CountablySeparated (Lp E 2 μ)]

theorem spectralMultiplierDomain_measurable :
    MeasurableSet (spectralMultiplierDomain (E:=E) μ σ) := by
  have he : spectralMultiplierDomain (E:=E) μ σ =
      Prod.fst '' spectralMultiplierGraph μ σ := by
    ext f
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨(f,g),hg,rfl⟩
    · rintro ⟨⟨a,g⟩,hg,rfl⟩
      exact ⟨g,hg⟩
  rw [he]
  exact (spectralMultiplierGraph_closed μ σ hσ).measurableSet.image_of_measurable_injOn
    measurable_fst (spectralMultiplierGraph_trace_inj μ σ)

/-- Lusin--Souslin on a closed graph gives the Borel realization,
not merely universal measurability of a projection. -/
theorem spectralMultiplierValue_measurable :
    Measurable (spectralMultiplierValue (E:=E) μ σ) := by
  classical
  intro s hs
  let G := spectralMultiplierGraph (E:=E) μ σ
  let D := spectralMultiplierDomain (E:=E) μ σ
  let V := spectralMultiplierValue (E:=E) μ σ
  let T : Set (Lp E 2 μ) := Prod.fst '' (G ∩ Prod.snd ⁻¹' s)
  have hT : MeasurableSet T :=
    ((spectralMultiplierGraph_closed μ σ hσ).measurableSet.inter
      (measurable_snd hs)).image_of_measurable_injOn measurable_fst
        ((spectralMultiplierGraph_trace_inj μ σ).mono inter_subset_left)
  have hD : MeasurableSet D := spectralMultiplierDomain_measurable μ σ hσ
  have hmem (f : Lp E 2 μ) :
      f ∈ T ↔ f ∈ D ∧ V f ∈ s := by
    constructor
    · rintro ⟨⟨a,g⟩,hg,rfl⟩
      refine ⟨⟨g,hg.1⟩,?_⟩
      change spectralMultiplierValue μ σ a ∈ s
      rw [spectralMultiplierValue_eq μ σ hg.1]
      exact hg.2
    · rintro ⟨hf,hv⟩
      exact ⟨(f,V f),⟨spectralMultiplierValue_spec μ σ hf,hv⟩,rfl⟩
  change MeasurableSet (V ⁻¹' s)
  by_cases hz : (0 : Lp E 2 μ) ∈ s
  · have he : V ⁻¹' s = T ∪ Dᶜ := by
      ext f
      by_cases hf : f ∈ D
      · simp [hmem,hf]
      · have hv : V f = 0 := by
          unfold V spectralMultiplierValue
          exact dif_neg hf
        simp [hmem,hf,hv,hz]
    rw [he]
    exact hT.union hD.compl
  · have he : V ⁻¹' s = T := by
      ext f
      by_cases hf : f ∈ D
      · simp [hmem,hf]
      · have hv : V f = 0 := by
          unfold V spectralMultiplierValue
          exact dif_neg hf
        simp [hmem,hf,hv,hz]
    rwa [he]

end Borel
end Multiplier

section Euclidean

abbrev ComplexEnergy (d : ℕ) :=
  Lp (CVec d) 2 (volume : Measure (Vec d))

theorem derivativeSymbol_measurable (d : ℕ) (j : Fin d) :
    Measurable (derivativeSymbol d j) :=
  (show Continuous (derivativeSymbol d j) by
    unfold derivativeSymbol
    fun_prop).measurable

/-- Finiteness of the actual order-one charge forces every derivative
symbol times the original Fourier transform to lie in L². -/
theorem wholeDerivative_memLp (d : ℕ) (j : Fin d)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    MemLp (fun ξ => derivativeSymbol d j ξ • wholeFourier d u ξ) 2
      (volume : Measure (Vec d)) := by
  refine ⟨(derivativeSymbol_measurable d j).aestronglyMeasurable.smul
    (wholeFourier d u).aestronglyMeasurable,?_⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp : (2:ℝ≥0∞) ≠ ⊤)).mpr
  norm_num only [ENNReal.toReal_ofNat]
  apply lt_of_le_of_lt ?_ h
  unfold wholeSq
  apply lintegral_mono
  intro ξ
  rw [ENNReal.rpow_natCast,← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _),← derivativeSymbol_norm_sum]
  exact ENNReal.ofReal_le_ofReal
    (Finset.single_le_sum (fun k _ => sq_nonneg
      ‖derivativeSymbol d k ξ • wholeFourier d u ξ‖) (Finset.mem_univ j))

/-- The complex inverse-Plancherel realization of the native
coordinate derivative. -/
def wholeDerivativeComplex (d : ℕ) (j : Fin d)
    (u : Field (euclidean d)) : ComplexEnergy d :=
  (Lp.fourierTransformₗᵢ (Vec d) (CVec d)).symm
    (spectralMultiplierValue volume (derivativeSymbol d j) (wholeFourier d u))

theorem wholeDerivativeComplex_spectral (d : ℕ) (j : Fin d)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    ∀ᵐ ξ ∂(volume : Measure (Vec d)),
      (Lp.fourierTransformₗᵢ (Vec d) (CVec d)
        (wholeDerivativeComplex d j u)) ξ =
        derivativeSymbol d j ξ • wholeFourier d u ξ := by
  unfold wholeDerivativeComplex
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hm := wholeDerivative_memLp d j u h
  exact spectralMultiplierValue_spec volume (derivativeSymbol d j)
    ⟨hm.toLp _,hm.coeFn_toLp⟩

/-- Energy equality of the complex reconstruction, proved before
taking any real part or converting an infinite charge to Real. -/
theorem wholeDerivativeComplex_energy (d : ℕ)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    wholeSq d 2 u = ∑ j : Fin d,
      ENNReal.ofReal (‖wholeDerivativeComplex d j u‖^2) := by
  let F (j : Fin d) : ComplexEnergy d :=
    Lp.fourierTransformₗᵢ (Vec d) (CVec d) (wholeDerivativeComplex d j u)
  have hAll : ∀ᵐ ξ ∂(volume : Measure (Vec d)), ∀ j,
      F j ξ = derivativeSymbol d j ξ • wholeFourier d u ξ :=
    ae_all_iff.mpr (fun j => wholeDerivativeComplex_spectral d j u h)
  calc
    wholeSq d 2 u = ∫⁻ ξ : Vec d, ∑ j, ENNReal.ofReal (‖F j ξ‖^2) := by
      unfold wholeSq
      apply lintegral_congr_ae
      filter_upwards [hAll] with ξ hξ
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      simp_rw [hξ]
      rw [derivativeSymbol_norm_sum]
    _ = ∑ j : Fin d, ∫⁻ ξ : Vec d, ENNReal.ofReal (‖F j ξ‖^2) :=
      lintegral_finsetSum' _ (fun j _ =>
        ((F j).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [lp2_sq_lintegral]
      simp [F]

/-- The exact domain is the intersection of the coordinate
multiplier domains. The reverse implication uses the nonnegative
finite energy sum, not a toReal conversion. -/
theorem wholeSq_finite_iff_derivative_domains (d : ℕ)
    (u : Field (euclidean d)) :
    wholeSq d 2 u < ⊤ ↔ ∀ j : Fin d,
      wholeFourier d u ∈ spectralMultiplierDomain volume (derivativeSymbol d j) := by
  constructor
  · intro h j
    have hm := wholeDerivative_memLp d j u h
    exact ⟨hm.toLp _,hm.coeFn_toLp⟩
  · intro h
    let V (j : Fin d) : ComplexEnergy d :=
      spectralMultiplierValue volume (derivativeSymbol d j) (wholeFourier d u)
    have hAll : ∀ᵐ ξ ∂(volume : Measure (Vec d)), ∀ j,
        V j ξ = derivativeSymbol d j ξ • wholeFourier d u ξ :=
      ae_all_iff.mpr (fun j => spectralMultiplierValue_spec volume
        (derivativeSymbol d j) (h j))
    have he : wholeSq d 2 u = ∑ j : Fin d, ENNReal.ofReal (‖V j‖^2) := by
      calc
        wholeSq d 2 u = ∫⁻ ξ : Vec d, ∑ j, ENNReal.ofReal (‖V j ξ‖^2) := by
          unfold wholeSq
          apply lintegral_congr_ae
          filter_upwards [hAll] with ξ hξ
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          simp_rw [hξ]
          rw [derivativeSymbol_norm_sum]
        _ = ∑ j : Fin d, ∫⁻ ξ : Vec d, ENNReal.ofReal (‖V j ξ‖^2) :=
          lintegral_finsetSum' _ (fun j _ =>
            ((V j).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal)
        _ = _ := by simp_rw [lp2_sq_lintegral]
    rw [he]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

/-- The physical real-part map, with the original Euclidean coordinate
norms retained. -/
def realifyVelocity (d : ℕ) : CVec d →L[ℝ] Vec d :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin d =>
      Complex.reCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℂ) i)))

def wholeDerivativeReal (d : ℕ) (j : Fin d)
    (u : Field (euclidean d)) : Field (euclidean d) :=
  (realifyVelocity d).compLp (wholeDerivativeComplex d j u)

/-- Borel realization on all physical energy inputs. The measure
structure is Borel on the actual L² Hilbert spaces, not a new
topology on the smooth data core. -/
theorem wholeDerivativeReal_measurable (d : ℕ) (j : Fin d)
    [MeasurableSpace (ComplexEnergy d)] [BorelSpace (ComplexEnergy d)]
    [SecondCountableTopology (ComplexEnergy d)] [StandardBorelSpace (ComplexEnergy d)]
    [MeasurableSpace.CountablySeparated (ComplexEnergy d)]
    [MeasurableSpace (Field (euclidean d))] [BorelSpace (Field (euclidean d))] :
    Measurable (wholeDerivativeReal d j) := by
  have hF : Measurable (wholeFourier d) :=
    ((Lp.fourierTransformₗᵢ (Vec d) (CVec d)).continuous.comp
      ((complexify d).compLpL 2 volume).continuous).measurable
  have hV := (spectralMultiplierValue_measurable (E:=CVec d)
    volume (derivativeSymbol d j) (derivativeSymbol_measurable d j)).comp hF
  exact ((realifyVelocity d).compLpL 2 volume).continuous.measurable.comp
    ((Lp.fourierTransformₗᵢ (Vec d) (CVec d)).symm.continuous.measurable.comp hV)

end Euclidean

#check @spectralMultiplierGraph_closed
#check @spectralMultiplierValue_measurable
#check @wholeSq_finite_iff_derivative_domains
#check @wholeDerivativeComplex_energy
#check @wholeDerivativeReal_measurable

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
