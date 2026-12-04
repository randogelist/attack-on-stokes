import Spine.Bridges.O6PeriodicMomentumModes
import ModifiedNSE.LatticeMoments
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# O6: uniform spatial Fourier tails for all smooth physical test jets

This supplies the summable Fourier majorants of the literal test
function, time derivative and spatial derivatives, uniformly on
every compact time window. The argument differentiates only the
smooth test, not the physical energy trajectory.

Reuse the native periodic coordinate derivative and the existing
dimension-independent summability theorem. Repeated differentiation
in each spatial coordinate yields a common summable envelope; the
same finite set of modes then controls any finite collection of jets.
The zero Fourier mode is included.

Remaining assembly: differentiate the time-dependent Fourier
coefficients under the integral, express the resulting vector
polynomials as finite transverse separated tests, and pass their
physical momentum integrals to the limit. No probability tightness
or compiler receipt is claimed by this candidate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicTestJets
open MeasureTheory Set Filter Function UnitAddTorus
open scoped ENNReal ContDiff Topology InnerProductSpace BigOperators ComplexConjugate
open D3_QFB.EnergyPath
open O6PeriodicWeakSpatial
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (d : ℕ)
local notation "M" => D3_QFB.EnergyPath.periodic d
local notation "X" => UnitAddTorus (Fin d)
local notation "V" => Vec d
local notation "K" => Fin d → ℤ

/-- Smoothness in the original physical translation charts. No
compactness of the derivative family is imposed as a premise. -/
def SmoothFamily {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → X → F) : Prop :=
  ∀ x, ContDiff ℝ ∞ (fun z : ℝ × V => f z.1 (M.translate x z.2))

section Smooth
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_lift (f : ℝ → X → F) (hf : SmoothFamily d f) :
    ContDiff ℝ ∞ (fun z : ℝ × V =>
      f z.1 (O3TestGeometry.quotientPoint d z.2)) := by
  let C := O3TestGeometry.periodicCover d
  have H := hf (C.q 0)
  simpa only [C.translate_eq,zero_add,C,O3TestGeometry.periodicCover] using H

theorem joint_continuous (f : ℝ → X → F) (hf : SmoothFamily d f) :
    Continuous (Function.uncurry f) :=
  ((IsOpenQuotientMap.prodMap IsOpenQuotientMap.id
    (O3TestGeometry.quotient_open d))).isQuotientMap.continuous_iff.mpr
      (smooth_lift d f hf).continuous

theorem slice_test (f : ℝ → X → F) (hf : SmoothFamily d f) (t : ℝ) :
    test M (f t) := by
  refine ⟨HasCompactSupport.of_compactSpace _,?_⟩
  intro x
  exact (hf x).comp (contDiff_const.prodMk contDiff_id)

def direction (i : Option (Fin d)) : ℝ × V :=
  match i with
  | none => (1,0)
  | some j => (0,EuclideanSpace.single j 1)

def jet (i : Option (Fin d)) (f : ℝ → X → F) (t : ℝ) (x : X) : F :=
  match i with
  | none => deriv (fun r => f r x) t
  | some j => dx M (f t) j x

/-- Both kinds of physical jet are the corresponding directional
derivatives of the same Euclidean-cover lift. -/
theorem jet_lift (f : ℝ → X → F) (hf : SmoothFamily d f)
    (i : Option (Fin d)) (z : ℝ × V) :
    jet d i f z.1 (O3TestGeometry.quotientPoint d z.2) =
      fderiv ℝ (fun p : ℝ × V =>
        f p.1 (O3TestGeometry.quotientPoint d p.2)) z (direction d i) := by
  let L : ℝ × V → F := fun p => f p.1 (O3TestGeometry.quotientPoint d p.2)
  have hL := (smooth_lift d f hf).differentiable (by simp) z
  cases i with
  | none =>
    have hd := hL.hasFDerivAt.comp_hasDerivAt
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    exact hd.deriv
  | some j =>
    let e : V := EuclideanSpace.single j 1
    have hg : HasDerivAt (fun r : ℝ => (z.1,z.2+r • e)) (0,e) 0 :=
      (hasDerivAt_const (0:ℝ) z.1).prodMk
        (by simpa only [zero_smul,add_zero] using
          ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z.2)
    have hd := hL.hasFDerivAt.comp_hasDerivAt_of_eq hg (by simp)
    simpa only [jet,direction,dx,(O3TestGeometry.periodicCover d).translate_eq,
      O3TestGeometry.periodicCover,L,e,Function.comp_def] using hd.deriv

/-- Iteration does not require any extra assumption on the test. -/
theorem jet_smooth (f : ℝ → X → F) (hf : SmoothFamily d f)
    (i : Option (Fin d)) : SmoothFamily d (jet d i f) := by
  intro x
  let C := O3TestGeometry.periodicCover d
  obtain ⟨y,rfl⟩ := C.openQuotient.surjective x
  have hl := smooth_lift d f hf
  let L : ℝ × V → F := fun z => f z.1 (C.q z.2)
  have hd : ContDiff ℝ ∞ (fun z : ℝ × V => fderiv ℝ L z (direction d i)) :=
    ((contDiff_infty_iff_fderiv.mp hl).2).clm_apply contDiff_const
  have ha : ContDiff ℝ ∞ (fun z : ℝ × V => (z.1,y+z.2)) :=
    contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  apply (hd.comp ha).congr
  intro z
  change _ = jet d i f z.1 (M.translate (C.q y) z.2)
  rw [C.translate_eq]
  exact (jet_lift d f hf i (z.1,y+z.2)).symm

def iterateSpace (i : Fin d) : ℕ → (ℝ → X → F) → ℝ → X → F
  | 0,f => f
  | n+1,f => jet d (some i) (iterateSpace i n f)

theorem iterateSpace_smooth (f : ℝ → X → F) (hf : SmoothFamily d f)
    (i : Fin d) (n : ℕ) : SmoothFamily d (iterateSpace d i n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact jet_smooth d _ ih (some i)

end Smooth

section Coefficients

def coeff (f : ℝ → X → ℝ) (t : ℝ) (k : K) : ℂ :=
  scalarCoeff d (f t) k

/-- Every iterated spatial test derivative has its exact multiplier,
with the native unit-torus normalization. -/
theorem iterate_coeff (f : ℝ → X → ℝ) (hf : SmoothFamily d f)
    (i : Fin d) (n : ℕ) (t : ℝ) (k : K) :
    coeff d (iterateSpace d i n f) t k =
      (sigma d i k)^n * coeff d f t k := by
  induction n with
  | zero => simp [iterateSpace]
  | succ n ih =>
    change scalarCoeff d (dx M (iterateSpace d i n f t) i) k = _
    rw [scalarCoeff_dx d _ (slice_test d _
      (iterateSpace_smooth d f hf i n) t) i k]
    change sigma d i k * coeff d (iterateSpace d i n f) t k = _
    rw [ih,pow_succ]
    ring

/-- A single compact-window bound for every frequency of one smooth
scalar test. Haar mass one is used here. -/
theorem coefficient_uniform_bound (f : ℝ → X → ℝ) (hf : SmoothFamily d f)
    (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ k : K, ‖coeff d f t k‖ ≤ C := by
  obtain ⟨c,hc⟩ :=
    ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod
      (isCompact_univ : IsCompact (univ : Set X))).exists_bound_of_continuousOn
        (joint_continuous d f hf).continuousOn
  refine ⟨max c 0,le_max_right _ _,?_⟩
  intro t ht k
  unfold coeff scalarCoeff mFourierCoeff
  have h : ∀ᵐ y ∂(volume : Measure X),
      ‖mFourier (-k) y • (f t y : ℂ)‖ ≤ max c 0 := by
    apply ae_of_all
    intro y
    rw [norm_smul,Complex.norm_real]
    have hchar := (mFourier (-k)).norm_coe_le_norm y
    rw [mFourier_norm] at hchar
    have hv : ‖f t y‖ ≤ c := hc (show (t,y)∈Icc (0:ℝ) T ×ˢ univ
      from ⟨ht,mem_univ _⟩)
    exact (mul_le_of_le_one_left (norm_nonneg _) hchar).trans
      (hv.trans (le_max_left _ _))
  have H := norm_integral_le_of_norm_le_const h
  simpa [Measure.real_def] using H

theorem sigma_norm (i : Fin d) (k : K) :
    ‖sigma d i k‖ = 2*Real.pi*|(k i:ℝ)| := by
  unfold sigma
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]

/-- Uniform power decay follows from the actual higher physical
derivatives on the compact time-space slab. No differentiability
of the solution or time-dependent choice of Fourier bounds is used. -/
theorem uniform_power_bound (f : ℝ → X → ℝ) (hf : SmoothFamily d f)
    (m : ℕ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ k : K,
      (1+∑ i : Fin d, |(k i:ℝ)|^m)*‖coeff d f t k‖ ≤ C := by
  obtain ⟨C0,hC0,h0⟩ := coefficient_uniform_bound d f hf T
  choose C hC hCi using fun i : Fin d =>
    coefficient_uniform_bound d (iterateSpace d i m f)
      (iterateSpace_smooth d f hf i m) T
  refine ⟨C0+∑ i,C i,add_nonneg hC0 (Finset.sum_nonneg fun i _ => hC i),?_⟩
  intro t ht k
  rw [add_mul,one_mul,Finset.sum_mul]
  apply add_le_add (h0 t ht k)
  apply Finset.sum_le_sum
  intro i _
  have h := hCi i t ht k
  rw [iterate_coeff d f hf i m t k,norm_mul,norm_pow,sigma_norm] at h
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hbase : |(k i:ℝ)| ≤ 2*Real.pi*|(k i:ℝ)| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hbase m) (norm_nonneg _)).trans h

/-- A summable majorant independent of time on the entire finite
window, derived with the same arbitrary-dimensional lattice-moment
summability as the original smooth datum Fourier synthesis. -/
theorem summable_envelope (f : ℝ → X → ℝ) (hf : SmoothFamily d f)
    (T : ℝ) :
    ∃ b : K → ℝ, Summable b ∧ (∀ k,0≤b k) ∧
      ∀ t ∈ Icc 0 T, ∀ k, ‖coeff d f t k‖ ≤ b k := by
  obtain ⟨C,hC,h⟩ := uniform_power_bound d f hf (d+1) T
  let den (k : K) := 1+∑ i : Fin d,|(k i:ℝ)|^(d+1)
  have denpos (k : K) : 0<den k :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) _)
  let b (k : K) := C/den k
  have bn (k : K) : 0≤b k := div_nonneg hC (denpos k).le
  have bs : Summable b := by
    let a (k : K) : ℂ := (b k:ℂ)
    have ha (k : K) :
        (1+∑ i : Fin d, |(k i:ℝ)|^(0+(d+1)))*‖a k‖ ≤ C := by
      change den k * ‖(b k:ℂ)‖ ≤ C
      rw [Complex.norm_real,Real.norm_of_nonneg (bn k)]
      dsimp only [b]
      rw [mul_comm,div_mul_cancel₀ _ (denpos k).ne']
    have H := ModifiedNSE.LatticeMoments.moment_summable_of_power_bound a 0 C ha
    have eq (k : K) : ModifiedNSE.LatticeMoments.wienerWeight 0 k * ‖a k‖ = b k := by
      simp [ModifiedNSE.LatticeMoments.wienerWeight,a,Real.norm_of_nonneg (bn k)]
    exact H.congr eq
  refine ⟨b,bs,bn,?_⟩
  intro t ht k
  apply (le_div_iff₀ (denpos k)).mpr
  rw [mul_comm]
  exact h t ht k

/-- Every continuous scalar slice is the sum of its literal Fourier
series in the uniform topology. The convergence is uniform in
time whenever the common summable envelope is supplied. -/
theorem uniform_partial_sums (f : ℝ → X → ℝ) (hf : SmoothFamily d f)
    (T : ℝ) (ε : ℝ) (he : 0<ε) :
    ∃ S : Finset K, ∀ A : Finset K, S⊆A → ∀ t∈Icc 0 T,∀ y : X,
      ‖(∑ k ∈ A,coeff d f t k • mFourier k y)-(f t y:ℂ)‖ ≤ ε := by
  classical
  obtain ⟨b,bs,bn,hb⟩ := summable_envelope d f hf T
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp bs (ε/2) (by linarith)
  refine ⟨S,?_⟩
  intro A hSA t ht y
  let F : C(X,ℂ) :=
    ⟨fun z => (f t z:ℂ),Complex.continuous_ofReal.comp
      (test_continuous d (f t) (slice_test d f hf t))⟩
  have hsum : Summable (fun k : K => coeff d f t k) :=
    Summable.of_norm_bounded bs (hb t ht)
  have hseries := hasSum_mFourier_series_apply_of_summable
    (f:=F) (show Summable (mFourierCoeff F) from hsum) y
  change HasSum (fun k : K => coeff d f t k • mFourier k y) (f t y:ℂ) at hseries
  let p (A : Finset K) : ℂ := ∑ k ∈ A,coeff d f t k • mFourier k y
  have hlim : Tendsto (fun J : Finset K => ‖p A-p J‖) atTop
      (𝓝 ‖p A-(f t y:ℂ)‖) :=
    (tendsto_const_nhds.sub hseries).norm
  have hbnd : ∀ᶠ J : Finset K in atTop, ‖p A-p J‖ ≤ ε := by
    filter_upwards [eventually_ge_atTop A] with J hAJ
    have hd : Disjoint (J \ A) S := by
      apply Finset.disjoint_left.mpr
      intro k hk hkS
      exact (Finset.mem_sdiff.mp hk).2 (hSA hkS)
    have hsmall := hS (J \ A) hd
    have hdecomp : p J = p A + ∑ k ∈ J \ A,coeff d f t k • mFourier k y := by
      dsimp only [p]
      have e := Finset.sum_sdiff (f:=fun k => coeff d f t k • mFourier k y) hAJ
      exact e.symm.trans (add_comm _ _)
    rw [hdecomp,show p A-(p A+∑ k ∈ J \ A,coeff d f t k • mFourier k y) =
      -(∑ k ∈ J \ A,coeff d f t k • mFourier k y) by abel,norm_neg]
    calc
      _ ≤ ∑ k ∈ J \ A, ‖coeff d f t k • mFourier k y‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ J \ A,b k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul]
        have hchar := (mFourier k).norm_coe_le_norm y
        rw [mFourier_norm] at hchar
        exact (mul_le_of_le_one_right (norm_nonneg _) hchar).trans (hb t ht k)
      _ ≤ ε := by
        have hn : 0≤∑ k ∈ J \ A,b k := Finset.sum_nonneg fun k _ => bn k
        rw [Real.norm_of_nonneg hn] at hsmall
        linarith
  exact le_of_tendsto hlim hbnd

/-- The finite set can be chosen simultaneously for any finite
collection of scalar spacetime jets. In particular use the components
of the test, its time derivative and every spatial derivative. -/
theorem simultaneous_jets {ι : Type*} [Fintype ι]
    (f : ι → ℝ → X → ℝ) (hf : ∀ j, SmoothFamily d (f j))
    (T ε : ℝ) (he : 0<ε) :
    ∃ S : Finset K, ∀ A : Finset K, S⊆A →
      ∀ j t, t∈Icc 0 T → ∀ y : X,
        ‖(∑ k ∈ A,coeff d (f j) t k • mFourier k y)-(f j t y:ℂ)‖ ≤ ε := by
  classical
  choose S hS using fun j => uniform_partial_sums d (f j) (hf j) T ε he
  refine ⟨Finset.univ.biUnion S,?_⟩
  intro A hA j t ht y
  exact hS j A ((Finset.subset_biUnion_of_mem S (Finset.mem_univ j)).trans hA) t ht y

end Coefficients

/-- Literal componentwise family of the value, time derivative and
all spatial derivatives of an arbitrary native weak momentum test. -/
def testJet (φ : ℝ → X → V) (j : Fin d) (i : Option (Option (Fin d)))
    (t : ℝ) (y : X) : ℝ :=
  match i with
  | none => φ t y j
  | some dir => (jet d dir φ t y) j

theorem testJet_smooth (φ : ℝ → X → V) (hφ : weakTest M φ)
    (j : Fin d) (i : Option (Option (Fin d))) :
    SmoothFamily d (testJet d φ j i) := by
  have hf : SmoothFamily d φ := hφ.2.1
  cases i with
  | none =>
    intro x
    exact (EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff.comp (hf x)
  | some dir =>
    intro x
    exact (EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff.comp
      (jet_smooth d φ hf dir x)

theorem native_test_jet_exhaustion (φ : ℝ → X → V) (hφ : weakTest M φ)
    (T ε : ℝ) (he : 0<ε) :
    ∃ S : Finset K, ∀ A : Finset K, S⊆A →
      ∀ (j : Fin d) (i : Option (Option (Fin d))) t,
        t∈Icc 0 T → ∀ y : X,
          ‖(∑ k ∈ A,coeff d (testJet d φ j i) t k • mFourier k y)-
            (testJet d φ j i t y:ℂ)‖ ≤ ε := by
  obtain ⟨S,hS⟩ := simultaneous_jets d
    (fun p : Fin d × Option (Option (Fin d)) => testJet d φ p.1 p.2)
    (fun p => testJet_smooth d φ hφ p.1 p.2) T ε he
  exact ⟨S,fun A hA j i t ht y => hS A hA (j,i) t ht y⟩

#check @uniform_power_bound
#check @summable_envelope
#check @uniform_partial_sums
#check @native_test_jet_exhaustion

end
end AttackOnStokes.Bridges.O6PeriodicTestJets
