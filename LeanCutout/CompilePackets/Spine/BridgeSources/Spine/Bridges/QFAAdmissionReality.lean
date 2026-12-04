import Spine.Bridges.QFAAdmissionEuclideanTriadSwap
import Spine.Bridges.EuclideanSobolev

/-!
# O1/M3: native spectral reality and the physical signed triad

Use the retained scalar EuclideanSobolev.real_iff_hermitian theorem
and commute each genuine complex coordinate projection with the
native vector L2 Fourier transform. No new spectral realization
or replacement of the weak path is introduced.

The vector-to-scalar Fourier adapter is proved first on Schwartz
functions by moving the complex-linear projection through the
Bochner integral, then on L2 by density and continuity. This
avoids any assumption that the physical L2 velocity is in L1.

Combining the resulting native Hermitian symmetry with the earlier
literal weak-divergence Fourier identity removes both spectral
constraint premises from the receiving triad-swap endpoint.
This is source preparation, not a native compiler receipt.
The momentum calibration and temporal all-high depletion remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.QFAAdmissionReality

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology SchwartzMap FourierTransform ComplexConjugate InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient QFAAdmissionO1 QFAAdmissionTransverse
open QFAAdmissionEuclideanTriadSwap QFAAdmissionMixedCascade

noncomputable section

abbrev ScalarL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Vec d))
abbrev VectorTest (d : ℕ) := 𝓢(Vec d,CVec d)

def coordinate {d : ℕ} (i : Fin d) : CVec d →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Fin d => ℂ) i

@[simp] theorem coordinate_apply {d : ℕ} (i : Fin d) (v : CVec d) :
    coordinate i v = v i := rfl

/-- Literal Schwartz Fourier transformation commutes with complex
linear coordinate readout. -/
theorem fourier_postcomp {d : ℕ} (f : VectorTest d)
    (P : CVec d →L[ℂ] ℂ) :
    (𝓕 (f.postcompCLM P) : 𝓢(Vec d,ℂ)) =
      (𝓕 f : VectorTest d).postcompCLM P := by
  apply SchwartzMap.ext
  intro k
  change (∫ x : Vec d, Real.fourierChar (-inner ℝ x k) • P (f x)) =
    P (∫ x : Vec d, Real.fourierChar (-inner ℝ x k) • f x)
  rw [← P.integral_comp_comm ((Real.fourierIntegral_convergent_iff k).2 f.integrable)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [Circle.smul_def,map_smul]

theorem postcomp_toLp {d : ℕ} (P : CVec d →L[ℂ] ℂ) (f : VectorTest d) :
    P.compLp (f.toLp 2 volume) = (f.postcompCLM P).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [P.coeFn_compLp (f.toLp 2 volume),
    f.coeFn_toLp 2 volume,(f.postcompCLM P).coeFn_toLp 2 volume] with x h hf hp
  rw [h,hf,hp]
  rfl

/-- The same identity on the native vector L2 Plancherel realization.
The density argument concerns the closed equality set of continuous
maps; it does not approximate a divergent L1 Fourier integral. -/
theorem coordinate_fourier {d : ℕ} (P : CVec d →L[ℂ] ℂ) (b : CL2 d) :
    P.compLp (𝓕 b : CL2 d) = (𝓕 (P.compLp b) : ScalarL2 d) := by
  apply DenseRange.induction_on
    (p:=fun f : CL2 d => P.compLp (𝓕 f : CL2 d) =
      (𝓕 (P.compLp f) : ScalarL2 d))
    (SchwartzMap.denseRange_toLpCLM
      (E:=Vec d) (F:=CVec d) (p:=2) (μ:=volume) ENNReal.ofNat_ne_top) b
  · exact isClosed_eq
      ((P.compLpL 2 volume).continuous.comp
        (Lp.fourierTransformₗᵢ (Vec d) (CVec d)).continuous)
      ((Lp.fourierTransformₗᵢ (Vec d) ℂ).continuous.comp
        (P.compLpL 2 volume).continuous)
  intro f
  change P.compLp (𝓕 (f.toLp 2 volume) : CL2 d) =
    (𝓕 (P.compLp (f.toLp 2 volume)) : ScalarL2 d)
  rw [SchwartzMap.toLp_fourier_eq,
    postcomp_toLp P (𝓕 f : VectorTest d),postcomp_toLp P f,
    SchwartzMap.toLp_fourier_eq,fourier_postcomp f P]

/-- Every coordinate of the original complexified physical L2 field
is real almost everywhere. -/
theorem physical_coordinate_real {d : ℕ} (u : Field (euclidean d)) (i : Fin d) :
    ∀ᵐ x : Vec d ∂volume,
      conj ((coordinate i).compLp ((complexify d).compLp u) x) =
        (coordinate i).compLp ((complexify d).compLp u) x := by
  filter_upwards [(coordinate i).coeFn_compLp ((complexify d).compLp u),
    (complexify d).coeFn_compLp u] with x h hc
  rw [h,hc]
  change conj (u x i : ℂ) = (u x i : ℂ)
  exact Complex.conj_ofReal _

theorem wholeFourier_coordinate_ae {d : ℕ} (u : Field (euclidean d)) (i : Fin d) :
    (fun k : Vec d => (𝓕 ((coordinate i).compLp ((complexify d).compLp u)) :
      ScalarL2 d) k) =ᵐ[volume] fun k => wholeFourier d u k i := by
  let c : CL2 d := (complexify d).compLp u
  have h := (coordinate i).coeFn_compLp (𝓕 c : CL2 d)
  rw [coordinate_fourier (coordinate i) c] at h
  exact h

/-- The scalar Hermitian theorem applies to each literal coordinate,
including the pullback of its exceptional set by reflection. -/
theorem wholeFourier_coordinate_reality {d : ℕ} (u : Field (euclidean d)) (i : Fin d) :
    ∀ᵐ k : Vec d ∂volume, wholeFourier d u (-k) i =
      conj (wholeFourier d u k i) := by
  let c : ScalarL2 d := (coordinate i).compLp ((complexify d).compLp u)
  have hr : ∀ᵐ x : Vec d ∂volume, conj (c x)=c x :=
    physical_coordinate_real u i
  have he := (EuclideanSobolev.real_iff_hermitian c).mp hr
  have h := wholeFourier_coordinate_ae u i
  have hn := (Measure.measurePreserving_neg (volume : Measure (Vec d))).quasiMeasurePreserving.ae h
  filter_upwards [he,h,hn] with k hk h0 h1
  change conj ((𝓕 c : ScalarL2 d) (-k)) = (𝓕 c : ScalarL2 d) k at hk
  change (𝓕 c : ScalarL2 d) k = wholeFourier d u k i at h0
  change (𝓕 c : ScalarL2 d) (-k) = wholeFourier d u (-k) i at h1
  rw [h1,h0] at hk
  simpa only [Complex.conj_conj] using congrArg (fun z : ℂ => conj z) hk

/-- Native spectral reality, not an external admissibility premise.
All finite spatial dimensions use the same physical Fourier field. -/
theorem wholeFourier_reality {d : ℕ} (u : Field (euclidean d)) :
    ∀ᵐ k : Vec d ∂volume, wholeFourier d u (-k) =
      FourierProjection.conjugate d (wholeFourier d u k) := by
  filter_upwards [ae_all_iff.mpr (fun i => wholeFourier_coordinate_reality u i)] with k h
  apply PiLp.ext
  intro i
  rw [FourierProjection.conjugate_apply]
  exact h i

/-- The original physical weak trajectory has a skew signed triad
density at every nonnegative time, in product-volume a.e. sense. -/
theorem native_transfer_swap {d : ℕ} {ν : ℝ} {a : Field (euclidean d)}
    (p : LHPath (euclidean d) ν a) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂pairVolume d,
      transfer (wholeFourier d (p.1 t)) (swapTriad d x) =
        -transfer (wholeFourier d (p.1 t)) x :=
  transfer_swap_ae (wholeFourier d (p.1 t))
    (wholeFourier_reality (p.1 t)) (path_fourier_transverse p ht)

/-- Exact all-high signed cap-difference identity for the native
physical spectrum, with no supplied reality or transversality premise.
The nonlinear PDE work readout and temporal estimate remain separate. -/
theorem native_cap_difference_allHigh {d : ℕ} {ν : ℝ} {a : Field (euclidean d)}
    (p : LHPath (euclidean d) ν a) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) {K L : ℝ} (hL : 0 ≤ L) :
    let U := ({x : Pair d | allHigh d K x} : Set (Pair d)).indicator
      (transfer (wholeFourier d (p.1 t)))
    Integrable (fun x => (1/2:ℝ)*(cap m L (radius x.1)-
      cap m L (radius (x.1-x.2)))*U x) (pairVolume d) ∧
    (∫ x, (1/2:ℝ)*(cap m L (radius x.1)-cap m L (radius (x.1-x.2)))*U x
      ∂pairVolume d) = ∫ x, capCoefficient m L x*U x ∂pairVolume d :=
  cap_difference_allHigh (wholeFourier d (p.1 t)) m hL
    (wholeFourier_reality (p.1 t)) (path_fourier_transverse p ht)

#check @coordinate_fourier
#check @wholeFourier_reality
#check @native_transfer_swap
#check @native_cap_difference_allHigh

end
end AttackOnStokes.Bridges.QFAAdmissionReality
