import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCompactTest

/-!
# A finite prime-statistic test for each object

At an unbounded set of odd arguments it suffices to find one compact
test whose prime statistic is large enough at arbitrarily large prime
cutoffs. There is no uniformity requirement between objects or anchors.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

variable {ι : Type} {Z : ι → ℂ → Prop}

/-- Only the reconstruction of the displayed countable set of tests is needed. -/
structure OddReconstruction (Z : ι → ℂ → Prop) where
  adapter : GlobalPLSIAdapter Z
  decomposition : ∀ i j, ResolventDecomposition (adapter.data i) (oddAnchor j)
  prime : ι → ℕ → TestFunction → ℝ
  limit : ∀ i j N, Tendsto (fun X => prime i X (oddTest j N)) atTop
    (𝓝 (testIntegral (adapter.data i) j N))

/-- The project family reconstruction supplies all the needed limits. -/
def fromAHVRPNT {G : GlobalPLSIAdapter Z} {A : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G A P)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j)) :
    OddReconstruction Z where
  adapter := G
  decomposition := dec
  prime := E.primeStatistic
  limit := fun i j N => AHVRPNT_FAMILY_RECONSTRUCTION E i (oddTest j N)

def PrimeBound (D : PoissonLelong.Datum) (p : ℕ → TestFunction → ℝ) : Prop :=
  ∃ᶠ j in atTop, ∃ N : ℕ, ∃ᶠ X in atTop,
    oddAnchor j * (fullResolvent D (oddAnchor j) - p X (oddTest j N)) ≤ 1

private theorem close_bound {b r a : ℝ} {f : ℕ → ℝ}
    (ht : Tendsto f atTop (𝓝 a))
    (hf : ∃ᶠ X in atTop, b * (r - f X) ≤ 1) : b * (r - a) ≤ 1 := by
  by_contra! h
  have he : ∀ᶠ X in atTop, 1 < b * (r - f X) :=
    ((tendsto_const_nhds.sub ht).const_mul b).eventually (Ioi_mem_nhds h)
  obtain ⟨X,hX,hX'⟩ := (hf.and_eventually he).exists
  exact hX'.not_ge hX

theorem OddReconstruction.iff_prime (W : OddReconstruction Z) (i : ι) :
    (∀ s, Z i s → s.re = (1:ℝ)/2) ↔ PrimeBound (W.adapter.data i) (W.prime i) := by
  let D := W.adapter.data i
  let M := movingReadout W.adapter i oddAnchor_grows (W.decomposition i)
  constructor
  · intro h
    refine (Eventually.of_forall ?_).frequently
    intro j
    have hz : axisKernel (oddAnchor j) =ᵐ[M.divisor] (fun _ => 0) := by
      filter_upwards [M.support] with p hp
      obtain ⟨s,hs,he⟩ := hp
      simp [axisKernel,he,h s hs]
    have he : fullResolvent D (oddAnchor j) - criticalResolvent D (oddAnchor j) = 0 :=
      (M.gap j).trans ((MeasureTheory.integral_congr_ae hz).trans (by simp))
    have ht : Tendsto (fun N => oddAnchor j *
        (fullResolvent D (oddAnchor j) - testIntegral D j N)) atTop (𝓝 0) := by
      have ht' : Tendsto (fun N => oddAnchor j *
          (fullResolvent D (oddAnchor j) - testIntegral D j N)) atTop
          (𝓝 (oddAnchor j * (fullResolvent D (oddAnchor j) - criticalResolvent D (oddAnchor j)))) :=
        (tendsto_const_nhds.sub (testIntegral_tendsto (W.decomposition i j))).const_mul _
      rwa [he, mul_zero] at ht'
    obtain ⟨N,hN⟩ := (ht.eventually (Iio_mem_nhds zero_lt_one)).exists
    refine ⟨N, ?_⟩
    have hp : Tendsto (fun X => oddAnchor j *
        (fullResolvent D (oddAnchor j) - W.prime i X (oddTest j N))) atTop
        (𝓝 (oddAnchor j * (fullResolvent D (oddAnchor j) - testIntegral D j N))) :=
      (tendsto_const_nhds.sub (W.limit i j N)).const_mul _
    exact ((hp.eventually (Iio_mem_nhds hN)).mono fun _ hx => le_of_lt hx).frequently
  · intro h
    apply M.iff_sparse.mpr
    refine h.mono ?_
    rintro j ⟨N,hN⟩
    have hb := close_bound (W.limit i j N) hN
    exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (testIntegral_le (W.decomposition i j) N) _)
      (oddAnchor_pos j).le) hb

#print axioms fromAHVRPNT
#print axioms OddReconstruction.iff_prime

end Secondgen.Admission.OddURH

end
