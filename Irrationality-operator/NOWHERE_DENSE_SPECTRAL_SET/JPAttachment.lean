import NOWHERE_DENSE_SPECTRAL_SET.DLUniformity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! General compact-probability JP receiver. Canonical DL digit
frequencies are deliberately not imposed. The exact spectral function
condition forces orthogonality itself; the only literature CXs are
the JP criterion and the uniformity result when using general AC laws. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter Complex
open scoped ENNReal InnerProductSpace BigOperators Topology

theorem NDS_literatureFourier_zero {d : ℕ} (μ : Measure (X d))
    (hμ : μ univ = 1) : literatureFourier μ 0 = 1 := by
  simp [literatureFourier,exponentialCharacter,measureReal_def,hμ]

/-- Q=1 at every frequency in the proposed spectrum already implies
all off-diagonal Fourier coefficients vanish. -/
theorem NDS_JP_orthogonal_of_Q {d : ℕ} (μ : Measure (X d)) (Λ : Set (X d))
    (hμ : μ univ = 1)
    (hQ : ∀ t : X d, JP_spectralFunction μ Λ t = 1) :
    literatureOrthogonal μ Λ := by
  classical
  intro a ha b hb hab
  let i : Λ := ⟨a,ha⟩
  let j : Λ := ⟨b,hb⟩
  have hij : i ≠ j := fun h => hab (congrArg Subtype.val h)
  let v : Λ → ℝ := fun ξ => ‖literatureFourier μ (a-ξ.1)‖^2
  have hv : ∑' ξ : Λ, v ξ = 1 := hQ a
  have hsum : Summable v := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at hv
    norm_num at hv
  have hvi : v i = 1 := by
    simp [v,i,NDS_literatureFourier_zero μ hμ]
  have hbound := hsum.sum_le_tsum {i,j} (fun x _ => sq_nonneg (‖literatureFourier μ (a-x.1)‖))
  rw [hv,Finset.sum_pair hij] at hbound
  change v i + v j ≤ 1 at hbound
  rw [hvi] at hbound
  have hzero : v j = 0 := by
    have hnon : 0 ≤ v j := sq_nonneg _
    linarith
  change ‖literatureFourier μ (a-b)‖^2 = 0 at hzero
  have hnorm : ‖literatureFourier μ (a-b)‖ = 0 := by
    nlinarith [norm_nonneg (literatureFourier μ (a-b))]
  exact norm_eq_zero.mp hnorm

/-- The topological support formula used in the literature declarations
is closed and lies in any closed full-measure set. -/
theorem NDS_literatureSupport_closed {d : ℕ} (μ : Measure (X d)) :
    IsClosed (literatureSupport μ) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hn : ¬ (∀ U : Set (X d), IsOpen U → x ∈ U → μ U ≠ 0) := hx
  push_neg at hn
  obtain ⟨U,hU,hxU,hzero⟩ := hn
  exact Filter.mem_of_superset (hU.mem_nhds hxU)
    (fun y hy hs => hs U hU hy hzero)

theorem NDS_literatureSupport_subset {d : ℕ} (μ : Measure (X d))
    {K : Set (X d)} (hK : IsClosed K) (hfull : ∀ᵐ x ∂μ, x ∈ K) :
    literatureSupport μ ⊆ K := by
  intro x hx
  by_contra hn
  have hz : μ Kᶜ = 0 := by
    rw [ae_iff] at hfull
    exact hfull
  exact hx Kᶜ hK.isOpen_compl hn hz

/-- Direct general JP capstone: the only analytic input beyond
literature is the scalar spectral-function identity on a constructed
AC compact-nowhere-dense probability. No separate orthogonality,
uniform density, Hadamard, or L² transport hypotheses. -/
theorem NDS_remote_from_JP_AC {d : ℕ} (hd : 2 ≤ d) (J : CX_JP)
    (U : CX_DL_uniformity) (μ : Measure (X d)) (Λ K : Set (X d))
    (hμ : μ univ = 1) (hK : IsCompact K) (hn : IsNowhereDense K)
    (ha : μ ≪ volume) (hfull : ∀ᵐ x ∂μ, x ∈ K)
    (hQ : ∀ t : X d, JP_spectralFunction μ Λ t = 1) : RemoteEndpoint := by
  have hc : IsCompact (literatureSupport μ) :=
    hK.of_isClosed_subset (NDS_literatureSupport_closed μ)
      (NDS_literatureSupport_subset μ hK.isClosed hfull)
  have ho := NDS_JP_orthogonal_of_Q μ Λ hμ hQ
  have hs := (J d μ Λ hμ hc ho).mpr hQ
  exact NDS_remote_of_DL_AC hd U μ Λ K hK hn ha hfull hs

#print axioms NDS_JP_orthogonal_of_Q
#print axioms NDS_literatureSupport_closed
#print axioms NDS_literatureSupport_subset
#print axioms NDS_remote_from_JP_AC

end NowhereDenseSpectralNative
