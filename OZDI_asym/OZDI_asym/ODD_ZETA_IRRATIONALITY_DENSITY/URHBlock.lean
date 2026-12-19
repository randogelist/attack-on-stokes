import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBlockTest
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFactorGap

/-!
# One compact prime test per finite prefix of odd anchors

The statistic can be evaluated directly on the combined compact test
or assembled from the individual prime evaluations. The two definitions
are kept separate. No linearity of the family's statistic is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

def logMoment (Q : ℕ → ℝ) (n : ℕ) : ℝ :=
  logAverage (fun j => oddAnchor j * Q j) n

theorem logMoment_sub (Q T : ℕ → ℝ) (n : ℕ) :
    logMoment Q n - logMoment T n =
      logAverage (fun j => oddAnchor j * (Q j - T j)) n := by
  unfold logMoment logAverage OZDIAsym.LogarithmicDensity.mean
  simp only [mul_sub, sub_div, Finset.sum_sub_distrib]

/-- At each successful length, one support radius is fixed before the
unbounded sequence of prime cutoffs. The comparison is signed. -/
def BlockBound (Q : ℕ → ℝ) (P : ℕ → ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ N : ℕ, ∃ᶠ X in atTop, logMoment Q n - P n N X ≤ c

def mixedPrime (p : ℕ → TestFunction → ℝ) (n N X : ℕ) : ℝ :=
  p X (blockTest n N)

def summedPrime (p : ℕ → TestFunction → ℝ) (n N X : ℕ) : ℝ :=
  logMoment (fun j => p X (oddTest j N)) n

/-- Only the displayed block limits will enter the equivalence. -/
def BlockLimit (D : PoissonLelong.Datum) (P : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n N, Tendsto (P n N) atTop
    (𝓝 (logMoment (fun j => testIntegral D j N) n))

theorem logMoment_limit {F : ℕ → ℕ → ℝ} {Q : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun k => F k j) atTop (𝓝 (Q j))) (n : ℕ) :
    Tendsto (fun k => logMoment (F k) n) atTop (𝓝 (logMoment Q n)) :=
  logAverage_fixed_limit (F := fun k j => oddAnchor j * F k j)
    (f := fun j => oddAnchor j * Q j) (fun j => (h j).const_mul (oddAnchor j)) n

/-- Ordered limits. The prefix length is fixed before choosing the
support radius and then the common prime cutoff. -/
theorem block_success {Q T : ℕ → ℝ} {z : ℕ → ℕ → ℝ} {P : ℕ → ℕ → ℕ → ℝ}
    (hX : ∀ n N, Tendsto (P n N) atTop (𝓝 (logMoment (z N) n)))
    (hN : ∀ j, Tendsto (fun N => z N j) atTop (𝓝 (T j)))
    (h : Tendsto (fun j => oddAnchor j * (Q j - T j)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ X in atTop, logMoment Q n - P n N X < c := by
  have ha : ∀ᶠ n in atTop, logMoment Q n - logMoment T n < c := by
    simp_rw [logMoment_sub]
    exact (logAverage_tendsto h).eventually (Iio_mem_nhds hc)
  filter_upwards [ha] with n hn
  have hb : ∀ᶠ N in atTop, logMoment Q n - logMoment (z N) n < c :=
    (tendsto_const_nhds.sub (logMoment_limit (F := z) hN n)).eventually (Iio_mem_nhds hn)
  filter_upwards [hb] with N hN'
  exact (tendsto_const_nhds.sub (hX n N)).eventually (Iio_mem_nhds hN')

theorem blockBound_of_success {Q : ℕ → ℝ} {P : ℕ → ℕ → ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ X in atTop, logMoment Q n - P n N X < c) :
    BlockBound Q P c := by
  unfold BlockBound
  refine (h.mono ?_).frequently
  intro n hn
  obtain ⟨N,hN⟩ := hn.exists
  exact ⟨N,(hN.mono fun _ hX => hX.le).frequently⟩

/-- Each prefix uses the principal prime-moment theorem on one test. -/
theorem principal_block_limit (n N : ℕ) :
    Tendsto (mixedPrime principalMomentPNT.primeStatistic n N) atTop
      (𝓝 (logMoment (fun j => principalMomentPNT.zeroStatistic (oddTest j N)) n)) := by
  have ht := principalMomentPNT.reconstruction (blockTest n N)
  rw [principal_block_statistic] at ht
  exact ht

theorem principal_block_estimate (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ᶠ X in atTop, logMoment principalReading n -
      mixedPrime principalMomentPNT.primeStatistic n N X < ε := by
  have ht := logMoment_limit
    (F := fun N j => principalMomentPNT.zeroStatistic (oddTest j N))
    (Q := principalReading) principal_response_limit n
  have hb : ∀ᶠ N in atTop, logMoment principalReading n -
      logMoment (fun j => principalMomentPNT.zeroStatistic (oddTest j N)) n < ε :=
    (tendsto_const_nhds.sub ht).eventually
      (Iio_mem_nhds (show logMoment principalReading n - logMoment principalReading n < ε by
        rwa [sub_self]))
  filter_upwards [hb] with N hn
  exact (tendsto_const_nhds.sub (principal_block_limit n N)).eventually (Iio_mem_nhds hn)

variable {ι : Type} {Z : ι → ℂ → Prop}

/-- Pointwise reconstruction of the original odd tests suffices for
the sum of evaluations at a common cutoff. -/
theorem OddReconstruction.summed_limit (W : OddReconstruction Z) (i : ι) :
    BlockLimit (W.adapter.data i) (summedPrime (W.prime i)) := by
  intro n N
  exact logMoment_limit (F := fun X j => W.prime i X (oddTest j N))
    (Q := fun j => testIntegral (W.adapter.data i) j N) (fun j => W.limit i j N) n

/-- Full compact-test reconstruction supplies a *single* evaluation. -/
theorem mixed_limit {G : GlobalPLSIAdapter Z} {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P) (i : ι)
    (dec : ∀ j, ResolventDecomposition (G.data i) (oddAnchor j)) :
    BlockLimit (G.data i) (mixedPrime (E.primeStatistic i)) := by
  intro n N
  have ht := AHVRPNT_FAMILY_RECONSTRUCTION E i (blockTest n N)
  rw [blockTest_integral dec] at ht
  exact ht

/-- First freeze n and N. The compact tests are minorants, so a good
finite prime comparison bounds the signed average of the factor gap. -/
theorem blockBound_transfer (G : GlobalPLSIAdapter Z) (i : ι)
    (L : Factorization (G.data i))
    (dec : ∀ j, ResolventDecomposition (G.data i) (oddAnchor j))
    {P : ℕ → ℕ → ℕ → ℝ} (lim : BlockLimit (G.data i) P)
    {c : ℝ} (h : BlockBound (factorTerm L.factor) P c) :
    ∃ᶠ n in atTop, logAverage (adapterFactorGap G i L) n ≤ c := by
  unfold BlockBound at h
  refine h.mono ?_
  rintro n ⟨N,hN⟩
  let T := fun j => testIntegral (G.data i) j N
  have hb : logMoment (factorTerm L.factor) n - logMoment T n ≤ c := by
    by_contra! hlt
    have he : ∀ᶠ X in atTop, c < logMoment (factorTerm L.factor) n - P n N X :=
      (tendsto_const_nhds.sub (lim n N)).eventually (Ioi_mem_nhds hlt)
    obtain ⟨X,hX,hX'⟩ := (hN.and_eventually he).exists
    exact hX.not_gt hX'
  rw [logMoment_sub] at hb
  refine le_trans (logAverage_mono ?_ n) hb
  intro j
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (testIntegral_le (dec j) N) _)
    (oddAnchor_pos j).le

theorem iff_blockBound (G : GlobalPLSIAdapter Z) (i : ι)
    (L : Factorization (G.data i))
    (dec : ∀ j, ResolventDecomposition (G.data i) (oddAnchor j))
    {P : ℕ → ℕ → ℕ → ℝ} (lim : BlockLimit (G.data i) P)
    {c : ℝ} (hc : 0 < c) (hc2 : c < 2) :
    (∀ s, Z i s → s.re = (1:ℝ)/2) ↔ BlockBound (factorTerm L.factor) P c := by
  constructor
  · intro h
    apply blockBound_of_success
    exact block_success (T := fun j => criticalResolvent (G.data i) (oddAnchor j))
      (z := fun N j => testIntegral (G.data i) j N) lim
      (fun j => testIntegral_tendsto (dec j)) (adapterFactorGap_zero G i L dec h) hc
  · intro h s hs
    by_contra hn
    obtain ⟨d,hcd,hd⟩ := exists_between hc2
    have he := adapterFactorGap_excess G i L dec hs hn hd
    have ht := logAverage_eventually_gt (he.mono fun _ hj => hj.le) hcd
    obtain ⟨n,h₁,h₂⟩ := ((blockBound_transfer G i L dec lim h).and_eventually ht).exists
    exact h₁.not_gt h₂

#print axioms logMoment_sub
#print axioms logMoment_limit
#print axioms block_success
#print axioms blockBound_of_success
#print axioms principal_block_limit
#print axioms principal_block_estimate
#print axioms OddReconstruction.summed_limit
#print axioms mixed_limit
#print axioms blockBound_transfer
#print axioms iff_blockBound

end Secondgen.Admission.OddURH

end
