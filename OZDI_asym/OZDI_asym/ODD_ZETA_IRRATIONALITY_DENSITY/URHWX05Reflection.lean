import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Strip

/-!
# WX-I05. Same-object reflection

Strip identification on an accumulating set suffices. The dual equation
uses a separate return map. The order and compact-sample criteria also
work without a completed function or prime statistic.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

def mirror (s : ℂ) : ℂ := conj (1 - s)

theorem mirror_re (s : ℂ) : (mirror s).re = 1 - s.re := by
  simp [mirror]

theorem mirror_im (s : ℂ) : (mirror s).im = s.im := by
  simp [mirror]

theorem one_sub_mem {s : ℂ} (hs : InCriticalStrip s) : InCriticalStrip (1 - s) := by
  rw [InCriticalStrip, Complex.sub_re, Complex.one_re]
  constructor <;> linarith [hs.1, hs.2]

theorem mirror_mem {s : ℂ} (hs : InCriticalStrip s) : InCriticalStrip (mirror s) := by
  rw [InCriticalStrip, mirror_re]
  constructor <;> linarith [hs.1, hs.2]

variable {H : StripLFamily} {m : H.Object} {J : ℂ → ℂ}

/-- J is uncentered. Only the unit must be known on the whole strip. -/
structure StripMatch (H : StripLFamily) (m : H.Object) (J : ℂ → ℂ) where
  analytic : AnalyticOnNhd ℂ J strip
  factor : ℂ → ℂ
  regular : AnalyticOnNhd ℂ factor strip
  nonzero : ∀ s ∈ strip, factor s ≠ 0
  samples : ∃ p ∈ strip, ∃ᶠ s in 𝓝[≠] p, J s = factor s * H.value m s

theorem StripMatch.eq (M : StripMatch H m J) : Set.EqOn J (M.factor * H.value m) strip := by
  obtain ⟨p, hp, h⟩ := M.samples
  have ha : AnalyticOnNhd ℂ (M.factor * H.value m) strip :=
    fun s hs => (M.regular s hs).mul (strip_analytic H m s hs)
  exact M.analytic.eqOn_of_preconnected_of_frequently_eq ha strip_preconnected hp h

theorem StripMatch.zero_iff (M : StripMatch H m J) {s : ℂ} (hs : InCriticalStrip s) :
    J s = 0 ↔ H.value m s = 0 := by
  rw [M.eq hs, Pi.mul_apply, mul_eq_zero]
  exact or_iff_right (M.nonzero s hs)

theorem StripMatch.order (M : StripMatch H m J) (s : Mark H m) :
    analyticOrderNatAt J s.val = multiplicity H m s := by
  have hs : s.val ∈ strip := s.property.1
  have he : J =ᶠ[𝓝 s.val] M.factor * H.value m := by
    filter_upwards [strip_open.mem_nhds hs] with t ht
    exact M.eq ht
  have ha := M.regular s.val hs
  unfold multiplicity analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_mul ha (strip_analytic H m _ hs),
    ha.analyticOrderAt_eq_zero.mpr (M.nonzero _ hs), zero_add]

/-- Reflection on an analytic representative transports only through
a two-sided zero identification. -/
theorem StripMatch.reflect (M : StripMatch H m J)
    (step : ∀ s ∈ strip, J s = 0 → J (mirror s) = 0) :
    ReflectLeft (H.marked.nontrivialZero m) := by
  intro s hs _
  have ht := mirror_mem hs.1
  exact ⟨mirror s, ⟨ht, (M.zero_iff ht).mp
    (step s hs.1 ((M.zero_iff hs.1).mpr hs.2))⟩, mirror_re s⟩

/-- A zero on a dual is useful only after it has been returned to J. -/
theorem StripMatch.of_dual (M : StripMatch H m J) (dual : ℂ → ℂ)
    {ω : ℂ} (hω : ω ≠ 0)
    (fe : ∀ s ∈ strip, J s = ω * dual (1 - s))
    (back : ∀ w ∈ strip, dual w = conj (J (conj w))) :
    ReflectLeft (H.marked.nontrivialZero m) := by
  apply M.reflect
  intro s hs hz
  have hd : dual (1 - s) = 0 :=
    (mul_eq_zero.mp ((fe s hs).symm.trans hz)).resolve_left hω
  rw [back _ (one_sub_mem hs)] at hd
  simpa [mirror] using congrArg (fun z : ℂ => conj z) hd

/-- Signed orders can represent a Brauer quotient. Negative orders
are allowed away from the positive-order marks. -/
theorem reflect_of_orders {ι : Type} (S : Finset ι) (n : ι → ℤ) (ord : ι → ℂ → ℤ)
    (symm : ∀ i ∈ S, ∀ s ∈ strip, ord i (mirror s) = ord i s)
    (identify : ∀ s ∈ strip, H.value m s = 0 ↔ 0 < ∑ i ∈ S, n i * ord i s) :
    ReflectLeft (H.marked.nontrivialZero m) := by
  intro s hs _
  have ht := mirror_mem hs.1
  refine ⟨mirror s, ⟨ht, (identify _ ht).mpr ?_⟩, mirror_re s⟩
  have he : ∑ i ∈ S, n i * ord i (mirror s) = ∑ i ∈ S, n i * ord i s :=
    Finset.sum_congr rfl fun i hi => by rw [symm i hi _ hs.1]
  rw [he]
  exact (identify _ hs.1).mp hs.2

/-- The compactness step of the finite grid argument. The compared
right values may use a different ordinate at every successful mesh.
K is fixed before the cofinal set of successful indices is chosen. -/
def SampleTest (H : StripLFamily) (m : H.Object) : Prop :=
  ∀ s, H.marked.nontrivialZero m s → s.re < 1/2 →
    ∃ (K : Set ℂ) (d : ℕ) (C : ℝ) (u : ℕ → ℂ) (e : ℕ → ℝ),
      IsCompact K ∧ K ⊆ strip ∧ 0 < d ∧ 0 < C ∧
      Tendsto u atTop (𝓝 s) ∧ Tendsto e atTop (𝓝 0) ∧
      ∃ᶠ n in atTop, ∃ t ∈ K, t.re = 1 - (u n).re ∧
        ‖H.value m t‖ ^ d ≤ C * (‖H.value m (u n)‖ + e n)

theorem sampleTest_iff : SampleTest H m ↔ ReflectLeft (H.marked.nontrivialZero m) := by
  constructor
  · intro test s hs hl
    obtain ⟨K, d, C, u, e, hK, hin, _, _, hu, he, hf⟩ := test s hs hl
    obtain ⟨ns, hns, hw⟩ := extraction_of_frequently_atTop hf
    choose t ht hr hv using hw
    obtain ⟨z, hz, φ, hφ, htz⟩ := hK.tendsto_subseq ht
    have hsub := hns.tendsto_atTop.comp hφ.tendsto_atTop
    have hul := hu.comp hsub
    have hreal : z.re = 1 - s.re := by
      have hright : Tendsto (fun k => (t (φ k)).re) atTop (𝓝 (1 - s.re)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((Complex.continuous_re.tendsto s).comp hul)).congr'
          (.of_forall fun k => (hr (φ k)).symm)
      exact tendsto_nhds_unique ((Complex.continuous_re.tendsto z).comp htz) hright
    have hvz := (strip_analytic H m z (hin hz)).continuousAt.tendsto.comp htz
    have hvs := (strip_analytic H m s hs.1).continuousAt.tendsto.comp hul
    have hlim : ‖H.value m z‖ ^ d ≤ C * (‖H.value m s‖ + 0) :=
      le_of_tendsto_of_tendsto' (hvz.norm.pow d)
        ((hvs.norm.add (he.comp hsub)).const_mul C) (fun k => hv (φ k))
    have hz0 : H.value m z = 0 := by
      by_contra hne
      have hpos := pow_pos (norm_pos_iff.mpr hne) d
      rw [hs.2, norm_zero, zero_add, mul_zero] at hlim
      exact hpos.not_ge hlim
    exact ⟨z, ⟨hin hz, hz0⟩, hreal⟩
  · intro reflect s hs hl
    obtain ⟨t, ht, hr⟩ := reflect s hs hl
    refine ⟨{t}, 1, 1, fun _ => s, fun _ => 0, isCompact_singleton,
      Set.singleton_subset_iff.mpr ht.1, zero_lt_one, zero_lt_one, tendsto_const_nhds,
      tendsto_const_nhds, (Eventually.of_forall ?_).frequently⟩
    intro n
    exact ⟨t, Set.mem_singleton _, hr, by simp [hs.2, ht.2]⟩

/-- Geometry only. A left strip point can be approximated with k fixed.
The right height index N must also be fixed before taking a subsequence. -/
structure Grids where
  left : ℕ → ℕ → Finset ℂ
  right : ℕ → ℕ → ℕ → Finset ℂ
  error : ℕ → ℝ
  vanishes : Tendsto error atTop (𝓝 0)
  cover : ∀ s ∈ strip, s.re < 1/2 → ∃ (k : ℕ) (u : ℕ → ℂ),
    Tendsto u atTop (𝓝 s) ∧ ∀ᶠ n in atTop, u n ∈ left k n
  bounded : ∀ k N, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ strip ∧
    ∀ n, ∀ t ∈ right k N n, t ∈ K

/-- The pointwise version of the comparison of the two minima in (1).
Every test at fixed k, N and n involves just two finite sets of values. -/
def Grids.comparison (G : Grids) (H : StripLFamily) (m : H.Object) : Prop :=
  ∀ k, ∃ (N d : ℕ) (C : ℝ), 0 < d ∧ 0 < C ∧
    ∃ᶠ n in atTop, ∀ u ∈ G.left k n, ∃ t ∈ G.right k N n,
      t.re = 1 - u.re ∧ ‖H.value m t‖ ^ d ≤ C * (‖H.value m u‖ + G.error n)

theorem Grids.samples (G : Grids) (h : G.comparison H m) : SampleTest H m := by
  intro s hs hl
  obtain ⟨k, u, hu, hg⟩ := G.cover s hs.1 hl
  obtain ⟨N, d, C, hd, hc, hf⟩ := h k
  obtain ⟨K, hK, hin, hsub⟩ := G.bounded k N
  refine ⟨K, d, C, u, G.error, hK, hin, hd, hc, hu, G.vanishes, ?_⟩
  refine (hf.and_eventually hg).mono fun n hn => ?_
  obtain ⟨t, ht, he, hv⟩ := hn.1 (u n) hn.2
  exact ⟨t, hsub n t ht, he, hv⟩

/-- Quantitative geometry for revision 5, (34.3). The rate concerns
the distance to the left mesh, independently of any value or zero. -/
def Grids.fine (G : Grids) : Prop :=
  ∀ s ∈ strip, s.re < 1/2 → ∃ (k : ℕ) (u : ℕ → ℂ) (D : ℝ),
    Tendsto u atTop (𝓝 s) ∧
      ∀ᶠ n in atTop, u n ∈ G.left k n ∧ ‖u n - s‖ ≤ D / (n : ℝ)

def Grids.threshold (G : Grids) (H : StripLFamily) (m : H.Object) : Prop :=
  ∀ k, ∃ N, ∃ᶠ n in atTop, ∀ u ∈ G.left k n,
    ‖H.value m u‖ ≤ 1 / Real.sqrt (n : ℝ) →
    ∃ t ∈ G.right k N n, t.re = 1 - u.re ∧
      ‖H.value m t‖ ≤ (Real.log ((n : ℝ) + 2))⁻¹

theorem Grids.threshold_samples (G : Grids) (hf : G.fine)
    (test : G.threshold H m) : SampleTest H m := by
  intro s hs hl
  obtain ⟨k, u, D, hu, hg⟩ := hf s hs.1 hl
  obtain ⟨N, hn⟩ := test k
  obtain ⟨K, hK, hin, hsub⟩ := G.bounded k N
  obtain ⟨C, hc, hb⟩ :=
    (strip_analytic H m s hs.1).differentiableAt.isBigO_sub.exists_pos
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n in atTop, ‖H.value m (u n)‖ ≤ 1 / Real.sqrt (n : ℝ) := by
    filter_upwards [hg, hu.eventually hb.bound, hroot.eventually (eventually_ge_atTop (C * D)),
      eventually_gt_atTop (0 : ℕ)] with n hmem hv hcd hn0
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hv' : ‖H.value m (u n)‖ ≤ C * ‖u n - s‖ := by
      simpa only [hs.2, sub_zero] using hv
    refine hv'.trans ((mul_le_mul_of_nonneg_left hmem.2 hc.le).trans ?_)
    rw [← mul_div_assoc, div_le_div_iff₀ hp (Real.sqrt_pos.mpr hp), one_mul]
    exact (mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hp.le)
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  refine ⟨K, 1, 1, u, fun n => (Real.log ((n : ℝ) + 2))⁻¹, hK, hin,
    zero_lt_one, zero_lt_one, hu, hlog.inv_tendsto_atTop, ?_⟩
  refine (hn.and_eventually (hg.and hsmall)).mono fun n h => ?_
  obtain ⟨t, ht, he, hv⟩ := h.1 (u n) h.2.1.1 h.2.2
  refine ⟨t, hsub n t ht, he, ?_⟩
  rw [pow_one, one_mul]
  exact hv.trans (le_add_of_nonneg_left (norm_nonneg _))

end Secondgen.Admission.OddURH.WX05

end
