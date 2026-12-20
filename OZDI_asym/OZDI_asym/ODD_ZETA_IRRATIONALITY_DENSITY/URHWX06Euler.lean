import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Finite
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandClusters

/-!
# WX-06. Recover the exact fixed-disk test from the local Euler germ

Unlike a compact trace, exclusion needs no matching of multiplicities.
Near each point, use the order of H there once. Compactness makes the
result uniform over that disk, without choosing any branches of roots.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter Metric GrandReadout
open scoped Topology

variable {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}

/-- Every fixed power of d is absorbed by the approximation error, uniformly
over polynomial roots in any fixed disk about the Taylor center. -/
theorem root_error_on_disk (h : GermBound D E) {R : ℝ} (hR : 0 < R)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop, ∀ w : ℂ, ‖w - 5/2‖ ≤ R → (E.poly X).eval w = 0 →
      (scale X)^m * ‖D.H w‖ < δ := by
  obtain ⟨C, _, hc⟩ := h.estimate
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) (2*R)).exists_bound_of_continuousOn
    D.shifted_diff.continuous.continuousOn
  have hb : ∀ w ∈ sphere (0 : ℂ) (2*R), ‖D.shifted w‖ ≤ max 0 B :=
    fun w hw => (hB w hw).trans (le_max_right _ _)
  have hpow (k : ℕ) : Tendsto (fun X => (scale X)^k * (1/2 : ℝ)^degree X) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one k
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).comp degree_grows
  have hl := ((hpow (m+1)).const_mul C).add ((hpow m).const_mul (C + max 0 B))
  rw [mul_zero, mul_zero, zero_add] at hl
  filter_upwards [hc, scale_grows.eventually (eventually_ge_atTop R),
    hl.eventually (gt_mem_nhds hδ)] with X he hd ht
  intro w hw hz
  have ho : R ≤ outerRadius X := by
    unfold outerRadius
    linarith
  have hp := he w (hw.trans ho)
  rw [hz, zero_sub, norm_neg] at hp
  have htay := Taylor.remainder D hR (le_max_left _ _) hb (degree X) w hw
  have hdif := (norm_sub_norm_le (D.H w)
    (Taylor.truncation D.shifted (degree X) w)).trans htay
  refine lt_of_le_of_lt ?_ ht
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hdif)
    (pow_nonneg (scale_nonneg X) m)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp)
    (pow_nonneg (scale_nonneg X) m)).trans_eq ?_
  rw [pow_succ]
  ring

/-- At a zero use its finite order. At a nonzero point the order is zero
and the same inequality excludes every nearby polynomial root. -/
private theorem local_strip (h : GermBound D E) (axis : ∀ z, D.H z = 0 → z.re = 0)
    (z : ℂ) :
    ∃ V ∈ 𝓝 z, ∀ᶠ X in atTop, ∀ w ∈ V, (E.poly X).eval w = 0 →
      scale X * |w.re| ≤ 1 := by
  have hn : analyticOrderAt D.H z ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z D.entire.analyticAt).mp ht
    exact D.anchor_ne (congrFun he (5/2))
  let m := analyticOrderNatAt D.H z
  obtain ⟨g, hg, hg0, he⟩ :=
    ((D.entire.analyticAt z).analyticOrderNatAt_eq_iff hn (n := m)).mp rfl
  let R := ‖z - 5/2‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hid : Tendsto (fun w : ℂ => w) (𝓝 z) (𝓝 z) := tendsto_id
  have hball : ∀ᶠ w in 𝓝 z, ‖w - 5/2‖ < R :=
    (hid.sub_const (5/2 : ℂ)).norm.eventually (gt_mem_nhds (lt_add_one _))
  have hgpos : 0 < ‖g z‖ / 2 := half_pos (norm_pos_iff.mpr hg0)
  have hlow : ∀ᶠ w in 𝓝 z, ‖g z‖ / 2 < ‖g w‖ :=
    hg.continuousAt.tendsto.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hg0)))
  let V := {w : ℂ | D.H w = (w - z)^m • g w ∧ ‖w - 5/2‖ < R ∧ ‖g z‖ / 2 < ‖g w‖}
  refine ⟨V, he.and (hball.and hlow), ?_⟩
  filter_upwards [root_error_on_disk h hr m hgpos] with X hb
  intro w hw hz
  obtain ⟨heq, hwR, hgw⟩ := hw
  have hlt := (hb w hwR.le hz).trans hgw
  rw [heq, smul_eq_mul, norm_mul, norm_pow, ← mul_assoc, ← mul_pow] at hlt
  by_contra! hbig
  have hpow : 1 ≤ (scale X * ‖w - z‖)^m := by
    by_cases hzero : D.H z = 0
    · have hreal : |w.re| ≤ ‖w - z‖ := by
        simpa only [Complex.sub_re, axis z hzero, sub_zero] using Complex.abs_re_le_norm (w - z)
      exact one_le_pow₀ (hbig.le.trans (mul_le_mul_of_nonneg_left hreal (scale_nonneg X)))
    · have hm : m = 0 := Nat.eq_zero_of_not_pos fun p => hzero ((D.order_pos z).mpr p)
      simp [hm]
  exact hlt.not_ge (le_mul_of_one_le_left (norm_nonneg _) hpow)

/-- No multiplicity partition is needed to clear each fixed disk. -/
theorem count_zero_of_germ (h : GermBound D E) (axis : ∀ z, D.H z = 0 → z.re = 0)
    (R : ℝ) : ∀ᶠ X in atTop, rootCount E X R = 0 := by
  let good := fun K : Set ℂ => ∀ᶠ X in atTop, ∀ w ∈ K,
    (E.poly X).eval w = 0 → scale X * |w.re| ≤ 1
  have hg : good (closedBall (0 : ℂ) R) := by
    refine (isCompact_closedBall (0 : ℂ) R).induction_on (p := good) ?_ ?_ ?_ ?_
    · simp [good]
    · intro s t hst ht
      unfold good at ht
      exact ht.mono fun _ hX w hw => hX w (hst hw)
    · intro s t hs ht
      unfold good at hs ht
      exact (hs.and ht).mono fun _ hX w hw =>
        Or.elim hw (hX.1 w) (hX.2 w)
    · intro z _
      obtain ⟨V, hv, hl⟩ := local_strip h axis z
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, hl⟩
  unfold good at hg
  filter_upwards [hg] with X hb
  unfold rootCount
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro w hw hcount
  have hwR : w ∈ closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hcount.1
  exact hcount.2.not_ge (hb w hwR (Polynomial.isRoot_of_mem_roots hw))

theorem persistent_of_germ (h : GermBound D E) : Persistent D.H E :=
  persistent_of_local (D := D) (E := E) (tendstoLocallyUniformlyOn_univ.mp h.approximation.compact)

theorem line_iff_germ_windows (h : GermBound D E) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔ WindowTest E := by
  constructor
  · intro line M
    have axis (z : ℂ) (hz : D.H z = 0) : z.re = 0 := by
      have hm := (D.marks (uncenter z)).mpr (by rwa [center_uncenter])
      have hh : z.re + 1/2 = 1/2 := line _ hm
      linarith
    exact ((count_zero_of_germ h axis M).mono fun _ he => he.le.trans (Nat.zero_le _)).frequently
  · exact line_of_windowTest D.fe (fun s => (D.marks s).mp) (persistent_of_germ h)

/-- The Euler match alone supplies both directions. The three approximation
inputs of the WX-04 readout construction do not occur in this statement. -/
theorem line_iff_euler_windows (h : LocalEuler D E) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔ WindowTest E :=
  line_iff_germ_windows h.germBound

theorem budget_iff_euler_windows {B R A : ℕ → ℝ} (read : AxisReadout Z B R A)
    (h : LocalEuler D E) : Budget B R A ↔ WindowTest E :=
  (budget_iff_line read).trans (line_iff_euler_windows h)

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure

theorem energy_iff_euler_windows {S : AutomorphicData} {d : S.Datum}
    (P : PrimeCayleyContinuationInputs S) (unit : UnitMatch D S d) (h : LocalEuler D E) :
    SparseEnergy (finitePrimeLaguerre S d) ↔ WindowTest E :=
  (unit.energy_iff_line P).trans (line_iff_euler_windows h)

/-- A finite test for the exact selected Grand line law, using one Euler
germ per object and no readout, model, cluster count or growth exponent. -/
theorem selected_line_iff_euler_windows
    (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)
    (euler : ∀ g, LocalEuler (D g) (E g)) :
    (∀ g s, selectedFamilies.grand.nontrivialZero g s → s.re = (1:ℝ)/2) ↔
      ∀ g, WindowTest (E g) :=
  forall_congr' fun g => line_iff_euler_windows (euler g)

/-- Replace only the Grand sector. The motivic line law stays explicit. -/
theorem selected_urh_iff_euler_split (C : DownwardProviders selectedFamilies)
    (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)
    (euler : ∀ g, LocalEuler (D g) (E g)) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ g, WindowTest (E g)) ∧ UNIVERSAL_RH selectedFamilies.motivic.marked :=
  (selected_iff_grand_motivic C).trans
    (and_congr (selected_line_iff_euler_windows D E euler) Iff.rfl)

/-- When every motivic right mark is detected in the literal family, the
three coverage inputs transport it to Grand at that very point. -/
theorem selected_urh_iff_euler_windows (C : DownwardProviders selectedFamilies)
    (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)
    (euler : ∀ g, LocalEuler (D g) (E g))
    (rhoM : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    (literal : ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → 1/2 < s.re →
      ∃ L, (dedekindMarked literalDedekindFamily).nontrivialZero L s) :
    UNIVERSAL_RH selectedUniversal ↔ ∀ g, WindowTest (E g) := by
  refine (selected_urh_iff_euler_split C D E euler).trans ⟨And.left, ?_⟩
  intro test
  have grand := (selected_line_iff_euler_windows D E euler).mpr test
  refine ⟨test, fun m => (rhoM m).iff_no_right.mpr ?_⟩
  intro s hs hp
  obtain ⟨L, hL⟩ := literal m s hs hp
  obtain ⟨g, hg⟩ := C.dedekind_cover L s hL
  exact hp.ne (grand g s hg).symm

end Secondgen.Admission.OddURH.WX06

end
