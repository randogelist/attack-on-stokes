import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXTrivial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# WX-02 / WX-I02. The two thresholds in revision 5, Section 34.1

On a compact set inside the open strip, one fixed finite set of labels
works on the entire set eventually if every source zero has a witness.
In the reverse direction it suffices to test a cofinal set of meshes.
The source is analytic and nontrivial. Only the target values inside
the strip are used. No Euler realization or field enumeration is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Grid

open Filter TheEndOfRH
open scoped Topology

abbrev strip := {z : ℂ | InCriticalStrip z}

theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private theorem strip_preconnected : IsPreconnected strip :=
  ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected

/-- For n positive these are the source cutoff 1 / √n and the target
cutoff 1 / log(n + 2). The existential avoids any minimum over an empty set. -/
def Test (f : ℂ → ℂ) (H : StripLFamily) (A : Finset H.Object) (n : ℕ) (z : ℂ) : Prop :=
  (n : ℝ) * ‖f z‖ ^ 2 ≤ 1 → ∃ L ∈ A, Real.log ((n : ℝ) + 2) * ‖H.value L z‖ ≤ 1

def UniformOn (f : ℂ → ℂ) (H : StripLFamily) (K : Set ℂ) : Prop :=
  ∃ A : Finset H.Object, ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, Test f H A n z

variable {f g : ℂ → ℂ} {H : StripLFamily} {K : Set ℂ}

private theorem shifted : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 2 from
    le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop

private theorem log_budget (m : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 2) ^ m * C ^ 2 ≤ (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) ^ m / (n : ℝ) * C ^ 2)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, add_assoc] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) m one_ne_zero).comp shifted).mul_const (C ^ 2)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n hn hp
  have hn' : Real.log ((n : ℝ) + 2) ^ m / (n : ℝ) * C ^ 2 < 1 := hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hp), one_mul] at hn'
  exact hn'.le

/-- A target vanishing only to first order suffices at any source multiplicity. -/
theorem local_power (hf : AnalyticOnNhd ℂ f strip) (hne : ∃ z ∈ strip, f z ≠ 0)
    {x : ℂ} (hx : x ∈ strip) (hfx : f x = 0)
    (hg : DifferentiableAt ℂ g x) (hgx : g x = 0) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ C : ℝ, ∀ᶠ z in 𝓝 x, ‖g z‖ ^ d ≤ C * ‖f z‖ := by
  have hnot : ¬ ∀ᶠ z in 𝓝 x, f z = 0 := by
    intro he
    obtain ⟨y, hy, hn⟩ := hne
    exact hn (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero strip_preconnected hx he hy)
  obtain ⟨d, u, hu, hux, heq⟩ :=
    (hf x hx).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  have hd : d ≠ 0 := by
    intro hd
    have he : f x = (x - x) ^ d • u x := heq.self_of_nhds
    rw [hd, pow_zero, one_smul, hfx] at he
    exact hux he.symm
  let V := fun z => ‖dslope g x z‖ ^ d / ‖u z‖
  have hc : ContinuousAt V x :=
    ((continuousAt_dslope_same.mpr hg).norm.pow d).div hu.continuousAt.norm
      (norm_ne_zero_iff.mpr hux)
  refine ⟨d, hd, V x + 1, ?_⟩
  filter_upwards [heq, hu.continuousAt.eventually_ne hux,
    hc.tendsto.eventually (gt_mem_nhds (lt_add_one (V x)))] with z hz hn hv
  change f z = (z - x) ^ d • u z at hz
  have hgz : g z = (z - x) • dslope g x z := by rw [sub_smul_dslope, hgx, sub_zero]
  calc
    ‖g z‖ ^ d = V z * ‖f z‖ := by
      rw [hgz, norm_smul, mul_pow, hz, norm_smul, norm_pow,
        mul_left_comm (V z) (‖z - x‖ ^ d)]
      unfold V
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (show V z < V x + 1 from hv).le (norm_nonneg _)

private theorem transfer {d n : ℕ} (hd : d ≠ 0) {C a b : ℝ}
    (hb : 0 ≤ b) (hnear : b ^ d ≤ C * a)
    (hbudget : Real.log ((n : ℝ) + 2) ^ (d * 2) * C ^ 2 ≤ (n : ℝ))
    (ht : (n : ℝ) * a ^ 2 ≤ 1) : Real.log ((n : ℝ) + 2) * b ≤ 1 := by
  have hl : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply (pow_le_one_iff_of_nonneg (mul_nonneg hl hb) (mul_ne_zero hd two_ne_zero)).mp
  have hs := (sq_le_sq₀ (pow_nonneg hb d) ((pow_nonneg hb d).trans hnear)).mpr hnear
  rw [mul_pow, pow_mul b d 2]
  calc
    _ ≤ Real.log ((n : ℝ) + 2) ^ (d * 2) * (C * a) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg hl _)
    _ = (Real.log ((n : ℝ) + 2) ^ (d * 2) * C ^ 2) * a ^ 2 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)).trans ht

/-- Local estimates glue by taking a finite union of the label sets.
No common target label or uniform bound on the orders is assumed. -/
theorem uniform_of_cover (hK : IsCompact K) (hS : K ⊆ strip)
    (hf : AnalyticOnNhd ℂ f strip) (hne : ∃ z ∈ strip, f z ≠ 0)
    (cover : ∀ z ∈ K, f z = 0 → ∃ L : H.Object, H.value L z = 0) :
    UniformOn f H K := by
  classical
  refine hK.induction_on (p := UniformOn f H) ?_ ?_ ?_ ?_
  · exact ⟨∅, by simp⟩
  · rintro s t hst ⟨A, hA⟩
    exact ⟨A, hA.mono fun _ hn z hz => hn z (hst hz)⟩
  · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A ∪ B, ?_⟩
    filter_upwards [hA, hB] with n ha hb
    rintro z (hz | hz) ht
    · obtain ⟨L, hL, he⟩ := ha z hz ht
      exact ⟨L, Finset.mem_union.mpr (.inl hL), he⟩
    · obtain ⟨L, hL, he⟩ := hb z hz ht
      exact ⟨L, Finset.mem_union.mpr (.inr hL), he⟩
  · intro x hx
    by_cases hfx : f x = 0
    · obtain ⟨L, hL⟩ := cover x hx hfx
      have hg := (H.holomorphic L).differentiableAt (strip_open.mem_nhds (hS hx))
      obtain ⟨d, hd, C, hC⟩ := local_power hf hne (hS hx) hfx hg hL
      refine ⟨{z | ‖H.value L z‖ ^ d ≤ C * ‖f z‖}, mem_nhdsWithin_of_mem_nhds hC, {L}, ?_⟩
      filter_upwards [log_budget (d * 2) C] with n hn
      intro z hz ht
      change ‖H.value L z‖ ^ d ≤ C * ‖f z‖ at hz
      exact ⟨L, Finset.mem_singleton_self _, transfer hd (norm_nonneg _) hz hn ht⟩
    · have hp : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      have hc := (hf x (hS hx)).continuousAt.norm.tendsto.eventually
        (lt_mem_nhds (half_lt_self hp))
      refine ⟨{z | ‖f x‖ / 2 < ‖f z‖}, mem_nhdsWithin_of_mem_nhds hc, ∅, ?_⟩
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_gt_atTop (1 / (‖f x‖ / 2) ^ 2))] with n hn
      intro z hz ht
      have hlt : 1 < (n : ℝ) * (‖f x‖ / 2) ^ 2 :=
        (div_lt_iff₀ (pow_pos (half_pos hp) 2)).mp hn
      have hle := (sq_le_sq₀ (half_pos hp).le (norm_nonneg (f z))).mpr
        (show ‖f x‖ / 2 < ‖f z‖ from hz).le
      exact (hlt.not_ge ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)).trans ht)).elim

/-- The constant may depend on the point and the compact set. -/
structure Mesh (K : Set ℂ) where
  nodes : ℕ → Finset ℂ
  inside : ∀ n : ℕ, 0 < n → ∀ z ∈ nodes n, z ∈ K
  nearby : ∀ x ∈ K, ∃ (w : ℕ → ℂ) (C : ℝ),
    ∀ᶠ n : ℕ in atTop, w n ∈ nodes n ∧ dist (w n) x ≤ C / (n : ℝ)

/-- The labels are fixed before the successful refinements are chosen. -/
def Frequent (f : ℂ → ℂ) (H : StripLFamily) (M : Mesh K) : Prop :=
  ∃ A : Finset H.Object, ∃ᶠ n : ℕ in atTop, ∀ z ∈ M.nodes n, Test f H A n z

def Eventual (f : ℂ → ℂ) (H : StripLFamily) (M : Mesh K) : Prop :=
  ∃ A : Finset H.Object, ∀ᶠ n : ℕ in atTop, ∀ z ∈ M.nodes n, Test f H A n z

theorem UniformOn.eventual (h : UniformOn f H K) (M : Mesh K) : Eventual f H M := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  filter_upwards [hA, eventually_gt_atTop 0] with n hn hp
  exact fun z hz => hn z (M.inside n hp z hz)

theorem Eventual.frequent {M : Mesh K} (h : Eventual f H M) : Frequent f H M := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, hA.frequently⟩

private theorem near_zero {x : ℂ} (hf : DifferentiableAt ℂ f x) (hx : f x = 0)
    {w : ℕ → ℂ} {C : ℝ} (hd : ∀ᶠ n : ℕ in atTop, dist (w n) x ≤ C / (n : ℝ)) :
    Tendsto w atTop (𝓝 x) ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) * ‖f (w n)‖ ^ 2 ≤ 1 := by
  have hw : Tendsto w atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hd
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  have hs : Tendsto (fun n : ℕ => (n : ℝ) * dist (w n) x ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n)
      (sq_nonneg _)) ?_ ((tendsto_const_nhds (x := C ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hd, eventually_gt_atTop 0] with n hn hp
    have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
    calc
      _ ≤ (n : ℝ) * (C / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hn)).mpr hn) hp'.le
      _ = C ^ 2 / (n : ℝ) := by field_simp
  have hg := ((continuousAt_dslope_same.mpr hf).tendsto.comp hw).norm.pow 2
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * ‖f (w n)‖ ^ 2) atTop (𝓝 0) := by
    have hm := hs.mul hg
    rw [zero_mul] at hm
    refine hm.congr fun n => ?_
    have he : f (w n) = (w n - x) • dslope f x (w n) := by rw [sub_smul_dslope, hx, sub_zero]
    change (n : ℝ) * dist (w n) x ^ 2 * ‖dslope f x (w n)‖ ^ 2 =
      (n : ℝ) * ‖f (w n)‖ ^ 2
    rw [he, norm_smul, mul_pow, dist_eq_norm, mul_assoc]
  exact ⟨hw, ht.eventually (ge_mem_nhds zero_lt_one)⟩

/-- A single label recurs along refinements approaching this particular
zero. A different zero in the box may give another label. -/
theorem Frequent.witness {M : Mesh K} (h : Frequent f H M) (hS : K ⊆ strip)
    {x : ℂ} (hx : x ∈ K) (hf : DifferentiableAt ℂ f x) (hz : f x = 0) :
    ∃ L : H.Object, H.value L x = 0 := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨w, C, hw⟩ := M.nearby x hx
  obtain ⟨ht, hs⟩ := near_zero hf hz (hw.mono fun _ hn => hn.2)
  have he : ∃ᶠ n : ℕ in atTop, ∃ L ∈ A,
      Real.log ((n : ℝ) + 2) * ‖H.value L (w n)‖ ≤ 1 :=
    (hA.and_eventually (hw.and hs)).mono fun n hn => hn.1 (w n) hn.2.1.1 hn.2.2
  obtain ⟨L, _, hL⟩ := (frequently_exists_finset A).mp he
  refine ⟨L, ?_⟩
  by_contra hn
  have hc := (H.holomorphic L).continuousOn.continuousAt (strip_open.mem_nhds (hS hx))
  have hlim := (Real.tendsto_log_atTop.comp shifted).atTop_mul_pos (norm_pos_iff.mpr hn)
    (hc.tendsto.comp ht).norm
  exact hL ((hlim.eventually (eventually_gt_atTop 1)).mono fun _ hgt => not_le.mpr hgt)

#print axioms local_power
#print axioms uniform_of_cover
#print axioms Frequent.witness

end Secondgen.Admission.OddURH.WX02.Grid

end
