import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGrid
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.Finite

/-!
# BX-15 with approximated values

The error constant and the starting mesh may depend on the object and
box. The readings need no regularity. At either cutoff an error of at
most half the cutoff lets us compare to the exact tests for rescaled
functions, whose marked zeros are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms WX02.Grid
open LanglandsAssembly.PoissonLelongTopLevel
open scoped Topology

/-- The arguments of a reading are the object, box, refinement and vertex.
No values outside the tested grids are constrained. -/
structure GridSamples (H : StripLFamily) where
  read : H.Object → ℕ → ℕ → ℂ → ℂ
  error : ∀ L k (hk : 3 ≤ k), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ z ∈ (boxMesh k hk).nodes n, ‖read L k n z - H.value L z‖ ≤ C / (n : ℝ)

def GridSamples.exactValues (H : StripLFamily) : GridSamples H where
  read := fun L _ _ => H.value L
  error := by
    intro L k hk
    refine ⟨0, le_rfl, Eventually.of_forall fun n z _ => ?_⟩
    simp

variable {H T : StripLFamily}

/-- All vertices must pass on the same refinement. -/
def SamplePass (a : GridSamples H) (b : GridSamples T) (L : H.Object)
    (k : ℕ) (hk : 3 ≤ k) (A : Finset T.Object) (n : ℕ) : Prop :=
  ∀ z ∈ (boxMesh k hk).nodes n, Real.sqrt (n : ℝ) * ‖a.read L k n z‖ ≤ 1 →
    ∃ g ∈ A, Real.log ((n : ℝ) + 2) * ‖b.read g k n z‖ ≤ 1

def ApproxCover (a : GridSamples H) (b : GridSamples T) : Prop :=
  ∀ L k (hk : 3 ≤ k), ∃ A : Finset T.Object, ∃ᶠ n : ℕ in atTop, SamplePass a b L k hk A n

def EventualApproxCover (a : GridSamples H) (b : GridSamples T) : Prop :=
  ∀ L k (hk : 3 ≤ k), ∃ A : Finset T.Object, ∀ᶠ n : ℕ in atTop, SamplePass a b L k hk A n

namespace GridSamples

private theorem error_budget (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * (C / (n : ℝ)) ≤ 1/2 ∧
      Real.log ((n : ℝ) + 2) * (C / (n : ℝ)) ≤ 1/2 := by
  have hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
  have ht : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ) * C)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, add_assoc] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hs).mul_const C
  filter_upwards [hr.eventually (eventually_ge_atTop (2 * C)), eventually_gt_atTop 0,
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with n hn hp hl
  have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hp']
    have h : 2 * C ≤ Real.sqrt (n : ℝ) := hn
    linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (n : ℝ)),
      Real.mul_self_sqrt hp'.le]
  · have h : Real.log ((n : ℝ) + 2) / (n : ℝ) * C < 1/2 := hl
    rw [div_mul_eq_mul_div, mul_div_assoc] at h
    exact h.le

private def Fits (r : ℝ) (x y : ℂ) : Prop :=
  (r * ‖(2 : ℂ) * y‖ ≤ 1 → r * ‖x‖ ≤ 1) ∧
  (r * ‖x‖ ≤ 1 → r * ‖(2 : ℂ)⁻¹ * y‖ ≤ 1)

private theorem fits_of_error {r : ℝ} {x y : ℂ} (hr : 0 ≤ r)
    (he : r * ‖x - y‖ ≤ 1/2) : Fits r x y := by
  constructor
  · intro h
    rw [norm_mul, Complex.norm_two] at h
    linarith only [he, h, mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hr]
  · intro h
    have hsub := norm_sub_norm_le y x
    rw [norm_sub_rev] at hsub
    rw [norm_mul, norm_inv, Complex.norm_two, inv_eq_one_div]
    linarith only [he, h, mul_le_mul_of_nonneg_left hsub hr]

private def Ready (a : GridSamples H) (L : H.Object) (k : ℕ) (hk : 3 ≤ k) (n : ℕ) : Prop :=
  ∀ z ∈ (boxMesh k hk).nodes n,
    Fits (Real.sqrt (n : ℝ)) (a.read L k n z) (H.value L z) ∧
    Fits (Real.log ((n : ℝ) + 2)) (a.read L k n z) (H.value L z)

private theorem ready (a : GridSamples H) (L : H.Object) (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, a.Ready L k hk n := by
  obtain ⟨C, _, hc⟩ := a.error L k hk
  filter_upwards [hc, error_budget C] with n h hn
  intro z hz
  have hr := Real.sqrt_nonneg (n : ℝ)
  have hl : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨fits_of_error hr ((mul_le_mul_of_nonneg_left (h z hz) hr).trans hn.1),
    fits_of_error hl ((mul_le_mul_of_nonneg_left (h z hz) hl).trans hn.2)⟩

private theorem ready_list (b : GridSamples T) (k : ℕ) (hk : 3 ≤ k) (A : Finset T.Object) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ A, b.Ready g k hk n :=
  (eventually_all_finset A).mpr fun g _ => b.ready g k hk

private theorem source_iff (n : ℕ) (z : ℂ) :
    (n : ℝ) * ‖z‖ ^ 2 ≤ 1 ↔ Real.sqrt (n : ℝ) * ‖z‖ ≤ 1 := by
  rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z)) zero_le_one,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_pow]

private def rescale (H : StripLFamily) (c : ℂ) (hc : c ≠ 0) : StripLFamily where
  Object := H.Object
  value := fun L z => c * H.value L z
  holomorphic := fun L => (H.holomorphic L).const_mul c
  nonzero := by
    intro L
    obtain ⟨z, hz, hn⟩ := H.nonzero L
    exact ⟨z, hz, mul_ne_zero hc hn⟩

private theorem rescale_iff (H T : StripLFamily) (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ZeroCover (rescale H c hc).marked (rescale T d hd).marked ↔ ZeroCover H.marked T.marked := by
  constructor
  · intro h L z hz
    obtain ⟨g, hs, hg⟩ := h L z ⟨hz.1, mul_eq_zero_of_right c hz.2⟩
    change d * T.value g z = 0 at hg
    exact ⟨g, hs, (mul_eq_zero.mp hg).resolve_left hd⟩
  · intro h L z hz
    change InCriticalStrip z ∧ c * H.value L z = 0 at hz
    obtain ⟨g, hs, hg⟩ := h L z ⟨hz.1, (mul_eq_zero.mp hz.2).resolve_left hc⟩
    exact ⟨g, hs, mul_eq_zero_of_right d hg⟩

/-- Compare the approximate source with half the source and the approximate
targets with twice the targets. Keep the very same finite list. -/
theorem eventual_of_cover (a : GridSamples H) (b : GridSamples T)
    (h : ZeroCover H.marked T.marked) : EventualApproxCover a b := by
  have he := eventual_grids_of_cover
    ((rescale_iff H T (2 : ℂ)⁻¹ 2 (inv_ne_zero two_ne_zero) two_ne_zero).mpr h)
  intro L k hk
  obtain ⟨A, hA⟩ := he L k hk
  refine ⟨A, ?_⟩
  filter_upwards [hA, a.ready L k hk, b.ready_list k hk A] with n hn ha hb
  intro z hz hsmall
  have hsrc := (source_iff n ((2 : ℂ)⁻¹ * H.value L z)).mpr ((ha z hz).1.2 hsmall)
  obtain ⟨g, hg, ht⟩ := hn z hz hsrc
  exact ⟨g, hg, (hb g hg z hz).2.1 ht⟩

/-- On the successful meshes in the reverse direction, switch the two
scalings. The fixed finite set is needed before taking the limit. -/
theorem cover_of_frequent {a : GridSamples H} {b : GridSamples T} (h : ApproxCover a b) :
    ZeroCover H.marked T.marked := by
  apply (rescale_iff H T 2 (2 : ℂ)⁻¹ two_ne_zero (inv_ne_zero two_ne_zero)).mp
  apply GridCover.cover
  intro L k hk
  obtain ⟨A, hA⟩ := h L k hk
  refine ⟨A, (hA.and_eventually ((a.ready L k hk).and (b.ready_list k hk A))).mono ?_⟩
  rintro n ⟨hn, ha, hb⟩ z hz hsmall
  have hsrc := (ha z hz).1.1 ((source_iff n (2 * H.value L z)).mp hsmall)
  obtain ⟨g, hg, ht⟩ := hn z hz hsrc
  exact ⟨g, hg, (hb g hg z hz).2.2 ht⟩

end GridSamples

variable {a : GridSamples H} {b : GridSamples T}

theorem EventualApproxCover.frequent (h : EventualApproxCover a b) : ApproxCover a b := by
  intro L k hk
  obtain ⟨A, hA⟩ := h L k hk
  exact ⟨A, hA.frequently⟩

theorem approx_iff_cover (a : GridSamples H) (b : GridSamples T) :
    ApproxCover a b ↔ ZeroCover H.marked T.marked :=
  ⟨GridSamples.cover_of_frequent, fun h => (a.eventual_of_cover b h).frequent⟩

theorem eventual_approx_iff_cover (a : GridSamples H) (b : GridSamples T) :
    EventualApproxCover a b ↔ ZeroCover H.marked T.marked :=
  ⟨fun h => GridSamples.cover_of_frequent h.frequent, a.eventual_of_cover b⟩

/-- The inferred cover is independent of the chosen readings. This also
upgrades a cofinal check to an eventual one, with possibly new lists. -/
theorem ApproxCover.replace (h : ApproxCover a b) (a' : GridSamples H) (b' : GridSamples T) :
    EventualApproxCover a' b' :=
  a'.eventual_of_cover b' (GridSamples.cover_of_frequent h)

theorem selected_approx_iff_cover (V : GrandValues selectedFamilies.grand)
    (a : GridSamples selectedFamilies.hecke) (b : GridSamples V.family) :
    ApproxCover a b ↔ ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  (approx_iff_cover a b).trans (V.cover_iff _)

theorem selected_approx_cover (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    {a : GridSamples selectedFamilies.hecke} {b : GridSamples (grandGridFamily G)}
    (h : ApproxCover a b) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  (selected_approx_iff_cover (GrandValues.ofAdapter (F := selectedFamilies.grand) G) a b).mp h

#print axioms GridSamples.exactValues
#print axioms approx_iff_cover
#print axioms eventual_approx_iff_cover
#print axioms ApproxCover.replace
#print axioms selected_approx_iff_cover
#print axioms selected_approx_cover

end Secondgen.Admission.OddURH.WX01

end
