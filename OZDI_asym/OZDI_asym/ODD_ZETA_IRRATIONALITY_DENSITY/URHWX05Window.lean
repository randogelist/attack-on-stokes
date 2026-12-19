import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Arithmetic

/-!
# WX-05. A finite comparison for each compact test

The discretized Poisson kernel has no arithmetic input. The second
estimate is the local comparison with the actual logarithmic derivative.
Neither estimate has to be uniform in the object, anchor or radius.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH LanglandsAssembly
open scoped Topology

/-- Twice the signed horizontal displacement in the numerator. The
factor 1/(2π) in the statistic cancels this factor of two. -/
theorem pole_jump (a u : ℝ) :
    ((Complex.mk a u)⁻¹ - (Complex.mk (-a) u)⁻¹).re =
      2 * (a / (a^2 + u^2)) := by
  rw [Complex.sub_re, Complex.inv_re, Complex.inv_re, Complex.normSq_mk, Complex.normSq_mk,
    neg_mul_neg, pow_two, pow_two]
  change a / (a*a + u*u) - (-a) / (a*a + u*u) = _
  rw [neg_div, sub_neg_eq_add, two_mul]

/-- One simple pole, tested on exactly the mesh in the prime statistic. -/
def kernelSum (X : ℕ) (φ : TestFunction) (y : ℝ) : ℝ :=
  mesh X / (2 * Real.pi) * ∑ k ∈ indices X,
    φ ((k : ℝ) * mesh X) *
      (2 * (eta X / (eta X ^ 2 + ((k : ℝ) * mesh X - y)^2)))

def KernelLimit : Prop :=
  ∀ (j N : ℕ) (y : ℝ), Tendsto (fun X => kernelSum X (oddTest j N) y)
    atTop (𝓝 (oddTest j N y))

variable (H : StripLFamily) (m : H.Object)

def onSegment (N : ℕ) : Set (Mark H m) :=
  {s | (point s.val).1 = 0 ∧ |s.val.im| ≤ (N : ℝ) + 1}

theorem segment_finite (N : ℕ) : (onSegment H m N).Finite := by
  obtain ⟨z, hz, hn⟩ := H.nonzero m
  have hc : IsConnected strip := ⟨⟨z, hz⟩, strip_preconnected⟩
  let L : ℝ → ℂ := fun t => ⟨1/2, t⟩
  have hL : Continuous L := by
    simp only [L, Complex.mk_eq_add_mul_I]
    fun_prop
  let K := L '' Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)
  have hk : IsCompact K := isCompact_Icc.image hL
  have hi : K ⊆ strip := by
    rintro _ ⟨t, _, rfl⟩
    change 0 < (1 : ℝ)/2 ∧ (1 : ℝ)/2 < 1
    norm_num
  have hnz : H.value m ⁻¹' {0}ᶜ ∈ codiscreteWithin K :=
    codiscreteWithin_mono hi ((strip_analytic H m).preimage_zero_mem_codiscreteWithin hn hz hc)
  have hf := hk.finite_sdiff_of_mem_codiscreteWithin hnz
  apply (hf.preimage (f := fun s : Mark H m => s.val) Subtype.val_injective.injOn).subset
  intro s hs
  have hre : s.val.re = 1/2 := sub_eq_zero.mp hs.1
  refine ⟨⟨s.val.im, abs_le.mp hs.2, Complex.ext hre.symm rfl⟩, ?_⟩
  exact fun h => h s.property.2

def window (N : ℕ) : Finset (Mark H m) := (segment_finite H m N).toFinset

theorem mem_window (N : ℕ) (s : Mark H m) :
    s ∈ window H m N ↔ (point s.val).1 = 0 ∧ |s.val.im| ≤ (N : ℝ) + 1 :=
  (segment_finite H m N).mem_toFinset

theorem test_sum (j N : ℕ) :
    (∑' s, testTerm H m j N s) =
      ∑ s ∈ window H m N, (multiplicity H m s : ℝ) * oddTest j N s.val.im := by
  classical
  have hz : ∀ s ∉ window H m N, testTerm H m j N s = 0 := by
    intro s hs
    by_cases hx : (point s.val).1 = 0
    · have hlt : (N : ℝ) + 1 < |s.val.im| :=
        lt_of_not_ge (fun h => hs ((mem_window H m N s).mpr ⟨hx, h⟩))
      have ht : taper N s.val.im = 0 := by
        rw [taper, max_eq_left (sub_nonpos.mpr hlt.le), min_eq_right zero_le_one]
      rw [testTerm, if_pos hx]
      change (multiplicity H m s : ℝ) * (taper N s.val.im * _) = 0
      rw [ht, zero_mul, mul_zero]
    · rw [testTerm, if_neg hx]
  rw [tsum_eq_sum hz]
  refine Finset.sum_congr rfl fun s hs => ?_
  exact if_pos ((mem_window H m N s).mp hs).1

def modelSum (j N X : ℕ) : ℝ :=
  ∑ s ∈ window H m N,
    (multiplicity H m s : ℝ) * kernelSum X (oddTest j N) s.val.im

theorem model_limit (hk : KernelLimit) (j N : ℕ) :
    Tendsto (modelSum H m j N) atTop (𝓝 (∑' s, testTerm H m j N s)) := by
  rw [test_sum]
  exact tendsto_finsetSum (window H m N) (fun s _ =>
    (hk j N s.val.im).const_mul (multiplicity H m s : ℝ))

/-- The arithmetic error on a fixed compact test, after subtracting the
finite pole contributions. The model is used only in the comparison. -/
def LocalComparison (D : PrimeData) : Prop :=
  ∀ j N, Tendsto (fun X => D.statistic X (oddTest j N) - modelSum H m j N X)
    atTop (𝓝 0)

theorem recovery_iff (hk : KernelLimit) (D : PrimeData) :
    CompactRecovery H m D.statistic ↔ LocalComparison H m D := by
  constructor
  · intro h j N
    simpa only [sub_self] using (h j N).sub (model_limit H m hk j N)
  · intro h j N
    simpa only [zero_add, sub_add_cancel] using (h j N).add (model_limit H m hk j N)

end Secondgen.Admission.OddURH.WX05

end
