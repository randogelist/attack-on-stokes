import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Mean
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXImage

/-!
# WX-06, stage 2. Restrict the energy test twice

A transferred right-hand zero belongs to the given image. It also rules
out the conjunction of regularity and a successful removal certificate.
The two restrictions therefore hold for the same arithmetic datum.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHAxiomTransport
open LanglandsAssembly.GrandRHNativeCircle LanglandsAssembly.GrandRHNativeAnalyticClosure

def radius (m : ℕ) : ℝ := 1 + 1 / ((m:ℝ) + 1)

/-- The successful radii can depend on the object. At each successful radius
the prefix bound is fixed before the choice of arbitrarily late prefixes. -/
def SparseEnergy (c : ℕ → ℂ) : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, ∃ C : ℝ, ∃ᶠ n in atTop, PrefixEnergy c (radius m) n ≤ C

theorem radius_anti : Antitone radius := by
  intro i j hij
  have hc : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hd : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by linarith
  have he := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
    (show (0:ℝ) < (i:ℝ) + 1 by positivity) hd
  unfold radius
  linarith

/-- Only cofinally many radius indices are necessary, with no bound on
their spacing. This statement has two independently chosen indices m,n. -/
theorem sparseEnergy_iff (c : ℕ → ℂ) : SparseEnergy c ↔ LogEnergy c := by
  constructor
  · intro test
    apply (weightedL2_iff_logEnergy c).mp
    apply (weightedL2_iff_subexponential c).mpr
    intro b hb
    obtain ⟨i, hi⟩ := reciprocal_radii.cofinal b hb
    obtain ⟨m, hm, C, hC⟩ := test i
    have hp : 0 < radius m := lt_trans zero_lt_one (reciprocal_radii.above m)
    have hmb : radius m ≤ b := (radius_anti hm).trans hi
    have hc := (coefficient_of_cofinal hp hC).2
    exact ⟨Real.sqrt C, Real.sqrt_nonneg C, fun k =>
      (hc k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hmb k)
        (Real.sqrt_nonneg C))⟩
  · intro h M
    exact ⟨M, le_rfl, h (radius M) (reciprocal_radii.above M)⟩

variable {T : AutomorphicData} {I : Set T.Datum} {Z : ℂ → Prop}
    {B R A : ℕ → ℝ}

/-- The set is fixed from the model and the transfer image. -/
def residualImage (T : AutomorphicData) (I : Set T.Datum) : Set T.Datum :=
  {d | d ∈ I ∧ ¬ (RegularRight (T.standardL d) ∧ AfterRemoval (T.standardL d))}

/-- Reuse the very same right-hand zero. The test only needs positivity
on the transferred side and imposes no equality of real parts. -/
theorem restrict_image (image : RightImage Z T I) :
    RightImage Z T (residualImage T I) := by
  intro s hs hp
  obtain ⟨d, hd, t, ht, hr⟩ := image s hs hp
  have hn : ¬ (RegularRight (T.standardL d) ∧ AfterRemoval (T.standardL d)) := by
    intro h
    exact h.2.right h.1 hr (strip_avoids_pole (s := t) ⟨ht.1, ht.2.1⟩) ht.2.2
  exact ⟨d, ⟨hd, hn⟩, t, ht, hr⟩

/-- This is the remaining coefficient estimate on the image route. -/
def ImageEstimate (T : AutomorphicData) (I : Set T.Datum) : Prop :=
  ∀ d ∈ residualImage T I, SparseEnergy (finitePrimeLaguerre T d)

theorem budget_of_image (W : AxisReadout Z B R A) (image : RightImage Z T I)
    (tail : ExponentialTail T) (obs : TaylorObstruction T)
    (estimate : ImageEstimate T I) : Budget B R A := by
  unfold Budget
  apply W.sparse_of_image (restrict_image image) tail obs reciprocal_radii
  intro d hd
  exact (logEnergy_iff_radii reciprocal_radii _).mp
    ((sparseEnergy_iff _).mp (estimate d hd))

/-- If the budget fails, a right-hand mark must send us to a specific
remaining index whose energy exceeds every fixed bound on every
radius sufficiently close to one in the sequence. -/
theorem obstruction_of_failure (W : AxisReadout Z B R A) (image : RightImage Z T I)
    (tail : ExponentialTail T) (obs : TaylorObstruction T)
    (fail : ¬ Budget B R A) :
    ∃ d ∈ residualImage T I, (∃ t, NontrivialZero T d t ∧ 1/2 < t.re) ∧
      ∃ M : ℕ, ∀ m ≥ M, ∀ C : ℝ, ∀ᶠ n in atTop,
        C < PrefixEnergy (finitePrimeLaguerre T d) (radius m) n := by
  have positive : ∃ s : ℂ, Z s ∧ 1/2 < s.re := by
    by_contra hn
    exact fail (W.sparse_iff_no_right.mpr fun s hs hp => hn ⟨s, hs, hp⟩)
  obtain ⟨s, hs, hp⟩ := positive
  obtain ⟨d, hd, t, ht, hr⟩ := restrict_image image s hs hp
  have bad : ¬ SparseEnergy (finitePrimeLaguerre T d) := by
    intro h
    have he := (sparseEnergy_iff _).mp h
    have hg := (weightedL2_iff_subexponential _).mp ((weightedL2_iff_logEnergy _).mpr he)
    exact rightZeroFreeAt_of_taylorBound T d obs
      (subexponential_transfer (boundedDifference_of_exponentialTail T tail d) hg) t ht hr
  unfold SparseEnergy at bad
  obtain ⟨M, hM⟩ := not_forall.mp bad
  refine ⟨d, hd, ⟨t, ht, hr⟩, M, fun m hm C => ?_⟩
  by_contra hn
  apply hM
  refine ⟨m, hm, C, frequently_atTop.mpr ?_⟩
  intro N
  by_contra hN
  apply hn
  filter_upwards [eventually_ge_atTop N] with n hn'
  exact lt_of_not_ge (fun hu => hN ⟨n, hn', hu⟩)

end Secondgen.Admission.OddURH.WX06

end
