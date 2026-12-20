import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassMoving
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# WX-02. Two tests at the edge of the strip

Use the identity T = B V on either side of one. At a nonzero T(1),
a nonzero right residue is equivalent to B(1) = 0. A finite limit of
the raw Hecke values from the strip is equivalent to B(1) ≠ 0.
No regularity of V at one is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter TheEndOfRH
open scoped Topology

variable {V f : ℂ → ℂ} {c : ℂ} {H : StripLFamily} {K : Type} [Field K] [NumberField K]

structure Boundary (V : ℂ → ℂ) where
  T : ℂ → ℂ
  B : ℂ → ℂ
  cont : ContinuousAt T 1
  diff : DifferentiableAt ℂ B 1
  right : ∀ s : ℂ, 1 < s.re → T s = B s * V s
  strip : ∀ s : ℂ, InCriticalStrip s → T s = B s * V s

private theorem from_right :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    exact fun he => (show 1 < x from hx).ne' (Complex.ofReal_injective he)

private theorem from_left :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 1) :=
  (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds

private theorem in_strip : ∀ᶠ x : ℝ in 𝓝[<] 1, InCriticalStrip (x : ℂ) := by
  filter_upwards [self_mem_nhdsWithin,
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx h0
  exact ⟨h0, hx⟩

theorem Boundary.cancel (D : Boundary V) (hl : Tendsto (scaled V) (𝓝[>] 1) (𝓝 c)) :
    D.B 1 * c = 0 := by
  have hr : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    from_right.mono_right nhdsWithin_le_nhds
  have ht := (hr.sub_const 1).mul (D.cont.tendsto.comp hr)
  rw [sub_self, zero_mul] at ht
  refine tendsto_nhds_unique ((D.diff.continuousAt.tendsto.comp hr).mul hl) (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  change ((x : ℂ) - 1) * D.T x = D.B x * (((x : ℂ) - 1) * V x)
  rw [D.right _ (show 1 < (x : ℂ).re from hx), mul_left_comm]

theorem Boundary.first_order (D : Boundary V) (hz : D.B 1 = 0)
    (hl : Tendsto (scaled V) (𝓝[>] 1) (𝓝 c)) :
    D.T 1 = deriv D.B 1 * c := by
  have hr : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    from_right.mono_right nhdsWithin_le_nhds
  have hd := D.diff.hasDerivAt.tendsto_slope.comp from_right
  refine tendsto_nhds_unique (D.cont.tendsto.comp hr) ((hd.mul hl).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : (x : ℂ) ≠ 1 := fun he => (show 1 < x from hx).ne' (Complex.ofReal_injective he)
  change slope D.B 1 (x : ℂ) * (((x : ℂ) - 1) * V x) = D.T x
  rw [slope_def_field, hz, sub_zero, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hn),
    D.right _ (show 1 < (x : ℂ).re from hx)]

theorem Boundary.zero_iff (D : Boundary V) (ht : D.T 1 ≠ 0)
    (hl : Tendsto (scaled V) (𝓝[>] 1) (𝓝 c)) :
    D.B 1 = 0 ↔ c ≠ 0 := by
  constructor
  · intro hb
    exact right_ne_zero_of_mul (ne_of_eq_of_ne (D.first_order hb hl).symm ht)
  · intro hc
    exact (mul_eq_zero.mp (D.cancel hl)).resolve_right hc

theorem Boundary.simple (D : Boundary V) (ht : D.T 1 ≠ 0) (hb : D.B 1 = 0)
    (hl : Tendsto (scaled V) (𝓝[>] 1) (𝓝 c)) : deriv D.B 1 ≠ 0 :=
  left_ne_zero_of_mul (ne_of_eq_of_ne (D.first_order hb hl).symm ht)

/-- This condition reads only real points eventually inside the open strip. -/
def FiniteLeft (f : ℂ → ℂ) : Prop :=
  ∃ b : ℂ, Tendsto (fun x : ℝ => f x) (𝓝[<] 1) (𝓝 b)

theorem omission_unit (hf : WX01.OmitsFactors f V) :
    ∃ U : ℂ → ℂ, Continuous U ∧ U 1 ≠ 0 ∧ ∀ z, InCriticalStrip z → f z = V z * U z := by
  obtain ⟨S, q, a, hb, he⟩ := hf
  let U (z : ℂ) := ∏ i ∈ S, (1 - a i * (q i : ℂ) ^ (-z))
  refine ⟨U, ?_, ?_, he⟩
  · refine continuous_finsetProd (f := fun i z => 1 - a i * (q i : ℂ) ^ (-z)) S ?_
    intro i hi
    have hn : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Nat.zero_lt_one.trans (hb i hi).1))
    exact continuous_const.sub (continuous_const.mul
      (continuous_id.neg.const_cpow (Or.inl hn)))
  · exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      WX01.local_ne_zero (hb i hi).1 (hb i hi).2 (by simp)

theorem Boundary.finiteLeft_iff (D : Boundary V) (ht : D.T 1 ≠ 0)
    (hf : WX01.OmitsFactors f V) : FiniteLeft f ↔ D.B 1 ≠ 0 := by
  obtain ⟨U, hu, hn, he⟩ := omission_unit hf
  have hg := (D.cont.tendsto.comp from_left).mul ((hu.tendsto 1).comp from_left)
  have hb := D.diff.continuousAt.tendsto.comp from_left
  have hlink : (fun x : ℝ => D.T x * U x) =ᶠ[𝓝[<] 1] fun x => D.B x * f x := by
    filter_upwards [in_strip] with x hx
    rw [D.strip _ hx, he _ hx, mul_assoc]
  constructor
  · rintro ⟨b, h⟩ hzero
    have hlim : D.T 1 * U 1 = D.B 1 * b := tendsto_nhds_unique (hg.congr' hlink) (hb.mul h)
    rw [hzero, zero_mul] at hlim
    exact mul_ne_zero ht hn hlim
  · intro h
    refine ⟨_, ((hg.div hb h).congr' ?_)⟩
    filter_upwards [hlink, hb.eventually_ne h] with x hx hne
    change D.T x * U x / D.B x = f x
    change D.B x ≠ 0 at hne
    rw [hx, mul_div_cancel_left₀ _ hne]

theorem Row.pass_iff_zero (r : Row H) (D : Boundary r.standard)
    (ht : D.T 1 ≠ 0) (ha : Approx K r.coeff) :
    Pass K r.coeff ↔ D.B 1 = 0 := by
  obtain ⟨χ, hc⟩ := (approx_iff_member K _).mp ha
  rw [pass_iff hc, D.zero_iff ht (r.scaled_tendsto hc), mainTerm_ne_zero_iff]

theorem Row.pass_iff_left (r : Row H) (D : Boundary r.standard)
    (ht : D.T 1 ≠ 0) (ha : Approx K r.coeff) :
    Pass K r.coeff ↔ ¬ FiniteLeft (H.value r.label) := by
  rw [r.pass_iff_zero D ht ha, D.finiteLeft_iff ht r.omissions, not_ne_iff]

#print axioms Boundary.cancel
#print axioms Boundary.first_order
#print axioms Boundary.simple
#print axioms Boundary.finiteLeft_iff
#print axioms Row.pass_iff_zero
#print axioms Row.pass_iff_left

end Secondgen.Admission.OddURH.WX02.ClassTest

end
