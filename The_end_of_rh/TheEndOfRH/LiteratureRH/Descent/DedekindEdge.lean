import TheEndOfRH.LiteratureRH.Descent.TwistResidue
import Mathlib.Analysis.Meromorphic.NormalForm

/-! Any meromorphic representative of the Dedekind series has no poles on
the nonreal part of Re s = 1. No hypothesis on its assigned point values
or on its behavior at the real point one is required. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindEdge
open Filter NumberField Asymptotics PoleBalance UnitaryTwists
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}

def Agrees (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s

theorem path (u : ℝ) :
    Tendsto (fun x : ℝ => shift u x) (𝓝[>] (1 : ℝ)) (𝓝[≠] (shift u 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨PoleBalance.right.add_const _, ?_⟩
  filter_upwards [dx_ne] with x hx
  change shift u x ≠ shift u 1
  intro he
  exact hx (sub_eq_zero.mpr (add_right_cancel he))

theorem off (e : Agrees K f) (u : ℝ) (hu : u ≠ 0) (hm : MeromorphicAt f (shift u 1)) :
    0 ≤ meromorphicOrderAt f (shift u 1) := by
  cases ho : meromorphicOrderAt f (shift u 1) with
  | top => exact le_top
  | coe n =>
    suffices 0 ≤ n by simpa using this
    by_contra! hneg
    obtain ⟨g, hg, hn, he⟩ := (meromorphicOrderAt_eq_int_iff hm).mp ho
    let k := (-n-1).toNat
    have hk : (k : ℤ) + 1 + n = 0 := by unfold k; omega
    have hl := (dx_zero.pow k).mul (TwistResidue.off_axis K u hu)
    rw [mul_zero] at hl
    have hv := hg.continuousAt.tendsto.comp ((path u).mono_right nhdsWithin_le_nhds)
    apply hn
    refine tendsto_nhds_unique hv (hl.congr' ?_)
    filter_upwards [dx_ne, (path u).eventually he, self_mem_nhdsWithin] with x hx hxe h1
    have hs : 1 < (shift u x).re := by simpa using (show 1 < x from h1)
    have hsub : shift u x - shift u 1 = dx x := add_sub_add_right_eq_sub _ _ _
    change dx x ^ k * (dx x * dedekindZeta K (shift u x)) = g (shift u x)
    have hprod : dx x ^ k * dx x * dx x ^ n = 1 := by
      have h := congrArg (fun m : ℤ => dx x ^ m) hk
      simpa only [zpow_add₀ hx, zpow_natCast, zpow_one, zpow_zero] using h
    rw [← e _ hs, hxe, hsub, smul_eq_mul, ← mul_assoc, ← mul_assoc, hprod, one_mul]

theorem boundary (e : Agrees K f) {s : ℂ} (hs : s.re = 1) (hne : s ≠ 1)
    (hm : MeromorphicAt f s) : 0 ≤ meromorphicOrderAt f s := by
  have he : shift s.im 1 = s := by
    apply Complex.ext <;> simp [shift, hs]
  have hi : s.im ≠ 0 := by
    intro hz
    exact hne (by simpa [shift, hz] using he.symm)
  rw [← he]
  exact off e _ hi (by rw [he]; exact hm)

theorem right_analytic (e : Agrees K f) {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ f s := by
  have ha : LSeries.abscissaOfAbsConv (fun n => (TwistResidue.ideals K n : ℂ)) ≤
      ((1 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
      (fun k => show 0 ≤ TwistResidue.ideals K k from Nat.cast_nonneg _) zero_le_one hy
    exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using TwistResidue.mean K)
  have hlt : ((1 : ℝ) : EReal) < (s.re : EReal) := by exact_mod_cast hs
  have ht := LSeries_analyticOnNhd (fun n => (TwistResidue.ideals K n : ℂ)) s (ha.trans_lt hlt)
  have hz : AnalyticAt ℂ (dedekindZeta K) s := by
    simp only [TwistResidue.ideals, Complex.ofReal_natCast] at ht
    exact ht
  have he : dedekindZeta K =ᶠ[𝓝 s] f := by
    filter_upwards [(Complex.continuous_re.tendsto s).eventually (Ioi_mem_nhds hs)] with x hx
    exact (e x hx).symm
  exact (analyticAt_congr he).mp hz

#print axioms off
#print axioms boundary
#print axioms right_analytic
end TheEndOfRH.LiteratureRH.Descent.DedekindEdge
