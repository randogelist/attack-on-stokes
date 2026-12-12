import BKQR_CERTIFICATE.Spine.Strip.Series
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.LinearCombination

/-!
The domain for analytic continuation omits 1 and 2. A value assigned to
a function at either of these two points is irrelevant to the strip.
The predicate below mentions neither irrationality nor the mixture.
-/

noncomputable section
namespace BKQ.Certificate.Strip
open Filter
open scoped Topology

def domain : Set ℂ := ({1, 2} : Set ℂ)ᶜ

def FromPrimePairs (B : ℂ → ℂ) : Prop :=
  ∃ c : ℕ → ℕ → ℝ, PairLaw c ∧ AnalyticOnNhd ℂ B domain ∧
    ∀ s : ℂ, 2 < s.re → HasBKSeries c s (B s)

/-- Existence avoids vacuous quantification over possible continuations.
The uniqueness theorem below identifies every such function on the strip. -/
def PrimeBKQRH : Prop := ∃ B : ℂ → ℂ, FromPrimePairs B ∧ BKQRH B

theorem strip_subset {s : ℂ} (hs : InStrip s) : s ∈ domain := by
  have hn : s ≠ 1 := by
    intro he
    have hu := hs.2
    rw [he, Complex.one_re] at hu
    exact (lt_irrefl _ hu)
  have ht : s ≠ 2 := by
    intro he
    have hu := hs.2
    rw [he] at hu
    norm_num at hu
  simp [domain, hn, ht]

theorem domain_preconnected : IsPreconnected domain := by
  have hd : 1 < Module.rank ℝ ℂ := by simp
  have hc : ({1, 2} : Set ℂ).Countable := (Set.countable_singleton 2).insert 1
  exact (hc.isConnected_compl_of_one_lt_rank hd).isPreconnected

theorem mixture_analytic : AnalyticOnNhd ℂ mixture domain := by
  intro s hs
  have h : s ≠ 1 ∧ s ≠ 2 := by simpa [domain, not_or] using hs
  have hs' : s - 1 ≠ 1 := by
    intro he
    apply h.2
    linear_combination he
  have hz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s h.1
  have hw : AnalyticAt ℂ riemannZeta (s - 1) := analyticOn_riemannZeta (s - 1) hs'
  have ht : AnalyticAt ℂ (fun z : ℂ => riemannZeta (z - 1)) s := by
    simpa only [sub_add_cancel] using hw.comp_sub 1
  have hc : AnalyticAt ℂ (fun _ : ℂ => 1 - (parameter : ℂ)) s := analyticAt_const
  have hd : AnalyticAt ℂ (fun _ : ℂ => (parameter : ℂ)) s := analyticAt_const
  exact ((hc.mul hz).add (hd.mul ht)).div_const (c := (4 : ℂ))

theorem continuation_formula {B : ℂ → ℂ} (hp : PrimeLimitEvaluation)
    (hb : FromPrimePairs B) {s : ℂ} (hs : InStrip s) :
    B s = blend parameter s / 4 := by
  obtain ⟨c, hc, ha, he⟩ := hb
  rw [hp c hc] at he
  have h3 : (3 : ℂ) ∈ domain := by norm_num [domain]
  have hid : Set.EqOn B mixture domain := by
    apply ha.eqOn_of_preconnected_of_eventuallyEq mixture_analytic domain_preconnected h3
    have hn : ∀ᶠ z in 𝓝 (3 : ℂ), 2 < z.re :=
      (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (2 : ℝ))) Complex.continuous_re).mem_nhds
        (by norm_num)
    filter_upwards [hn] with z hz
    exact series_unique (he z hz) (evaluated_series hz)
  exact hid (strip_subset hs)

end BKQ.Certificate.Strip
end
