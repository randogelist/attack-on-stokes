import FrontierSuper.Arithmetic
import Mathlib.Data.ENNReal.Real
import Mathlib.Analysis.Complex.Basic

/-! Literal nested liminf/inf/limsup/sup semantics in extended nonnegative
reals. No exchange of cutoffs, no compactness hypothesis hidden in the proof. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped ENNReal Topology
namespace FrontierSuper

abbrev Spectrum := ℕ → ℕ → ℕ → ℕ → ℂ → ℂ

def sigmaStar : ℂ := 4 / 5

def OnCircle (s : ℂ) : Prop := ‖s - 1‖ = (1 / 5 : ℝ)

theorem sigmaStar_onCircle : OnCircle sigmaStar := by
  unfold OnCircle sigmaStar
  have h : (4 / 5 : ℂ) - 1 = ((-(1 / 5 : ℝ)) : ℂ) := by
    norm_num
  rw [h, norm_neg, Complex.norm_real]
  norm_num

def circleSup (J : Spectrum) (X m H Y : ℕ) : ℝ≥0∞ :=
  ⨆ s : {z : ℂ // OnCircle z}, ENNReal.ofReal ‖J X m H Y s.1‖

def yTail (J : Spectrum) (X m H Y₀ : ℕ) : ℝ≥0∞ :=
  ⨆ Y : {n : ℕ // Y₀ ≤ n}, circleSup J X m H Y.1

def yLimsup (J : Spectrum) (X m H : ℕ) : ℝ≥0∞ :=
  ⨅ Y₀ : ℕ, yTail J X m H Y₀

def hTail (J : Spectrum) (X m H₀ : ℕ) : ℝ≥0∞ :=
  ⨆ H : {n : ℕ // H₀ ≤ n}, yLimsup J X m H.1

def hLimsup (J : Spectrum) (X m : ℕ) : ℝ≥0∞ :=
  ⨅ H₀ : ℕ, hTail J X m H₀

def mInf (J : Spectrum) (X : ℕ) : ℝ≥0∞ :=
  ⨅ m : {n : ℕ // X ≤ n}, hLimsup J X m.1

def xTail (J : Spectrum) (X₀ : ℕ) : ℝ≥0∞ :=
  ⨅ X : {n : ℕ // X₀ ≤ n}, mInf J X.1

def frontierValue (J : Spectrum) : ℝ≥0∞ :=
  ⨆ X₀ : ℕ, xTail J X₀

/-- The frozen definition, in the exact stated order of quantifiers. -/
def FRONTIER_SUPER_COFINAL (J : Spectrum) : Prop := frontierValue J < ⊤

/-- Finite tail version: existence of a single common spectral ceiling. -/
def CofinalTailBound (J : Spectrum) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X₀ : ℕ,
    ∃ X : ℕ, X₀ ≤ X ∧ ∃ m : ℕ, X ≤ m ∧
      ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℕ,
        ∀ Y : ℕ, Y₀ ≤ Y → ∀ s : ℂ, OnCircle s → ‖J X m H Y s‖ ≤ C

private theorem index_of_iInf_lt {ι : Type*} (f : ι → ℝ≥0∞) {b : ℝ≥0∞}
    (h : (⨅ i, f i) < b) : ∃ i, f i < b := by
  classical
  by_contra hn
  have hle : b ≤ ⨅ i, f i := le_iInf (fun i =>
    le_of_not_gt (fun hi => hn ⟨i, hi⟩))
  exact (not_lt_of_ge hle) h

theorem frontier_to_tail (J : Spectrum) (hf : FRONTIER_SUPER_COFINAL J) :
    CofinalTailBound J := by
  classical
  let C : ℝ := (frontierValue J).toReal + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : frontierValue J < ENNReal.ofReal C := by
    calc
      frontierValue J = ENNReal.ofReal (frontierValue J).toReal :=
        (ENNReal.ofReal_toReal (ne_of_lt hf)).symm
      _ < ENNReal.ofReal C := (ENNReal.ofReal_lt_ofReal_iff hC).2 (by dsimp [C]; linarith)
  refine ⟨C, le_of_lt hC, ?_⟩
  intro X₀
  have h₀ : xTail J X₀ < ENNReal.ofReal C :=
    (le_iSup (xTail J) X₀).trans_lt hb
  obtain ⟨X, hX⟩ := index_of_iInf_lt
    (fun X : {n : ℕ // X₀ ≤ n} => mInf J X.1) h₀
  obtain ⟨m, hm⟩ := index_of_iInf_lt
    (fun m : {n : ℕ // X.1 ≤ n} => hLimsup J X.1 m.1) hX
  obtain ⟨H₀, hH₀⟩ := index_of_iInf_lt (hTail J X.1 m.1) hm
  refine ⟨X.1, X.2, m.1, m.2, H₀, ?_⟩
  intro H hH
  have hH' : yLimsup J X.1 m.1 H < ENNReal.ofReal C :=
    (le_iSup (fun h : {n : ℕ // H₀ ≤ n} => yLimsup J X.1 m.1 h.1)
      ⟨H, hH⟩).trans_lt hH₀
  obtain ⟨Y₀, hY₀⟩ := index_of_iInf_lt (yTail J X.1 m.1 H) hH'
  refine ⟨Y₀, ?_⟩
  intro Y hY s hs
  have hCircle : circleSup J X.1 m.1 H Y ≤ yTail J X.1 m.1 H Y₀ :=
    le_iSup (fun y : {n : ℕ // Y₀ ≤ n} => circleSup J X.1 m.1 H y.1) ⟨Y, hY⟩
  have hPoint : ENNReal.ofReal ‖J X.1 m.1 H Y s‖ ≤ circleSup J X.1 m.1 H Y :=
    le_iSup (fun z : {z : ℂ // OnCircle z} => ENNReal.ofReal ‖J X.1 m.1 H Y z.1‖) ⟨s, hs⟩
  exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt hC)).1
    (hPoint.trans (hCircle.trans (le_of_lt hY₀)))

theorem tail_to_frontier (J : Spectrum) (ht : CofinalTailBound J) :
    FRONTIER_SUPER_COFINAL J := by
  obtain ⟨C, hC, ht⟩ := ht
  have hb : frontierValue J ≤ ENNReal.ofReal C := by
    unfold frontierValue
    apply iSup_le
    intro X₀
    obtain ⟨X, hX, m, hm, H₀, hH⟩ := ht X₀
    apply (iInf_le (fun x : {n : ℕ // X₀ ≤ n} => mInf J x.1) ⟨X, hX⟩).trans
    apply (iInf_le (fun x : {n : ℕ // X ≤ n} => hLimsup J X x.1) ⟨m, hm⟩).trans
    apply (iInf_le (hTail J X m) H₀).trans
    unfold hTail
    apply iSup_le
    intro H
    obtain ⟨Y₀, hY⟩ := hH H.1 H.2
    apply (iInf_le (yTail J X m H.1) Y₀).trans
    unfold yTail
    apply iSup_le
    intro Y
    unfold circleSup
    apply iSup_le
    intro s
    exact ENNReal.ofReal_le_ofReal (hY Y.1 Y.2 s.1 s.2)
  exact hb.trans_lt ENNReal.ofReal_lt_top

theorem FRONTIER_SUPER_COFINAL_IFF_TAIL (J : Spectrum) :
    FRONTIER_SUPER_COFINAL J ↔ CofinalTailBound J :=
  ⟨frontier_to_tail J, tail_to_frontier J⟩

/-- Iterated scalar limits, with Y taken first and H second. -/
def IteratedLimitAt (f : ℕ → ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ g : ℕ → ℂ, (∀ H : ℕ, Tendsto (f H) atTop (𝓝 (g H))) ∧
    Tendsto g atTop (𝓝 z)

theorem iterated_limit_norm_bound (f : ℕ → ℕ → ℂ) (z : ℂ) (C : ℝ)
    (hLim : IteratedLimitAt f z)
    (ht : ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℕ,
      ∀ Y : ℕ, Y₀ ≤ Y → ‖f H Y‖ ≤ C) : ‖z‖ ≤ C := by
  obtain ⟨g, hg, hz⟩ := hLim
  obtain ⟨H₀, hH⟩ := ht
  have hgBound : ∀ H : ℕ, H₀ ≤ H → ‖g H‖ ≤ C := by
    intro H hH'
    obtain ⟨Y₀, hY⟩ := hH H hH'
    exact le_of_tendsto (hg H).norm (eventually_atTop.2 ⟨Y₀, hY⟩)
  exact le_of_tendsto hz.norm (eventually_atTop.2 ⟨H₀, hgBound⟩)

/-- Transfer a single real spectral sample into positive finite mass.
The error budget is a separate premise, so it cannot hide cancellation. -/
def ScalarTransfer (P : ℕ → ℕ → Prop) (L : ℕ → ℕ → ℂ) (κ : ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ X m : ℕ, 1 ≤ X → X ≤ m →
    |κ * (L X m).re - Q P X m| ≤ E

theorem cofinal_spectrum_to_mass (J : Spectrum) (P : ℕ → ℕ → Prop)
    (L : ℕ → ℕ → ℂ) (κ : ℝ)
    (hLim : ∀ X m : ℕ, IteratedLimitAt (fun H Y => J X m H Y sigmaStar) (L X m))
    (hTransfer : ScalarTransfer P L κ) (hf : FRONTIER_SUPER_COFINAL J) :
    CofinalMassBound P := by
  obtain ⟨C, _hC, hBound⟩ := frontier_to_tail J hf
  obtain ⟨E, _hE, hTransfer⟩ := hTransfer
  refine ⟨|κ| * C + E, ?_⟩
  intro X₀
  obtain ⟨X, hX, m, hm, H₀, hH⟩ := hBound (max X₀ 1)
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 1).trans hX
  have hX₁ : 1 ≤ X := (le_max_right X₀ 1).trans hX
  have hz : ‖L X m‖ ≤ C := by
    apply iterated_limit_norm_bound _ _ C (hLim X m)
    refine ⟨H₀, ?_⟩
    intro H hh
    obtain ⟨Y₀, hY⟩ := hH H hh
    exact ⟨Y₀, fun Y hy => hY Y hy sigmaStar sigmaStar_onCircle⟩
  have hr : |(L X m).re| ≤ C := (Complex.abs_re_le_norm _).trans hz
  have hk : |κ * (L X m).re| ≤ |κ| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg κ)
  have hs : κ * (L X m).re ≤ |κ| * C := (le_abs_self _).trans hk
  have he := (abs_le.mp (hTransfer X m hX₁ hm)).1
  exact ⟨X, hX₀, m, hm, by linarith⟩

end FrontierSuper
