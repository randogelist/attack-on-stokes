import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS01_KX04_POLYNOMIAL_FIBERS.supplication_01.FiberDonor
import Frontdoor.NativeArithmetic
import Frontdoor.NativeTopology
import Frontdoor.PrefixSeparationEdge
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators


/-- Each prefix numerator is determined by the real value: its residual
is strictly between zero and one. -/
theorem cs01_value_injective (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) :
    Function.Injective (fun c : FrontdoorCode b σ => value b c.val) := by
  intro c d he
  change value b c.val = value b d.val at he
  have hp (n : ℕ) : prefixNum b c.val n = prefixNum b d.val n := by
    have hc := residual_of_variable_tail b hb σ hs ht c.val c.property n
    have hd := residual_of_variable_tail b hb σ hs ht d.val d.property n
    have hsmall : (2 : ℝ) / ((n : ℝ) + 3)^2 < 1 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      apply (div_lt_iff₀ (by positivity : 0 < ((n : ℝ) + 3)^2)).2
      nlinarith only [hn, sq_nonneg (n : ℝ)]
    have hc1 := hc.2.trans_lt hsmall
    have hd1 := hd.2.trans_lt hsmall
    rw [he] at hc hc1
    have hcd : (prefixNum b c.val n : ℝ) <
        (prefixNum b d.val n : ℝ) + 1 := by
      linarith only [hc.1, hd1]
    have hdc : (prefixNum b d.val n : ℝ) <
        (prefixNum b c.val n : ℝ) + 1 := by
      linarith only [hd.1, hc1]
    have hcdN : prefixNum b c.val n < prefixNum b d.val n + 1 := by
      exact_mod_cast hcd
    have hdcN : prefixNum b d.val n < prefixNum b c.val n + 1 := by
      exact_mod_cast hdc
    omega
  apply Subtype.ext
  funext j
  exact prefixNum_eq_imp_eq_before b c.val d.val (j+1)
    (fun k _ => (c.property k).2.trans_lt (alphabet_lt_ratio b hb σ k))
    (fun k _ => (d.property k).2.trans_lt (alphabet_lt_ratio b hb σ k))
    (hp (j+1)) j (Nat.lt_succ_self j)

def rcCodeToH (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) : H b σ :=
  ⟨value b c.val, ⟨c.val, c.property, rfl⟩⟩

theorem cs01_codeToH_bijective (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) :
    Function.Bijective (rcCodeToH b σ) := by
  constructor
  · intro c d he
    exact cs01_value_injective b σ hb hs ht (congrArg Subtype.val he)
  · intro x
    obtain ⟨c, hc, hcx⟩ := x.property
    exact ⟨⟨c, hc⟩, Subtype.ext hcx⟩

theorem cs01_codeToH_continuous (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) :
    Continuous (rcCodeToH b σ) :=
  (continuousOn_value_of_variable_tail b hb σ).domRestrict.subtype_mk _

def rcCodeHomeomorph (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) :
    FrontdoorCode b σ ≃ₜ H b σ := by
  letI : CompactSpace (FrontdoorCode b σ) :=
    isCompact_iff_compactSpace.mp (isCompact_admissible b σ)
  let e := Equiv.ofBijective (rcCodeToH b σ)
    (cs01_codeToH_bijective b σ hb hs ht)
  have he : Continuous e := cs01_codeToH_continuous b σ hb
  exact he.homeoOfEquivCompactToT2

/-- Zero extension is irrelevant outside H; all main assertions stay in H. -/
def rcReadout (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (x : ℝ) (i : DirichletLIndex) : ℂ := by
  classical
  exact if hx : x ∈ H b σ then
    dirichletLSeries b σ ((rcCodeHomeomorph b σ hb hs ht).symm ⟨x, hx⟩) i
    else 0

theorem cs01_readout_at_code (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) :
    rcReadout b σ hb hs ht (value b c.val) i = dirichletLSeries b σ c i := by
  classical
  have hm : value b c.val ∈ H b σ := ⟨c.val, c.property, rfl⟩
  rw [rcReadout, dif_pos hm]
  change dirichletLSeries b σ
    ((rcCodeHomeomorph b σ hb hs ht).symm
      (rcCodeHomeomorph b σ hb hs ht c)) i = _
  rw [Homeomorph.symm_apply_apply]

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
