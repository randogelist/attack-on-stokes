import Mathlib

/-! The real-scale thirteenth moment in (77) and the finite zero counts.
The native specialization of the block is in Spine.Native. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical Asymptotics

def a₂ : ℝ :=
  17 / 4 - (43015 / 100000 : ℝ) *
    (1 + Real.log (13 / (4 * (43015 / 100000 : ℝ))))

def reference77 (U : ℝ) : ℝ := U ^ a₂ * Real.sqrt (Real.log U)

/-- Use the supplied prime support through floor(2U). The endpoints in
the trace variable are strict, unlike the upper end of the norm block. -/
def bandMass {V : Type*} (through : ℕ → Finset V) (q : V → ℕ)
    (x : V → ℝ) (U : ℝ) : ℝ :=
  ∑ v ∈ (through ⌊2 * U⌋₊).filter (fun v =>
      U < (q v : ℝ) ∧ (q v : ℝ) ≤ 2 * U ∧
      U ^ (216663 / 1000000 : ℝ) < x v ∧
      x v < U ^ (2166674 / 10000000 : ℝ)),
    x v ^ 13 * Real.log (q v : ℝ)

def Band77 (T : ℝ → ℝ) : Prop := T =o[atTop] reference77

def Threat (T : ℝ → ℝ) (c U : ℝ) : Prop := c * reference77 U ≤ |T U|

theorem band_of_no_threat {T : ℝ → ℝ}
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ U : ℝ in atTop, ¬ Threat T c U) :
    Band77 T := by
  unfold Band77
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [h c hc] with U hU
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  unfold Threat at hU
  exact (lt_of_not_ge hU).le.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le)

/-- Every conductor chart used here tends to infinity for a positive rate. -/
def logChart (rate U : ℝ) : ℝ := rate * Real.log U

theorem logChart_limit {rate : ℝ} (h : 0 < rate) :
    Tendsto (logChart rate) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (b / rate))] with U hU
  unfold logChart
  rw [mul_comm rate]
  exact (div_le_iff₀ h).mp hU

def powerChart (rate U : ℝ) : ℝ := Real.exp (logChart rate U)

theorem powerChart_limit {rate : ℝ} (h : 0 < rate) :
    Tendsto (powerChart rate) atTop atTop :=
  Real.tendsto_exp_atTop.comp (logChart_limit h)

/-- M indexes prime moduli. X indexes characters before squaring.
For a genuine application, zeros l x v must list all distinct zeros of
the twist by x² in the height window centered at v down to 0.933315.
The code filters this support and counts multiplicities separately.
Representation of this analytic data is external. -/
structure Twists (M X : Type*) where
  norm : M → ℕ
  allowed : M → Prop
  cap : M → Finset X
  freq : X → ℝ
  orderSq : M → X → ℕ
  zeros : M → X → ℝ → Finset ℂ
  mult : M → X → ℂ → ℕ
  magnitude : ℝ → M → X → ℝ

variable {M X : Type*}

namespace Twists

def atMod (D : Twists M X) (R : ℝ) (l : M) : Prop :=
  D.allowed l ∧ Real.exp R < (D.norm l : ℝ) ∧ (D.norm l : ℝ) ≤ 2 * Real.exp R

def rect (D : Twists M X) (l : M) (x : X) (β v : ℝ) : Finset ℂ :=
  (D.zeros l x v).filter (fun z => β ≤ z.re ∧ |z.im - v| ≤ 2)

def distinctLow (D : Twists M X) (l : M) (x : X) : ℕ :=
  (D.rect l x (933315 / 1000000) 0).card

def distinctHigh (D : Twists M X) (l : M) (x : X) (v : ℝ) : ℕ :=
  (D.rect l x (9333155 / 10000000) v).card

def counted (D : Twists M X) (l : M) (x : X) : ℕ :=
  ∑ z ∈ D.rect l x (9333155 / 10000000) 0, D.mult l x z

def generators (D : Twists M X) (l : M) (R : ℝ) : Finset X :=
  (D.cap l).filter (fun x => Real.exp ((99 / 100 : ℝ) * R) < (D.orderSq l x : ℝ))

theorem distinctHigh_le_low (D : Twists M X) (l : M) (x : X) :
    D.distinctHigh l x 0 ≤ D.distinctLow l x := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hm, hβ, ht⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hm, le_trans (by norm_num :
    (933315 / 1000000 : ℝ) ≤ 9333155 / 10000000) hβ, ht⟩

theorem distinctHigh_le_counted (D : Twists M X) (l : M) (x : X)
    (h : ∀ z ∈ D.rect l x (9333155 / 10000000) 0, 1 ≤ D.mult l x z) :
    D.distinctHigh l x 0 ≤ D.counted l x := by
  unfold distinctHigh counted
  have hs : (∑ _z ∈ D.rect l x (9333155 / 10000000) 0, (1 : ℕ)) ≤
      ∑ z ∈ D.rect l x (9333155 / 10000000) 0, D.mult l x z := Finset.sum_le_sum h
  simpa using hs

end Twists
end R07GL2.Scaled.R12
end
