import CXFourthConverse.Analytic.Spine.Perron
import CXFourthConverse.Analytic.Spine.Tent

/-!
The right-hand integral, the zero boxes, and the negative-even residues
all have limits independently of the remaining contour identity.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open Filter RHRed
open scoped Topology

/-- Finite contour expression. The height is k+2 and the negative-even
residues go through -2k. This is a difference of two sides of a proposed
identity, without assuming that any contour has already been moved. -/
def defect (k n : ℕ) : ℝ :=
  (vertical n ((k:ℝ)+2)).re - (n:ℝ)^2/2 + boxValue n k +
    ∑ j ∈ Finset.range k, trivialTerm n j

def tentError (n k : ℕ) : ℝ := second (defect k) n

/-- Arbitrarily small absolute errors on arbitrarily high truncations
for each individual tent. No uniformity in n is required. -/
def CofinalTentShift : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ k : ℕ, L ≤ k ∧ |tentError n k| < ε

def chosenDefect (H : Heights) (k n : ℕ) : ℝ :=
  (vertical n (H.val k)).re - (n:ℝ)^2/2 + chosenBox H n k +
    ∑ j ∈ Finset.range k, trivialTerm n j

private theorem height_tendsto (H : Heights) : Tendsto H.val atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with k hk
  linarith only [hN, (Nat.cast_le.mpr hk : (N:ℝ) ≤ k), H.lower k]

theorem chosenDefect_tendsto (H : Heights) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun k => chosenDefect H k n) atTop (𝓝 (residual n)) := by
  have hv : Tendsto (fun k : ℕ => (vertical n (H.val k)).re)
      atTop (𝓝 (primeSum n)) :=
    (Complex.continuous_re.tendsto _).comp ((vertical_limit n hn).comp (height_tendsto H))
  have ht := (trivial_summable n hn).hasSum.tendsto_sum_nat
  exact ((hv.sub_const ((n:ℝ)^2/2)).add (chosenBox_tendsto H n hn)).add ht

theorem chosenTent_tendsto (H : Heights) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun k => second (chosenDefect H k) n) atTop (𝓝 (second residual n)) := by
  exact ((chosenDefect_tendsto H (n+2) (by omega)).sub
    ((chosenDefect_tendsto H (n+1) (by omega)).const_mul 2)).add (chosenDefect_tendsto H n hn)

theorem tentError_tendsto (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (tentError n) atTop (𝓝 (second residual n)) :=
  chosenTent_tendsto integerHeights n hn

theorem tent_of_chosen_limits (h : ∀ n : ℕ, 1 ≤ n → ∃ H : Heights,
    Tendsto (fun k => second (chosenDefect H k) n) atTop (𝓝 0)) : TentFormula := by
  apply tent_iff_second.mpr
  intro n hn
  obtain ⟨H,hH⟩ := h n hn
  exact tendsto_nhds_unique (chosenTent_tendsto H n hn) hH

/-- The arithmetic Perron limit forces a unique candidate. Thus a cofinal
subsequence with errors approaching zero already suffices. -/
theorem cofinal_iff_tent : CofinalTentShift ↔ TentFormula := by
  rw [tent_iff_second]
  constructor
  · intro h n hn
    by_contra hne
    have hp : 0 < |second residual n| := abs_pos.mpr hne
    have hev : ∀ᶠ k in atTop, |second residual n|/2 < |tentError n k| :=
      (tentError_tendsto n hn).abs.eventually
        (Ioi_mem_nhds (half_lt_self hp))
    obtain ⟨L,hL⟩ := eventually_atTop.1 hev
    obtain ⟨k,hk,hsmall⟩ := h n hn _ (half_pos hp) L
    exact (not_lt_of_ge (hL k hk).le) hsmall
  · intro h n hn ε hε L
    have ht := tentError_tendsto n hn
    rw [h n hn] at ht
    obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop L).and
      ((Metric.tendsto_nhds.mp ht) ε hε)).exists
    exact ⟨k,hk,by simpa only [Real.dist_eq, sub_zero] using he⟩

theorem cofinal_iff_full_limit : CofinalTentShift ↔
    ∀ n : ℕ, 1 ≤ n → Tendsto (tentError n) atTop (𝓝 0) := by
  rw [cofinal_iff_tent, tent_iff_second]
  constructor
  · intro h n hn
    rw [← h n hn]
    exact tentError_tendsto n hn
  · exact fun h n hn => tendsto_nhds_unique (tentError_tendsto n hn) (h n hn)

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
