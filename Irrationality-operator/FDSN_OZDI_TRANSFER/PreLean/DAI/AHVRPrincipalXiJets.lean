import FDSN_OZDI_TRANSFER.PreLean.DAI.AHVRCompletedZetaShiftAdapter
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Principal xi jets and the ordinary shift detector

The formula for principalXi is the pole-subtracted normalization of
OverflowResidueRH.entireRiemannXi. This file is independent of AHVRBuild.
AHVRPrincipalWitnessJets connects the two definitions and supplies the
real-axis response from a principal CharacterWitness.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open Filter CX01OZDI
open scoped Topology BigOperators

def principalXi (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * z * (z - 1) * completedRiemannZeta₀ z + 1 / 2

def principalArch (z : ℂ) : ℂ :=
  2 * (Complex.Gammaℝ z)⁻¹ / (z * (z - 1))

def principalXiResponse : ℂ → ℂ := deriv principalXi / principalXi

theorem principalXi_analyticAt (w : ℂ) : AnalyticAt ℂ principalXi w := by
  have hi : AnalyticAt ℂ (fun z : ℂ => z) w := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ : ℂ => (1 / 2 : ℂ)) w := analyticAt_const
  have ho : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) w := analyticAt_const
  exact (((hc.mul hi).mul (hi.sub ho)).mul
    (differentiable_completedZeta₀.analyticAt w)).add hc

theorem principalArch_analyticAt {w : ℂ} (hw : 1 < w.re) :
    AnalyticAt ℂ principalArch w := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
  have hi : AnalyticAt ℂ (fun z : ℂ => z) w := analyticAt_id
  have ho : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) w := analyticAt_const
  have ht : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) w := analyticAt_const
  exact (ht.mul (Complex.differentiable_Gammaℝ_inv.analyticAt w)).div
    (hi.mul (hi.sub ho)) (mul_ne_zero hw0 (sub_ne_zero.mpr hw1))

theorem riemannZeta_eq_principalXi_mul_arch {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = principalXi w * principalArch w := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
  have hd : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hxi : principalXi w =
      (1 / 2 : ℂ) * w * (w - 1) * completedRiemannZeta w := by
    rw [principalXi, completedRiemannZeta_eq, show 1 - w = -(w - 1) by ring]
    field_simp
    <;> ring
  rw [riemannZeta_def_of_ne_zero hw0, hxi, principalArch, div_eq_mul_inv]
  have hden : w * (w - 1) ≠ 0 := mul_ne_zero hw0 hd
  rw [← mul_div_assoc _ _ (w * (w - 1)), eq_div_iff hden]
  ring

theorem principalXi_ne_zero {w : ℂ} (hw : 1 < w.re) : principalXi w ≠ 0 := by
  intro h
  apply riemannZeta_ne_zero_of_one_le_re hw.le
  rw [riemannZeta_eq_principalXi_mul_arch hw, h, zero_mul]

theorem principalXiResponse_analyticAt {w : ℂ} (hw : 1 < w.re) :
    AnalyticAt ℂ principalXiResponse w :=
  (principalXi_analyticAt w).deriv.div (principalXi_analyticAt w) (principalXi_ne_zero hw)

/-- Differentiating xi' = xi q gives the complete exponential Bell recurrence. -/
theorem principalXi_jet_succ (n : ℕ) {w : ℂ} (hw : 1 < w.re) :
    iteratedDeriv (n + 1) principalXi w =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
        iteratedDeriv j principalXi w * iteratedDeriv (n - j) principalXiResponse w := by
  have h : deriv principalXi =ᶠ[𝓝 w] principalXi * principalXiResponse := by
    filter_upwards [(principalXi_analyticAt w).continuousAt.eventually_ne
      (principalXi_ne_zero hw)] with z hz
    change deriv principalXi z = principalXi z * (deriv principalXi z / principalXi z)
    rw [mul_comm, div_mul_cancel₀ _ hz]
  rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq n h]
  exact iteratedDeriv_mul (n := n) (principalXi_analyticAt w).contDiffAt
    (principalXiResponse_analyticAt hw).contDiffAt

/-- A concrete inhabitant of the adapter. The product identity is needed only
on the open half-plane containing the detector entries. -/
def principalXiProvider : PrincipalCompletedZetaJetProvider where
  xiJet w r := iteratedDeriv r principalXi w
  archJet w r := iteratedDeriv r principalArch w
  ordinaryJet w r := iteratedDeriv r riemannZeta w
  ordinary_eq_riemannZeta _ _ := rfl
  leibniz w m hw := by
    have hu : {z : ℂ | 1 < z.re} ∈ 𝓝 w :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw
    have h : riemannZeta =ᶠ[𝓝 w] principalXi * principalArch := by
      filter_upwards [hu] with z hz using riemannZeta_eq_principalXi_mul_arch hz
    rw [Filter.EventuallyEq.iteratedDeriv_eq m h,
      iteratedDeriv_mul (n := m) (principalXi_analyticAt w).contDiffAt
        (principalArch_analyticAt hw).contDiffAt]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- On a real interval an identified analytic response transfers all its
derivatives to a real-parameter function. No differentiation under a tsum. -/
theorem principalXiResponse_real_jets {T : ℝ → ℂ}
    (hT : ∀ t : ℝ, 1 < t → T t = principalXiResponse (t : ℂ)) (n : ℕ) :
    ∀ x : ℝ, 1 < x →
      iteratedDeriv n T x = iteratedDeriv n principalXiResponse (x : ℂ) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hT
  | succ n ih =>
    intro x hx
    have h : iteratedDeriv n T =ᶠ[𝓝 x]
        (fun y : ℝ => iteratedDeriv n principalXiResponse (y : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih y hy
    have ha : AnalyticAt ℂ (iteratedDeriv n principalXiResponse) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (principalXiResponse_analyticAt (w := (x : ℂ)) hx).iterated_deriv n
    rw [iteratedDeriv_succ, iteratedDeriv_succ, h.deriv_eq]
    exact ha.differentiableAt.hasDerivAt.comp_ofReal.deriv

/-- Depth d computes the first d jets. Each step reads only the preceding
table, with the normalization fixed by xi(x). -/
def principalXiTable (T : ℝ → ℂ) (x : ℝ) : ℕ → ℕ → ℂ
  | 0 => fun _ => principalXi (x : ℂ)
  | d + 1 => fun
    | 0 => principalXi (x : ℂ)
    | n + 1 => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
        principalXiTable T x d j * iteratedDeriv (n - j) T x

theorem principalXiTable_eq {T : ℝ → ℂ}
    (hT : ∀ t : ℝ, 1 < t → T t = principalXiResponse (t : ℂ))
    {x : ℝ} (hx : 1 < x) (d : ℕ) :
    ∀ r ≤ d, principalXiTable T x d r = iteratedDeriv r principalXi (x : ℂ) := by
  induction d with
  | zero =>
    intro r hr
    simp [Nat.eq_zero_of_le_zero hr, principalXiTable]
  | succ d ih =>
    intro r hr
    cases r with
    | zero => simp [principalXiTable]
    | succ n =>
      rw [principalXiTable, principalXi_jet_succ n (w := (x : ℂ)) hx]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (Nat.le_of_succ_le_succ hr)
      rw [ih j hjd, principalXiResponse_real_jets hT (n - j) x hx]

#print axioms principalXi_jet_succ
#print axioms principalXiProvider
#print axioms principalXiTable_eq

end FDSNOZDITransfer.PreLean.DAI
