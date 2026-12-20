import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Exterior
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# WX-05. Exterior estimates for products

Use real constants when estimating each factor. Round up once, after
multiplication, for the integer exponent in the vertical strip.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

def Controlled (f : ℂ → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 2 ≤ s.re →
    ‖f s‖ ≤ Real.exp (K * s.re * Real.log ‖s + 2‖)

theorem outer_re {s : ℂ} (hs : 2 ≤ s.re) : s.re ≤ ‖s + 2‖ ∧ 4 ≤ ‖s + 2‖ := by
  have hh := Complex.re_le_norm (s + 2)
  norm_num at hh
  constructor <;> linarith

theorem outer_log {s : ℂ} (hs : 2 ≤ s.re) : 1 ≤ Real.log ‖s + 2‖ := by
  have hh := (outer_re hs).2
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])

theorem scaled_log {r A x : ℝ} (hr : 0 < r) (hl : 1 ≤ Real.log r) (ha : 1 ≤ A)
    (hx : 0 < x) (hb : x ≤ A * r) : Real.log x ≤ A * Real.log r := by
  have hp : 0 < A := by linarith
  refine (Real.log_le_log hx hb).trans ?_
  rw [Real.log_mul hp.ne' hr.ne']
  nlinarith [Real.log_le_sub_one_of_pos hp]

namespace Controlled

variable {f g : ℂ → ℂ}

theorem of_le (hf : Controlled f) (h : ∀ s : ℂ, 2 ≤ s.re → ‖g s‖ ≤ ‖f s‖) :
    Controlled g := by
  obtain ⟨K, hk, hb⟩ := hf
  exact ⟨K, hk, fun s hs => (h s hs).trans (hb s hs)⟩

theorem mul (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun s => f s * g s) := by
  obtain ⟨K, hk, hb⟩ := hf
  obtain ⟨L, hl, hc⟩ := hg
  refine ⟨K + L, add_nonneg hk hl, fun s hs => ?_⟩
  rw [norm_mul, add_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hb s hs) (hc s hs) (norm_nonneg _) (Real.exp_pos _).le

theorem constant (a : ℂ) : Controlled (fun _ => a) := by
  refine ⟨‖a‖, norm_nonneg _, fun s hs => ?_⟩
  have h := le_mul_of_one_le_right (norm_nonneg a) (show 1 ≤ s.re by linarith)
  have he := le_mul_of_one_le_right ((norm_nonneg a).trans h) (outer_log hs)
  exact (h.trans he).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem linear (a : ℂ) : Controlled (fun s => s - a) := by
  let A := 1 + ‖a + 2‖
  have ha : 1 ≤ A := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨A, by linarith, fun s hs => ?_⟩
  change ‖s - a‖ ≤ _
  have hr := (outer_re hs).2
  have hl := outer_log hs
  have hu : ‖s - a‖ ≤ A * ‖s + 2‖ := by
    have hh := norm_sub_le (s + 2) (a + 2)
    rw [add_sub_add_right_eq_sub] at hh
    unfold A
    nlinarith [norm_nonneg (a + 2)]
  by_cases h : s - a = 0
  · rw [h, norm_zero]
    exact (Real.exp_pos _).le
  apply Real.le_exp_of_log_le
  refine (scaled_log (by linarith) hl ha (norm_pos_iff.mpr h) hu).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by linarith) (by linarith)) (by linarith)

theorem product {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Controlled (f i)) : Controlled (fun s => ∏ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using constant 1
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem integer (hf : Controlled f) :
    ∃ k : ℕ, ∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ Real.exp (k * s.re * Real.log ‖s + 2‖) := by
  obtain ⟨K, _, hb⟩ := hf
  refine ⟨⌈K⌉₊, fun s hs => (hb s hs).trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by linarith)) (by linarith [outer_log hs])

end Controlled

end Secondgen.Admission.OddURH.WX05

end
