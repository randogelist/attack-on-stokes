import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Actual Mathlib xi, not an arbitrary RH proposition or model zero predicate.
The completion and nonvanishing proofs adapt the supplied native archives.
-/

set_option autoImplicit false
noncomputable section
namespace AWPIRH

def xi (s : ℂ) : ℂ :=
  (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

def NontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧
    (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1

theorem xi_reflection (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem nontrivialZero_ne_zero {s : ℂ} (hs : NontrivialZero s) : s ≠ 0 := by
  intro h
  have hz := hs.1
  rw [h, riemannZeta_zero] at hz
  norm_num at hz

theorem gammaR_ne_zero_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) :
    s.Gammaℝ ≠ 0 := by
  intro hGamma
  rcases Complex.Gammaℝ_eq_zero_iff.mp hGamma with ⟨n, hn⟩
  cases n with
  | zero =>
      have hs0 : s = 0 := by simpa using hn
      exact nontrivialZero_ne_zero hs hs0
  | succ n =>
      apply hs.2.1
      refine ⟨n, ?_⟩
      simpa [Nat.cast_succ, neg_mul] using hn

theorem completedZeta_zero_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) :
    completedRiemannZeta s = 0 := by
  have hs0 := nontrivialZero_ne_zero hs
  have hg := gammaR_ne_zero_of_nontrivialZero hs
  have hd : completedRiemannZeta s / s.Gammaℝ = 0 := by
    calc
      _ = riemannZeta s := (riemannZeta_def_of_ne_zero hs0).symm
      _ = 0 := hs.1
  exact (div_eq_zero_iff.mp hd).resolve_right hg

theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) / 2) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  unfold xi
  field_simp [hs0, h1s]
  <;> ring

theorem xi_zero_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) : xi s = 0 := by
  rw [xi_eq_completed (nontrivialZero_ne_zero hs) hs.2.2,
    completedZeta_zero_of_nontrivialZero hs]
  simp

theorem zeta_zero_of_xi_zero {s : ℂ} (hs : xi s = 0) : riemannZeta s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num [xi] at hs
  have hraw : 1 + s * (s - 1) * completedRiemannZeta₀ s = 0 := by
    simpa [xi] using hs
  have h1ms : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hnum : s * completedRiemannZeta₀ s - 1 - s / (1 - s) = 0 := by
    calc
      _ = -(1 + s * (s - 1) * completedRiemannZeta₀ s) / (1 - s) := by
        field_simp [h1ms]
        <;> ring
      _ = 0 := by rw [hraw]; simp
  rw [riemannZeta_eq_mul_completedRiemannZeta₀, hnum]
  simp

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 :=
  fun hz => riemannZeta_ne_zero_of_one_le_re hs (zeta_zero_of_xi_zero hz)

end AWPIRH
