import AttackOnTPC.RHTPC.ReverseProof.Spine.DiskFractions
import AttackOnTPC.RHTPC.ReverseProof.Spine.PoleZeros

/-!
# Locating poles in the normalized disk

Under the substitution w = s - r z, a zero ρ corresponds to the
denominator 1 - p z with p = r / (s - ρ). A disk with no zeros
gives ordinary continuation. A zero at s - r contributes the
distinguished nonzero term with p = 1.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology NNReal

namespace AttackOnTPC.RHTPC

def HasDiskPoles (v : ℕ → ℂ) (s : ℂ) (r : ℝ) : Prop :=
  ∃ (T : Finset ℂ) (A : ℂ → ℂ),
    (∀ p : ℂ, p ∈ T ↔ ∃ z ∈ rightZeros, ‖s - z‖ ≤ r ∧ p = (r : ℂ) / (s - z)) ∧
    (∀ p ∈ T, A p ≠ 0) ∧
    ∃ (f : ℂ → ℂ) (R : ℝ≥0), 1 < R ∧
      DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ)) ∧
      ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * v n)
        (f z + ∑ p ∈ T, A p / (1 - p*z))

theorem HasDiskPoles.regular {v : ℕ → ℂ} {s : ℂ} {r : ℝ}
    (h : HasDiskPoles v s r) (hz : ∀ z ∈ rightZeros, r < ‖s - z‖) :
    UnitContinuation v := by
  obtain ⟨T,A,hT,_,f,R,hR,hd,hv⟩ := h
  have he : T = ∅ := by
    ext p
    have hp : p ∉ T := by
      intro hm
      obtain ⟨z,hz',hle,_⟩ := (hT p).mp hm
      exact (hz z hz').not_ge hle
    simp [hp]
  refine ⟨f,R,hR,hd,?_⟩
  simpa only [he, Finset.sum_empty, add_zero] using hv

theorem HasDiskPoles.polar {v : ℕ → ℂ} {s : ℂ} {r : ℝ}
    (h : HasDiskPoles v s r) (hr : 0 < r) {ρ : ℂ}
    (hz : ρ ∈ rightZeros) (he : s - ρ = (r : ℂ)) :
    DiskFractions v := by
  classical
  obtain ⟨T,A,hT,hA,f,R,hR,hd,hv⟩ := h
  have h1 : (1 : ℂ) ∈ T := by
    refine (hT 1).mpr ⟨ρ,hz,?_,?_⟩
    · simpa only [he, Complex.norm_real, Real.norm_of_nonneg hr.le] using le_refl r
    · rw [he, div_self (Complex.ofReal_ne_zero.mpr hr.ne')]
  refine ⟨T.erase 1,A,A 1,by simp,hA 1 h1,f,R,hR,hd,?_⟩
  filter_upwards [hv] with z hsum
  rw [← Finset.add_sum_erase T (fun p => A p / (1 - p*z)) h1,
    one_mul, ← add_assoc] at hsum
  exact hsum

end AttackOnTPC.RHTPC
