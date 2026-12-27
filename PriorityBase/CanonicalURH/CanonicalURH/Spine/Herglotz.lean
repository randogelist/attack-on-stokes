import CanonicalURH.Spine.Public
import CanonicalURH.Spine.Sample

/-! Public BX08 observation on the original binary Herglotz orbit.
The energy here is the squared real reading at one time. -/
set_option autoImplicit false
noncomputable section
namespace URH.Herglotz

open EmporerAllDimensions.HerglotzDynamics
open EmporerAllDimensions.HerglotzDynamics.Cross
open scoped Classical

def model (C : Set ℂ) (t : ℕ) : Model :=
  shift^[t] (origin (CanonicalURH.cuspRows C))

def observation (C : Set ℂ) (t : ℕ) : ℝ := sample (model C t)

def energy (C : Set ℂ) (t : ℕ) : ℝ := (observation C t) ^ 2

/-- The same branch holds for the entire matrix at every shift, including zero. -/
theorem dichotomy {C : Set ℂ} (h : CanonicalURH.Twists C) :
    (URH.Line C ∧ ∀ t : ℕ, model C t = basePoint ∧
      observation C t = 0 ∧ energy C t = 0) ∨
    (¬ URH.Line C ∧ ∀ t : ℕ, model C t = CanonicalURH.alarm ∧
      observation C t = (∑' k : ℕ, 2 / (1 + (4 : ℝ) ^ (k * (k+1)))) ∧
      1 ≤ observation C t ∧ 1 ≤ energy C t) := by
  by_cases hc : CanonicalURH.Line C
  · refine Or.inl ⟨hc, ?_⟩
    intro t
    have hz : observation C t = 0 := (CanonicalURH.observation_zero h t).mp hc
    refine ⟨?_, hz, ?_⟩
    · rw [model, CanonicalURH.matrix_split h t, if_pos hc]
    · simp [energy, hz]
  · refine Or.inr ⟨hc, ?_⟩
    intro t
    obtain ⟨he,hb⟩ := CanonicalURH.fixed_alarm h hc t
    have hg : 1 ≤ observation C t := hb
    refine ⟨?_, he.trans CanonicalURH.alarm_series, hg, ?_⟩
    · rw [model, CanonicalURH.matrix_split h t, if_neg hc]
    · unfold energy
      nlinarith only [hg, sq_nonneg (observation C t - 1)]

/-- The energy detects the cuspidal sector. The other two conditions
remain necessary for the complete registry. -/
theorem canonical_iff {D : Type*} (R : URH.Registry D) (s : R.Inputs)
    (c : R.ClassicalTotal) (h : CanonicalURH.Twists (R.zeros .cusp)) (t : ℕ) :
    URH.Canonical R ↔ R.MotiveTotal ∧ energy (R.zeros .cusp) t = 0 ∧
      URH.Line (R.zeros .motive \ R.zeros .cusp) := by
  rw [energy, sq_eq_zero_iff]
  exact (R.complete_split s c).trans
    (and_congr Iff.rfl (and_congr (CanonicalURH.observation_zero h t) Iff.rfl))


end URH.Herglotz
end
