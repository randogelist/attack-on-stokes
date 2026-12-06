import Frontdoor.VariableTailEdge
import Frontdoor.ArithmeticClosure
import Frontdoor.AnchorBridge
import Frontdoor.LocalizationEdge

/-!
# FRONTDOOR arithmetic from the constructive variable-tail bound

Exact prefix clearing converts the proved positive variable tail into the
required integer residual. The polynomial cutoff supplies a quadratic
envelope, which gives irrationality through the existing integer-form
soundness theorem. Its initial instance also gives interval localization.

The arithmetic certificate below has no call to either project research
axiom. The existing project assembly is deliberately left unchanged until
this independent module has matching native build evidence. Compactness,
perfectness, and critical Hausdorff measure are outside this module's scope.

Prepared proof source; native verification is a separate evidence gate.
-/

namespace NumberTheory.Frontdoor

theorem residual_eq_scaled_prefix_tail (b : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) =
      (denom b n : ℝ) * (value b c - finitePrefix b c n) := by
  rw [mul_sub, prefix_clearing b c n]

/-- The generic core's concrete residual conclusion is derived from
the actual convergent variable-digit series, without using that core. -/
theorem residual_weight_bound_of_variable_tail
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n : ℕ) :
    0 < (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ∧
      (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ≤
        2 / (weight b s n : ℝ) := by
  have htail := value_sub_finitePrefix_bounds b hb s hs ht c hc n
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have hwN : 0 < weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hw : (0 : ℝ) < (weight b s n : ℝ) := by exact_mod_cast hwN
  constructor
  · rw [residual_eq_scaled_prefix_tail]
    exact mul_pos hq htail.1
  · rw [residual_eq_scaled_prefix_tail]
    calc
      (denom b n : ℝ) * (value b c - finitePrefix b c n) ≤
          (denom b n : ℝ) *
            (2 / ((weight b s n : ℝ) * (denom b n : ℝ))) :=
        mul_le_mul_of_nonneg_left htail.2 hq.le
      _ = 2 / (weight b s n : ℝ) := by
        field_simp [ne_of_gt hq, ne_of_gt hw]
        <;> ring

/-- Same public residual shape as the existing project-core adapter. -/
theorem residual_of_variable_tail
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n : ℕ) :
    0 < (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ∧
      (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ≤
        2 / ((n : ℝ) + 3)^2 := by
  have hres := residual_weight_bound_of_variable_tail b hb s hs ht c hc n
  have hcutN : (n + 3)^2 ≤ weight b s n :=
    cutoff_le_weight b s n (cubic_cutoff b hb n)
  have hcutR : ((n : ℝ) + 3)^2 ≤ (weight b s n : ℝ) := by
    exact_mod_cast hcutN
  have hsquare : (0 : ℝ) < ((n : ℝ) + 3)^2 := by positivity
  have hw : (0 : ℝ) < (weight b s n : ℝ) := hsquare.trans_le hcutR
  have hbound : (2 : ℝ) / (weight b s n : ℝ) ≤
      2 / ((n : ℝ) + 3)^2 := by
    apply (div_le_div_iff₀ hw hsquare).2
    nlinarith only [hcutR]
  exact ⟨hres.1, hres.2.trans hbound⟩

theorem localized_of_variable_tail
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) :
    value b c ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ)) := by
  have hzero := residual_of_variable_tail b hb s hs ht c hc 0
  norm_num [prefixNum] at hzero
  apply located_of_initial_residual b hb (value b c)
  constructor <;> linarith [hzero.1, hzero.2]

theorem quadraticWitness_of_variable_tail
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) : QuadraticWitness (value b c) := by
  refine ⟨fun n => (prefixNum b c n : ℤ), fun n => (denom b n : ℤ), ?_⟩
  intro n
  simpa only [Int.cast_natCast] using residual_of_variable_tail b hb s hs ht c hc n

theorem irrational_of_variable_tail
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) : Irrational (value b c) := by
  exact irrational_of_quadraticWitness
    (quadraticWitness_of_variable_tail b hb s hs ht c hc)

/-- All seven arithmetic fields are supplied by constructive proof bodies.
This does not replace the topology or critical-measure research inputs. -/
theorem arithmeticCertificate_of_variable_tail (b : ℕ) (hb : 2 ≤ b) :
    ArithmeticCertificate b := by
  refine {
    alphabet_two := ?_
    alphabet_mono := ?_
    alphabet_zero := fun j => alphabet_zero_of_cutoff b j (cubic_cutoff b hb j)
    alphabet_one := fun j => alphabet_one_of_cutoff b j (cubic_cutoff b hb j)
    anchor_value := anchor_value b hb
    localized := localized_of_variable_tail b hb
    residual := residual_of_variable_tail b hb
  }
  · intro s _ _ j
    exact alphabet_ge_two_of_cutoff b s j (cubic_cutoff b hb j)
  · intro s t hs hst _ j
    exact alphabet_mono_parameter b s t j hs hst (cubic_cutoff b hb j)

theorem family_location_irrational_of_variable_tail (b : ℕ) (hb : 2 ≤ b) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x ∈ H b s,
      x ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ)) ∧ Irrational x := by
  exact location_irrational_of_arithmetic (arithmeticCertificate_of_variable_tail b hb)

end NumberTheory.Frontdoor
