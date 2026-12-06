import Frontdoor.NativeArithmetic

/-!
# FRONTDOOR residual bridge from the actual variable-digit series

The legacy public adapter names are retained. Their proofs now use the
native tail/residual construction; neither project research axiom is used.
The source is ready for its separate native bridge check.
-/

namespace NumberTheory.Frontdoor

theorem residual_of_project_core (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1) (c : ℕ → ℕ) (hc : Admissible b s c)
    (n : ℕ) :
    0 < (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ∧
      (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ≤
        2 / ((n : ℝ) + 3)^2 := by
  exact residual_of_variable_tail b hb s hs ht c hc n

theorem localized_of_project_core (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1) (c : ℕ → ℕ) (hc : Admissible b s c) :
    value b c ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ)) := by
  exact localized_of_variable_tail b hb s hs ht c hc

end NumberTheory.Frontdoor
