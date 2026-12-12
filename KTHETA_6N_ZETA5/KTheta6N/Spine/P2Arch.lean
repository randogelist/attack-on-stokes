import KTheta6N.Spine.KThetaAnalyticBoxSound

/-!
Candidate building blocks for the interval certificate.  These lemmas establish
soundness of rational inputs and repeated addition on the fixed-point grid.
They do not assert soundness of the complete potential or energy calculation.
-/

namespace KTheta.Analytic.BoxSound

/-- The outward-rounded rational box encloses its rational value. -/
theorem rat_encloses (a b : ℤ) (hb : 0 < b) :
    Encloses (rat a b) ((a : ℝ) / (b : ℝ)) := by
  have hL : (a * scale / b) * b ≤ a * scale :=
    Int.ediv_mul_le (a * scale) (ne_of_gt hb)
  have haux : (-(a * scale) / b) * b ≤ -(a * scale) :=
    Int.ediv_mul_le (-(a * scale)) (ne_of_gt hb)
  have hU : a * scale ≤ ceilDiv (a * scale) b * b := by
    unfold ceilDiv
    nlinarith only [haux]
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hLR : (((a * scale / b : ℤ) : ℝ) * (b : ℝ)) ≤
      (a : ℝ) * (scale : ℝ) := by exact_mod_cast hL
  have hUR : (a : ℝ) * (scale : ℝ) ≤
      ((ceilDiv (a * scale) b : ℤ) : ℝ) * (b : ℝ) := by exact_mod_cast hU
  unfold Encloses
  refine ⟨?_, ?_, ?_⟩
  · simp [rat, hb]
  · change ((a * scale / b : ℤ) : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * (scale : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hbR]
    exact hLR
  · change ((a : ℝ) / (b : ℝ)) * (scale : ℝ) ≤
        ((ceilDiv (a * scale) b : ℤ) : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ hbR]
    exact hUR

/-- A successful extra Boolean check preserves an existing enclosure. -/
theorem withCheck_encloses {b : Box} {x : ℝ} (hx : Encloses b x)
    {v : Bool} (hv : v = true) : Encloses (withCheck b v) x := by
  rcases hx with ⟨hok, hlo, hhi⟩
  refine ⟨?_, ?_, ?_⟩
  · change (b.ok && v) = true
    simp [hok, hv]
  · exact hlo
  · exact hhi

/-- Every inhabited enclosure has its endpoints in the correct order. -/
theorem endpoints_ordered {b : Box} {x : ℝ} (hx : Encloses b x) : b.lo ≤ b.hi := by
  exact_mod_cast (le_trans hx.2.1 hx.2.2)

/-- Repeated addition of a box, starting from the exact zero box. -/
def natMulBox : ℕ → Box → Box
  | 0, _ => whole 0
  | n + 1, b => natMulBox n b + b

theorem natMulBox_encloses {b : Box} {x : ℝ} (hx : Encloses b x) (n : ℕ) :
    Encloses (natMulBox n b) ((n : ℝ) * x) := by
  induction n with
  | zero =>
      simpa [natMulBox] using (whole_encloses 0)
  | succ n ih =>
      have hs := add_encloses ih hx
      simpa only [natMulBox, Nat.cast_succ, add_mul, one_mul] using hs

end KTheta.Analytic.BoxSound
