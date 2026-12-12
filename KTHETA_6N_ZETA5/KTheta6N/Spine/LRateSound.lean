import KTheta6N.Spine.LRateCertificate

/-! This establishes the meaning of each checked rational rounding and of any
checked list. The certificate's identification with the analytic profile is a
separate obligation. -/

namespace KTheta.Large.RateCertificate

/-- A checked signed integer really is a lower-rounded rational numerator.
    The sign of `t.num` is unrestricted. -/
theorem lower_le_piece (t : Piece) (h : checked t = true) :
    (t.lower : ℚ) / 1000000000000 ≤ (t.num : ℚ) / (t.den : ℚ) := by
  have hcheck : 0 < t.den ∧ t.lower * t.den ≤ 1000000000000 * t.num := by
    simpa only [checked, decide_eq_true_eq] using h
  have hden : (0 : ℚ) < (t.den : ℚ) := by
    exact_mod_cast hcheck.1
  have hcross : (t.lower : ℚ) * (t.den : ℚ) ≤
      (1000000000000 : ℚ) * (t.num : ℚ) := by
    exact_mod_cast hcheck.2
  rw [div_le_div_iff₀ (by norm_num) hden]
  linarith

/-- The combined rounded lower bound for any list of checked rational pieces. -/
theorem lower_sum_le_pieces (ts : List Piece) (h : ts.all checked = true) :
    ((ts.map Piece.lower).sum : ℚ) / 1000000000000 ≤
      (ts.map (fun t => (t.num : ℚ) / (t.den : ℚ))).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hh : checked t = true ∧ ts.all checked = true := by simpa using h
    have ha := lower_le_piece t hh.1
    have hb := ih hh.2
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    linarith

end KTheta.Large.RateCertificate
