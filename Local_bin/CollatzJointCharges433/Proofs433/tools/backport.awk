# Lean 4.33 compatibility for the locked Axiom Math source files.
# Require every replaced proof line to match and leave all other lines intact.
BEGIN {
  if (file == "CollatzPosDens/Case3/C3StageNext.lean") {
    before[65] = "  ite_eq_left (Or.inl h)"
    after[65] = "  if_pos (Or.inl h)"
    before[69] = "  ite_eq_left (Or.inr le_rfl)"
    after[69] = "  if_pos (Or.inr le_rfl)"
    before[73] = "  ite_eq_right (by omega)"
    after[73] = "  if_neg (by omega)"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrZeroCutoff.lean") {
    before[49] = "  ite_eq_left hh"
    after[49] = "  if_pos hh"
    before[53] = "  ite_eq_right (not_le.mpr hh)"
    after[53] = "  if_neg (not_le.mpr hh)"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrLipConst.lean") {
    before[64] = "  ite_eq_left_of_eq_true _ _ (eq_true ⟨h₁, h₂⟩)"
    after[64] = "  if_pos ⟨h₁, h₂⟩"
    before[68] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[68] = "  if_neg h"
    before[82] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[82] = "  rw [trLipConst_of_mem (c := 4) (by decide) (by decide), show (4 : ℤ).toNat = 4 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[86] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[86] = "  rw [trLipConst_of_mem (c := 5) (by decide) (by decide), show (5 : ℤ).toNat = 5 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[90] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[90] = "  rw [trLipConst_of_mem (c := 6) (by decide) (by decide), show (6 : ℤ).toNat = 6 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[94] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[94] = "  rw [trLipConst_of_mem (c := 7) (by decide) (by decide), show (7 : ℤ).toNat = 7 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
  }
  if (file == "CollatzPosDens/FirstCrossing/FcMgf.lean") {
    before[54] = "  convert hg using 1"
    after[54] = "  convert! hg using 1"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrCapUpper.lean") {
    before[129] = "  ite_eq_left_of_eq_true _ _ (eq_true h)"
    after[129] = "  if_pos h"
    before[133] = "  ite_eq_right_of_eq_false _ _ (eq_false h.not_gt)"
    after[133] = "  if_neg h.not_gt"
    before[167] = "  ite_eq_left_of_eq_true _ _ (eq_true h)"
    after[167] = "  if_pos h"
    before[174] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[174] = "  if_neg h"
    before[205] = "  ite_eq_left_of_eq_true _ _ (eq_true ⟨h₁, h₂⟩)"
    after[205] = "  if_pos ⟨h₁, h₂⟩"
    before[210] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[210] = "  if_neg h"
  }
  if (file == "CollatzPosDens/Renewal/RnGeom4.lean") {
    before[85] = "  convert (hasSum_geometric_of_lt_one (r := (11 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left"
    after[85] = "  convert! (hasSum_geometric_of_lt_one (r := (11 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left"
  }
  if (file == "CollatzPosDens/Renewal/RnPascal.lean") {
    before[134] = "  convert this using 1"
    after[134] = "  convert! this using 1"
  }
  if (file == "CollatzPosDens/Mixing/MxTailStep.lean") {
    before[60] = "    convert this.mul_left (3 * (4 : ℝ)⁻¹ / x) using 1"
    after[60] = "    convert! this.mul_left (3 * (4 : ℝ)⁻¹ / x) using 1"
    before[73] = "    convert (hhs.summable.sub hgs).div_const 3 using 1"
    after[73] = "    convert! (hhs.summable.sub hgs).div_const 3 using 1"
  }
  if (file == "CollatzPosDens/Mixing/MxShLatticeSum.lean") {
    before[117] = "      convert this using 2"
    after[117] = "      rw [← sub_div, show ((i : ℝ) + 1 - c) - ((i : ℝ) - c) = 1 by ring] at this"
    before[118] = "      field_simp"
    after[118] = "      exact this"
    before[119] = "      ring"
    after[119] = ""
    before[134] = "      convert this using 2"
    after[134] = "      rw [← sub_div, show ((i : ℝ) - c) - ((i : ℝ) - 1 - c) = 1 by ring] at this"
    before[135] = "      field_simp"
    after[135] = "      exact this"
    before[136] = "      ring"
    after[136] = ""
  }
}
{
  if (FNR in before) {
    if ($0 != before[FNR]) {
      print "Unexpected source at " file ":" FNR > "/dev/stderr"
      exit 1
    }
    $0 = after[FNR]
    delete before[FNR]
    changed++
  }
  if ($NF == "Mathlib.Basic.Real.Basic" && $0 ~ /^(public )?import /) {
    sub(/Mathlib\.Basic\.Real\.Basic$/, "Mathlib.Data.Real.Basic")
    changed++
  }
  if ($NF == "Mathlib.Basic.ENNReal.Real" && $0 ~ /^(public )?import /) {
    sub(/Mathlib\.Basic\.ENNReal\.Real$/, "Mathlib.Data.ENNReal.Real")
    changed++
  }
  if ($NF == "Mathlib.InformationTheory.Coding.PrefixFree" && $0 ~ /^(public )?import /) {
    sub(/Mathlib\.InformationTheory\.Coding\.PrefixFree$/, "JC433PrefixFree")
    changed++
  }
  print
}
END {
  for (line in before) {
    print "Missing source at " file ":" line > "/dev/stderr"
    exit 1
  }
  if (!changed) {
    print "No match in " file > "/dev/stderr"
    exit 1
  }
}
