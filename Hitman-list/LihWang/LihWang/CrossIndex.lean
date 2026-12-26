import LihWang.main

/-! Elaborate the exact declarations used in the paper-to-source index.
These checks resolve names and types. They do not certify the hypotheses. -/
namespace LihWang

#check Matrix.permanent
#check Matrix.permanent_transpose
#check Finset.prod_add
#check Finset.sum_range_succ'
#check Real.sq_sqrt

-- BX02g
#check X_row_sum
#check X_col_sum_on
#check X_abs_le
#check X_row_mean_abs_le
#check eq_J_of_one
#check line_eq_sum
#check coeff_vanish
#check scaled_square_sum
#check signed_cube_sum
#check quadratic_lower
#check cubic_lower

-- BX02g and BX02h, inputs which remain to be constructed
#check CycleInput.quadratic
#check CycleInput.cubic
#check CycleInput.weighted

-- BX02i
#check derangementWeight_nonneg
#check derangementWeight_row_sq
#check derangementWeight_col_sq
#check derangementWeight_product_le
#check rate_bound
#check weighted_to_geometric
#check geometric_of_cycles

-- BX02j and BX02k
#check linearTail
#check geoTail
#check curveTail
#check polyGap
#check gap_identity
#check bracket_full
#check bracket_half
#check curvature_bound
#check curvature128
#check chord128
#check chord32
#check chord16
#check one_row_cutoffs
#check row_cutoffs
#check LihWang.main
#check lih_wang_of_cycles

end LihWang
