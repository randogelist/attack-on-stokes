# Identical Lean 4.35 / 4.33 Core and SimpLemmas statements.
# Change whole identifiers only. Skip comments and quoted data.
/^[[:space:]]*--/b
/"/b
s/\<ite_eq_left\>/if_pos/g
s/\<ite_eq_right\>/if_neg/g
s/\<dite_eq_left\>/dif_pos/g
s/\<dite_eq_right\>/dif_neg/g
s/\<ite_eq_left_of_eq_true\>/ite_cond_eq_true/g
s/\<ite_eq_right_of_eq_false\>/ite_cond_eq_false/g
s/\<dite_eq_left_of_eq_true\>/dite_cond_eq_true/g
s/\<dite_eq_right_of_eq_false\>/dite_cond_eq_false/g
