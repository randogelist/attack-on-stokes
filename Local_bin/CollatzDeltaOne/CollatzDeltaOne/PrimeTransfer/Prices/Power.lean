import CollatzDeltaOne.PrimeTransfer.Prices.Batch

/-!
Binary exponentiation of the grid ratio, rounding upwards to 28
decimal places at intermediate steps and 17 places at the last step.
Each numerical check squares a rational and uses at most one extra
factor of the grid ratio.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem rate_step {a b : ℝ} {n : ℕ} (d : ℕ)
    (h : rate^n ≤ a) (hstep : a^2 * rate^d ≤ b) :
    rate^(n*2+d) ≤ b := by
  have hr : 0 ≤ rate := zero_le_one.trans rate_gt.le
  rw [pow_add, pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hr n) h 2)
    (pow_nonneg hr d)).trans hstep

theorem rate_power : rate^1073925 ≤ 60.14094839200584391 := by
  have h1 : rate^1 ≤ 1.000003814697265625 := by norm_num [rate]
  have h2 : rate^2 ≤ 1.0000076294090831652283668519 :=
    rate_step 0 h1 (by norm_num [rate])
  have h3 : rate^4 ≤ 1.0000152588763742134150177943 :=
    rate_step 0 h2 (by norm_num [rate])
  have h4 : rate^8 ≤ 1.0000305179855817350335639233 :=
    rate_step 0 h3 (by norm_num [rate])
  have h5 : rate^16 ≤ 1.0000610369025109140341152416 :=
    rate_step 0 h4 (by norm_num [rate])
  have h6 : rate^32 ≤ 1.0001220775305252961950544057 :=
    rate_step 0 h5 (by norm_num [rate])
  have h7 : rate^65 ≤ 1.0002479855926741704643022948 :=
    rate_step 1 h6 (by norm_num [rate])
  have h8 : rate^131 ≤ 1.0004998492716826563467605885 :=
    rate_step 1 h7 (by norm_num [rate])
  have h9 : rate^262 ≤ 1.0009999483926597143755171867 :=
    rate_step 0 h8 (by norm_num [rate])
  have h10 : rate^524 ≤ 1.0020008966821074114973567641 :=
    rate_step 0 h9 (by norm_num [rate])
  have h11 : rate^1048 ≤ 1.0040057969517472914424548794 :=
    rate_step 0 h10 (by norm_num [rate])
  have h12 : rate^2097 ≤ 1.0080314856329963861049797809 :=
    rate_step 1 h11 (by norm_num [rate])
  have h13 : rate^4195 ≤ 1.0161313522461701279772797145 :=
    rate_step 1 h12 (by norm_num [rate])
  have h14 : rate^8390 ≤ 1.0325229250176302739877322551 :=
    rate_step 0 h13 (by norm_num [rate])
  have h15 : rate^16780 ≤ 1.0661035906869629491330402709 :=
    rate_step 0 h14 (by norm_num [rate])
  have h16 : rate^33560 ≤ 1.1365768660756354330073613344 :=
    rate_step 0 h15 (by norm_num [rate])
  have h17 : rate^67120 ≤ 1.2918069724983129228178401195 :=
    rate_step 0 h16 (by norm_num [rate])
  have h18 : rate^134240 ≤ 1.6687652541952570001158832738 :=
    rate_step 0 h17 (by norm_num [rate])
  have h19 : rate^268481 ≤ 2.7847880966923746625493482480 :=
    rate_step 1 h18 (by norm_num [rate])
  have h20 : rate^536962 ≤ 7.7550447434795386529582667006 :=
    rate_step 0 h19 (by norm_num [rate])
  exact rate_step 1 h20 (by norm_num [rate])

#print axioms rate_power

end CollatzDeltaOne.PrimeTransfer.Prices
end
