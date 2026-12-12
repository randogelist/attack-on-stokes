import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.ReduceModChar

/-! Single-base Lucas certificates for the ten BKQR level-16 primes.
The only small-factor primality tests here have inputs at most 311.
All large-power calculations use reduction in ZMod. -/

namespace BKQ.Certificate.Lucas

private def Covers (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → P q

private theorem covers_mul {P : ℕ → Prop} {m n : ℕ} (hm : Covers P m)
    (hn : Covers P n) : Covers P (m * n) := by
  intro q hq h
  rcases hq.dvd_mul.mp h with h | h
  · exact hm q hq h
  · exact hn q hq h

private theorem covers_power {P : ℕ → Prop} {q k : ℕ} (hq : q.Prime)
    (h : P q) : Covers P (q ^ k) := by
  intro r hr hrq
  have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrq)
  exact he.symm ▸ h

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem left0 : Nat.Prime 83691159552001 := by
  apply lucas_primality 83691159552001 (31 : ZMod 83691159552001)
  · change (31 : ZMod 83691159552001) ^ (83691159552000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (31 : ZMod 83691159552001) ^ ((83691159552000 : ℕ) / q) ≠ 1)
      (2 ^ 17 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 17) (by decide) ?_)
      (covers_power (q := 3) (k := 6) (by decide) ?_))
      (covers_power (q := 5) (k := 3) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 1) (by decide) ?_))
    · change (31 : ZMod 83691159552001) ^ (41845579776000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 83691159552001) ^ (27897053184000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 83691159552001) ^ (16738231910400 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 83691159552001) ^ (11955879936000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 83691159552001) ^ (7608287232000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 83691159552001) ^ (6437781504000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem right0 : Nat.Prime 4268249137152001 := by
  apply lucas_primality 4268249137152001 (53 : ZMod 4268249137152001)
  · change (53 : ZMod 4268249137152001) ^ (4268249137152000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (53 : ZMod 4268249137152001) ^ ((4268249137152000 : ℕ) / q) ≠ 1)
      (2 ^ 17 * 3 ^ 7 * 5 ^ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 17) (by decide) ?_)
      (covers_power (q := 3) (k := 7) (by decide) ?_))
      (covers_power (q := 5) (k := 3) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 1) (by decide) ?_))
      (covers_power (q := 17) (k := 1) (by decide) ?_))
    · change (53 : ZMod 4268249137152001) ^ (2134124568576000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (53 : ZMod 4268249137152001) ^ (1422749712384000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (53 : ZMod 4268249137152001) ^ (853649827430400 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (53 : ZMod 4268249137152001) ^ (609749876736000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (53 : ZMod 4268249137152001) ^ (388022648832000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (53 : ZMod 4268249137152001) ^ (328326856704000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (53 : ZMod 4268249137152001) ^ (251073478656000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem left1 : Nat.Prime 460301377536001 := by
  apply lucas_primality 460301377536001 (31 : ZMod 460301377536001)
  · change (31 : ZMod 460301377536001) ^ (460301377536000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (31 : ZMod 460301377536001) ^ ((460301377536000 : ℕ) / q) ≠ 1)
      (2 ^ 16 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 1)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 16) (by decide) ?_)
      (covers_power (q := 3) (k := 6) (by decide) ?_))
      (covers_power (q := 5) (k := 3) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 2) (by decide) ?_))
      (covers_power (q := 13) (k := 1) (by decide) ?_))
    · change (31 : ZMod 460301377536001) ^ (230150688768000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 460301377536001) ^ (153433792512000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 460301377536001) ^ (92060275507200 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 460301377536001) ^ (65757339648000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 460301377536001) ^ (41845579776000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (31 : ZMod 460301377536001) ^ (35407798272000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem right1 : Nat.Prime 1359981342720001 := by
  apply lucas_primality 1359981342720001 (41 : ZMod 1359981342720001)
  · change (41 : ZMod 1359981342720001) ^ (1359981342720000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (41 : ZMod 1359981342720001) ^ ((1359981342720000 : ℕ) / q) ≠ 1)
      (2 ^ 15 * 3 ^ 6 * 5 ^ 4 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 15) (by decide) ?_)
      (covers_power (q := 3) (k := 6) (by decide) ?_))
      (covers_power (q := 5) (k := 4) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 2) (by decide) ?_))
    · change (41 : ZMod 1359981342720001) ^ (679990671360000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (41 : ZMod 1359981342720001) ^ (453327114240000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (41 : ZMod 1359981342720001) ^ (271996268544000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (41 : ZMod 1359981342720001) ^ (194283048960000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (41 : ZMod 1359981342720001) ^ (123634667520000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (41 : ZMod 1359981342720001) ^ (104613949440000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem left2 : Nat.Prime 502146957312001 := by
  apply lucas_primality 502146957312001 (19 : ZMod 502146957312001)
  · change (19 : ZMod 502146957312001) ^ (502146957312000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (19 : ZMod 502146957312001) ^ ((502146957312000 : ℕ) / q) ≠ 1)
      (2 ^ 18 * 3 ^ 7 * 5 ^ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 18) (by decide) ?_)
      (covers_power (q := 3) (k := 7) (by decide) ?_))
      (covers_power (q := 5) (k := 3) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 1) (by decide) ?_))
    · change (19 : ZMod 502146957312001) ^ (251073478656000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (19 : ZMod 502146957312001) ^ (167382319104000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (19 : ZMod 502146957312001) ^ (100429391462400 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (19 : ZMod 502146957312001) ^ (71735279616000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (19 : ZMod 502146957312001) ^ (45649723392000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (19 : ZMod 502146957312001) ^ (38626689024000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem right2 : Nat.Prime 4079944028160001 := by
  apply lucas_primality 4079944028160001 (17 : ZMod 4079944028160001)
  · change (17 : ZMod 4079944028160001) ^ (4079944028160000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (17 : ZMod 4079944028160001) ^ ((4079944028160000 : ℕ) / q) ≠ 1)
      (2 ^ 15 * 3 ^ 7 * 5 ^ 4 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 15) (by decide) ?_)
      (covers_power (q := 3) (k := 7) (by decide) ?_))
      (covers_power (q := 5) (k := 4) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 2) (by decide) ?_))
    · change (17 : ZMod 4079944028160001) ^ (2039972014080000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 4079944028160001) ^ (1359981342720000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 4079944028160001) ^ (815988805632000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 4079944028160001) ^ (582849146880000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 4079944028160001) ^ (370904002560000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 4079944028160001) ^ (313841848320000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem left3 : Nat.Prime 523069747200001 := by
  apply lucas_primality 523069747200001 (17 : ZMod 523069747200001)
  · change (17 : ZMod 523069747200001) ^ (523069747200000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (17 : ZMod 523069747200001) ^ ((523069747200000 : ℕ) / q) ≠ 1)
      (2 ^ 15 * 3 ^ 6 * 5 ^ 5 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 15) (by decide) ?_)
      (covers_power (q := 3) (k := 6) (by decide) ?_))
      (covers_power (q := 5) (k := 5) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 1) (by decide) ?_))
    · change (17 : ZMod 523069747200001) ^ (261534873600000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 523069747200001) ^ (174356582400000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 523069747200001) ^ (104613949440000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 523069747200001) ^ (74724249600000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 523069747200001) ^ (47551795200000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (17 : ZMod 523069747200001) ^ (40236134400000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem right3 : Nat.Prime 6506987655168001 := by
  apply lucas_primality 6506987655168001 (23 : ZMod 6506987655168001)
  · change (23 : ZMod 6506987655168001) ^ (6506987655168000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (23 : ZMod 6506987655168001) ^ ((6506987655168000 : ℕ) / q) ≠ 1)
      (2 ^ 15 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1 * 311 ^ 1)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 15) (by decide) ?_)
      (covers_power (q := 3) (k := 6) (by decide) ?_))
      (covers_power (q := 5) (k := 3) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 1) (by decide) ?_))
      (covers_power (q := 311) (k := 1) (by decide) ?_))
    · change (23 : ZMod 6506987655168001) ^ (3253493827584000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (23 : ZMod 6506987655168001) ^ (2168995885056000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (23 : ZMod 6506987655168001) ^ (1301397531033600 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (23 : ZMod 6506987655168001) ^ (929569665024000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (23 : ZMod 6506987655168001) ^ (591544332288000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (23 : ZMod 6506987655168001) ^ (500537511936000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (23 : ZMod 6506987655168001) ^ (20922789888000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem left4 : Nat.Prime 648606486528001 := by
  apply lucas_primality 648606486528001 (38 : ZMod 648606486528001)
  · change (38 : ZMod 648606486528001) ^ (648606486528000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (38 : ZMod 648606486528001) ^ ((648606486528000 : ℕ) / q) ≠ 1)
      (2 ^ 15 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1 * 31 ^ 1)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 15) (by decide) ?_)
      (covers_power (q := 3) (k := 6) (by decide) ?_))
      (covers_power (q := 5) (k := 3) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 1) (by decide) ?_))
      (covers_power (q := 13) (k := 1) (by decide) ?_))
      (covers_power (q := 31) (k := 1) (by decide) ?_))
    · change (38 : ZMod 648606486528001) ^ (324303243264000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (38 : ZMod 648606486528001) ^ (216202162176000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (38 : ZMod 648606486528001) ^ (129721297305600 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (38 : ZMod 648606486528001) ^ (92658069504000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (38 : ZMod 648606486528001) ^ (58964226048000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (38 : ZMod 648606486528001) ^ (49892806656000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (38 : ZMod 648606486528001) ^ (20922789888000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem right4 : Nat.Prime 8975876861952001 := by
  apply lucas_primality 8975876861952001 (34 : ZMod 8975876861952001)
  · change (34 : ZMod 8975876861952001) ^ (8975876861952000 : ℕ) = 1
    reduce_mod_char <;> decide
  · change Covers (fun q => (34 : ZMod 8975876861952001) ^ ((8975876861952000 : ℕ) / q) ≠ 1)
      (2 ^ 15 * 3 ^ 7 * 5 ^ 3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2)
    refine (covers_mul (covers_mul (covers_mul (covers_mul (covers_mul (covers_power (q := 2) (k := 15) (by decide) ?_)
      (covers_power (q := 3) (k := 7) (by decide) ?_))
      (covers_power (q := 5) (k := 3) (by decide) ?_))
      (covers_power (q := 7) (k := 2) (by decide) ?_))
      (covers_power (q := 11) (k := 2) (by decide) ?_))
      (covers_power (q := 13) (k := 2) (by decide) ?_))
    · change (34 : ZMod 8975876861952001) ^ (4487938430976000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (34 : ZMod 8975876861952001) ^ (2991958953984000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (34 : ZMod 8975876861952001) ^ (1795175372390400 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (34 : ZMod 8975876861952001) ^ (1282268123136000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (34 : ZMod 8975876861952001) ^ (815988805632000 : ℕ) ≠ 1
      reduce_mod_char <;> decide
    · change (34 : ZMod 8975876861952001) ^ (690452066304000 : ℕ) ≠ 1
      reduce_mod_char <;> decide

end BKQ.Certificate.Lucas
