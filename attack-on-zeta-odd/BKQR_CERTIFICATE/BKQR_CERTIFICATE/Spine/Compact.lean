import BKQR_CERTIFICATE.Spine.SmallSeed

/-! A compact replay interface. The arithmetic comparisons use ten small
prime indices and one scalar rational per order. The latter must still be
identified with the exact binomial transform at the specified depth. -/

namespace BKQ.Certificate
noncomputable section

def numerator16 : Order → ℕ
  | .five => 758678371031538568304955696938765975451525950814385857623479941719553610240353815492405528604868823320953748562700659878657651241711278190911776
  | .seven => 2431300649340786400112089898665908906717685812325527122721424553981029524678452889210003451556024251262804754082724178898418135987757385651873102655715741238899029837617275892848757869468953793807185472

def denominator16 : Order → ℕ
  | .five => 731659816480310679230061850732773352909827689687102613482614912412196501285882567215696742905505930740584436981579677241120619299833191868661760
  | .seven => 2411169129464160730685270119439869492850785955509199652794571716318970180296427074013343312148121712578721977755334429937067210497928169522325714428378476394188903878101642546870242344060624099715579904

def PrimeTen : Prop :=
  ∀ i : Fin 5, (leftP i).Prime ∧ (rightP i).Prime

def ScalarReplay (s : Order) : Prop :=
  lower s (depth s 16) = (numerator16 s : ℝ) / (denominator16 s : ℝ)

def intTick16 (s : Order) (p : ℕ) : ℤ :=
  (((grid 16 * poly s p * numerator16 s / denominator16 s : ℕ) : ℤ) +
    (correction s 16 p : ℤ)) % (grid 16 : ℤ)

def intGap16 (s : Order) (i : Fin 5) : ℕ :=
  let v := (intTick16 s (leftP i) - intTick16 s (rightP i)).natAbs
  min v (grid 16 - v)

theorem floor_ratio_nat (a b : ℕ) (hb : 0 < b) :
    ⌊(a : ℝ) / (b : ℝ)⌋ = ((a / b : ℕ) : ℤ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply Int.floor_eq_iff.mpr
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hb']
    have hh : a < (a / b + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    exact_mod_cast hh

theorem tick16_eq (s : Order) (hs : ScalarReplay s) (p : ℕ) :
    tick s 16 p = intTick16 s p := by
  have hd : 0 < denominator16 s := by cases s <;> decide
  unfold ScalarReplay at hs
  unfold tick intTick16
  rw [hs, ← mul_div_assoc, ← Nat.cast_mul (grid 16 * poly s p) (numerator16 s),
    floor_ratio_nat _ _ hd]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem gaps16 (s : Order) (i : Fin 5) : 7 * grid 16 ≤ 16 * intGap16 s i := by
  cases s <;> fin_cases i <;> decide

theorem ten_of_scalar (s : Order) (hp : PrimeTen) (hs : ScalarReplay s) :
    TenCheck s := by
  intro i
  refine ⟨(hp i).1, (hp i).2, ?_⟩
  unfold gap
  rw [tick16_eq s hs, tick16_eq s hs]
  exact gaps16 s i

end
end BKQ.Certificate
