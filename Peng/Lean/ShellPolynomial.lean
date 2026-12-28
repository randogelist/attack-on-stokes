import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Peng.Critical.Shell
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def top (a b : ℝ) :=
  b^4*(40*b^6-10*a^3*b^3+4*a^6) + a^4*(40*a^6-10*a^3*b^3+4*b^6)
def bot (a b : ℝ) :=
  40*(a^3+b^3)^4-140*(a^3*b^3)*(a^3+b^3)^2 + 28*(a^3*b^3)^2

/-- The homogeneous gap has strictly positive coefficients in u and b,
apart from the vanishing top terms. -/
private theorem polynomial (u b : ℝ) (hu : 0 ≤ u) (hb : 0 < b) :
    (top (u+b) b)^3*((u+b)^3+b^3)^2 ≤ (bot (u+b) b)^3 := by
  have he : (bot (u+b) b)^3 - (top (u+b) b)^3*((u+b)^3+b^3)^2 =
    1984*u^0*b^36 +
    35712*u^1*b^35 +
    670272*u^2*b^34 +
    7853184*u^3*b^33 +
    66449280*u^4*b^32 +
    434437632*u^5*b^31 +
    2287101024*u^6*b^30 +
    9969192096*u^7*b^29 +
    36636332064*u^8*b^28 +
    114902662688*u^9*b^27 +
    310305317616*u^10*b^26 +
    726692516784*u^11*b^25 +
    1484303406160*u^12*b^24 +
    2656816248000*u^13*b^23 +
    4183222838952*u^14*b^22 +
    5810601693112*u^15*b^21 +
    7134436939704*u^16*b^20 +
    7752113189880*u^17*b^19 +
    7456302881224*u^18*b^18 +
    6344748111240*u^19*b^17 +
    4769198013024*u^20*b^16 +
    3158995751632*u^21*b^15 +
    1837344795384*u^22*b^14 +
    933887114184*u^23*b^13 +
    412222204696*u^24*b^12 +
    156729445080*u^25*b^11 +
    50783173800*u^26*b^10 +
    13826724840*u^27*b^9 +
    3103670880*u^28*b^8 +
    559243200*u^29*b^7 +
    77764000*u^30*b^6 +
    7833600*u^31*b^5 +
    508800*u^32*b^4 +
    16000*u^33*b^3 := by
    unfold bot top
    ring
  rw [← sub_nonneg, he]
  positivity

theorem poly_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a^3+b^3=1) : top a b ≤ bot a b := by
  have hh : (top a b)^3 ≤ (bot a b)^3 := by
    rcases le_total b a with h|h
    · have hq := polynomial (a-b) b (sub_nonneg.mpr h) hb
      rwa [sub_add_cancel,hs,one_pow,mul_one] at hq
    · have hq := polynomial (b-a) a (sub_nonneg.mpr h) ha
      rw [sub_add_cancel,show b^3+a^3=1 by linarith,one_pow,mul_one] at hq
      rwa [show top a b = top b a by unfold top; ring,
        show bot a b = bot b a by unfold bot; ring]
  exact (Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp hh

end Peng.Critical.Shell
