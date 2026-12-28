import Averages

/-! Scale integrals for each ordered pair. -/
noncomputable section
namespace Peng.Cert
open Real

def hit (i : ℕ) := mark (-Real.log i)
def Row.shift (w : Row) (i : ℕ) (q : ℝ) := Real.log i - Real.log w.R + q
def Row.phi (w : Row) (i : ℕ) (q : ℝ) :=
  Real.exp (-((w.shift i q)^2/(2*w.s^2)))
def Row.psi (w : Row) (i : ℕ) (q : ℝ) :=
  w.phi i q * Real.sqrt (w.phi i q)

variable {a b : ℕ} {w : Row}

lemma lr (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (ratio a b) = Real.log b - Real.log a :=
  Real.log_div (by positivity) (by positivity)

lemma lscale (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (scale (ratio a b)) =
      (Real.log b + Real.log (↑(a+b:ℕ)))/2 - Real.log a := by
  have hr := ratio_pos ha hb
  unfold scale
  rw [Real.log_sqrt (by positivity),Real.log_mul hr.ne' (by positivity),
    ← ratio_add ha b,lr ha hb,lr ha (by omega : 1 ≤ a+b)]
  ring

lemma ldelta (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (1+1/ratio a b) = Real.log (↑(a+b:ℕ)) - Real.log b := by
  rw [show 1/ratio a b = ratio b a by unfold ratio; rw [one_div, inv_div],
    ← ratio_add hb a, Nat.add_comm b a,lr hb (by omega : 1 ≤ a+b)]

lemma avg_square (hw : w.Regular) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => hit a q * (w.phi b q)^2) (G w.s (Real.log (ratio a b/w.R))) := by
  have hr := ratio_pos ha hb
  have hR : 0 < w.R := by linarith only [hw.2.1]
  refine (avg_band (-Real.log a) (Real.log (ratio a b/w.R)) w.s).congr ?_ rfl
  intro q
  unfold hit Row.phi Row.shift
  rw [Real.log_div hr.ne' hR.ne', lr ha hb, pow_two (Real.exp _),← Real.exp_add]
  congr 2
  ring

lemma avg_reward (hw : w.Regular) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => hit a q * w.phi b q * w.phi (a+b) q)
      (G w.s (Real.log (scale (ratio a b)/w.R)) *
        Real.exp (-((Real.log (1+1/ratio a b))^2 / (4*w.s^2)))) := by
  have hR : 0 < w.R := by linarith only [hw.2.1]
  have hs := scale_pos (ratio_pos ha hb)
  refine ((avg_band (-Real.log a) (Real.log (scale (ratio a b)/w.R)) w.s).mul _).congr ?_ rfl
  intro q
  unfold hit Row.phi Row.shift
  rw [Real.log_div hs.ne' hR.ne', lscale ha hb, ldelta ha hb,
    mul_assoc,mul_assoc (mark _ _) (Real.exp _) (Real.exp _),← Real.exp_add,← Real.exp_add]
  congr 2
  ring

lemma avg_D (w : Row) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => (hit a q * Real.exp (-(w.u*Real.log a))) *
      (hit b q * Real.exp (w.u*Real.log b))) (w.D (ratio a b)) := by
  refine ((avg_overlap (-Real.log a) (-Real.log b)).mul
    (Real.exp (w.u * Real.log (ratio a b)))).congr ?_ ?_
  · intro q
    unfold hit
    rw [lr ha hb, mul_sub, sub_eq_neg_add, Real.exp_add]
    ring
  · rw [Row.D,lr ha hb,show -Real.log a - -Real.log b = Real.log b - Real.log a by ring]

lemma avg_E (hw : w.Regular) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => (w.psi a q * Real.exp (-(w.t*Real.log a))) *
      (w.psi b q * Real.exp (w.t*Real.log b))) (w.E (ratio a b)) := by
  unfold Row.E
  rw [lr ha hb]
  refine ((avg_gauss ((Real.log a + Real.log b)/2 - Real.log w.R)
    hw.2.2.2.2.2.1).mul _).congr ?_ rfl
  intro q
  unfold Row.psi Row.phi Row.shift
  simp only [← Real.exp_half, ← Real.exp_add]
  congr 1
  ring

end Peng.Cert
