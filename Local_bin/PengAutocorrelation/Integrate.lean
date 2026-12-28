import Kernels
import Window

/-! Integrate each pair, then sum by linearity. -/
noncomputable section
namespace Peng.Cert
open Real Finset

def Row.Z (w : Row) (x : ℕ → ℝ) (q : ℝ) (i : ℕ) := y x i * w.phi i q
def Row.dX (w : Row) (x : ℕ → ℝ) (i : ℕ) :=
  x i * Real.exp (-(w.u*Real.log i))
def Row.dV (w : Row) (x : ℕ → ℝ) (i : ℕ) :=
  v x i ^ 2 * Real.exp (w.u*Real.log i)
def Row.jX (w : Row) (x : ℕ → ℝ) (q : ℝ) (i : ℕ) :=
  x i * w.psi i q * Real.exp (-(w.t*Real.log i))
def Row.jV (w : Row) (x : ℕ → ℝ) (q : ℝ) (i : ℕ) :=
  v x i ^ 2 * w.psi i q * Real.exp (w.t*Real.log i)

def Row.left (w : Row) (x : ℕ → ℝ) (a b : ℕ) (q : ℝ) :=
  w.p * (w.M * (hit a q * (y x a * (w.Z x q b * w.Z x q (a+b)))))
def Row.right (w : Row) (x : ℕ → ℝ) (a b : ℕ) (q : ℝ) :=
  w.p * ((w.M-1) * ((hit a q * y x a) * (w.Z x q b)^2) + w.B *
    (w.z^2 * ((hit a q * w.dX x a) * (hit b q * w.dV x b)) +
    2 * (w.jX x q a * w.jV x q b) / w.z) / 3)

namespace Row
variable {a b : ℕ} {w : Row}

lemma left_avg (hw : w.Regular) (x : ℕ → ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (w.left x a b) (reward w.bonus x a b) := by
  refine ((avg_reward hw ha hb).mul (w.p*w.M*y x a*y x b*y x (a+b))).congr ?_ ?_
  · intro q
    unfold left Z
    ring
  · unfold reward bonus
    ring

lemma right_avg (hw : w.Regular) (x : ℕ → ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (w.right x a b) (cost w.used x a b) := by
  have hc : y x a * (y x b)^2 = x a * (v x b)^2 / (ratio a b) := by
    rw [v_sq]
    unfold y ratio
    have hpa : 0 < (a:ℝ) := by positivity
    have hpb : 0 < (b:ℝ) := by positivity
    field_simp
  have h1 := (avg_square hw ha hb).mul ((w.M-1)*(y x a*(y x b)^2))
  have h2 := (avg_D w ha hb).mul (w.B/3*w.z^2*x a*(v x b)^2)
  have h3 := (avg_E hw ha hb).mul (w.B/3*2/w.z*x a*(v x b)^2)
  refine (Avg.smul w.p (h1.add (h2.add h3))).congr ?_ ?_
  · intro q
    unfold right Z dX dV jX jV
    ring
  · unfold cost used
    rw [hc]
    ring

def Pointwise (w : Row) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.left x a b q) ≤
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.right x a b q

theorem integrate (hw : w.Regular) {N : ℕ} {x : ℕ → ℝ} (h : w.Pointwise N x) :
    w.Estimate N x := by
  let I := Icc 1 N
  have hL : Avg (fun q => ∑ a ∈ I, ∑ b ∈ I, w.left x a b q)
      (∑ a ∈ I, ∑ b ∈ I, reward w.bonus x a b) := by
    refine Avg.sum I (F := fun a q => ∑ b ∈ I, w.left x a b q) fun a ha =>
      Avg.sum I (F := w.left x a) fun b hb => left_avg hw x
        (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have hR : Avg (fun q => ∑ a ∈ I, ∑ b ∈ I, w.right x a b q)
      (∑ a ∈ I, ∑ b ∈ I, cost w.used x a b) := by
    refine Avg.sum I (F := fun a q => ∑ b ∈ I, w.right x a b q) fun a ha =>
      Avg.sum I (F := w.right x a) fun b hb => right_avg hw x
        (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  exact hL.mono hR h

end Row
end Peng.Cert
