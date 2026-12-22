import Mathlib

set_option autoImplicit false
noncomputable section
namespace URHCXSpine

def Right (z : ℂ) : Prop := 1 / 2 < z.re ∧ z.re < 1

/-- Meromorphic orders are positive at zeros and negative at poles. -/
def NoZero (o : ℂ → ℤ) : Prop := ∀ z, Right z → o z ≤ 0
def UnitOn (o : ℂ → ℤ) : Prop := ∀ z, Right z → o z = 0

theorem UnitOn.noZero {o : ℂ → ℤ} (h : UnitOn o) : NoZero o :=
  fun z hz => le_of_eq (h z hz)

/-- Finite part of a strip-holomorphic row with coefficients of -L'/L,
boundary poles with multiplicity and actual strip zero orders. -/
structure Row where
  coeff : ℕ → ℂ
  poles : List ℂ
  zeros : ℂ → ℕ

namespace Row

def order (F : Row) (z : ℂ) : ℤ := (F.zeros z : ℤ)
def Clear (F : Row) : Prop := ∀ z, Right z → F.zeros z = 0

theorem Clear.unitOn {F : Row} (h : F.Clear) : UnitOn F.order := by
  intro z hz
  simp [order, h z hz]

def times (B F : Row) : Row where
  coeff n := B.coeff n + F.coeff n
  poles := B.poles ++ F.poles
  zeros z := B.zeros z + F.zeros z

theorem clear_times {B F : Row} (b : B.Clear) (f : F.Clear) : (B.times F).Clear := by
  intro z hz
  change B.zeros z + F.zeros z = 0
  rw [b z hz, f z hz, zero_add]

theorem clear_left {B F : Row} (h : (B.times F).Clear) : B.Clear := by
  intro z hz
  have he : B.zeros z + F.zeros z = 0 := h z hz
  omega

def mean (F : Row) (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (F.coeff n).re * (1 - (n : ℝ) / x)) -
  (F.poles.map (fun p =>
    (Complex.exp (p * (Real.log x : ℂ)) / (p * (p + 1))).re)).sum

theorem mean_times (B F : Row) (x : ℝ) :
    (B.times F).mean x = B.mean x + F.mean x := by
  simp only [mean, times, Complex.add_re, add_mul, Finset.sum_add_distrib,
    List.map_append, List.sum_append]
  ring

/-- Right-side residues are zero from one onward after pole subtraction. -/
def mult (F : Row) (z : ℂ) : ℕ :=
  if z.re < 1 then F.zeros z + F.zeros (star z) else 0

theorem Clear.mult_zero {F : Row} (h : F.Clear) {z : ℂ} (hz : 1 / 2 < z.re) :
    F.mult z = 0 := by
  unfold mult
  split_ifs with h1
  · have hc : Right (star z) := by
      change 1 / 2 < z.re ∧ z.re < 1
      exact ⟨hz, h1⟩
    rw [h z ⟨hz, h1⟩, h (star z) hc, zero_add]
  · rfl

theorem clear_of_mult {F : Row} (h : ∀ z : ℂ, 1 / 2 < z.re → F.mult z = 0) :
    F.Clear := by
  intro z hz
  have he := h z hz.1
  rw [mult, if_pos hz.2] at he
  omega

end Row

def diff (B F : Row) (x : ℝ) : ℝ := B.mean x - F.mean x

end URHCXSpine
end
