import FRONTIER_PRIME.UniformChebotarev.Identities

/-! Compactify the inverse height to [0,1]. Multiplication by t³
makes every profile continuous at the origin. -/

noncomputable section
namespace FrontierPrime.AU
set_option autoImplicit false

def s (k : ℕ) : ℝ := 2 * ((k + 2 : ℕ) : ℝ)
def scale (k : ℕ) : ℝ := s k * (s k + 1)

def moment (k : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ in (0:ℝ)..1, t ^ (2*k) * F t

def atHeight (F : ℝ → ℝ) (x : ℝ) : ℝ := x ^ 4 * F x⁻¹

def readout (v : ℕ) (F : ℝ → ℝ) : ℝ :=
  atHeight F ((v : ℝ) + 1) - atHeight F (v : ℝ) - (atHeight F 2 - atHeight F 1)

def zeroProfile (z : ℂ) (t : ℝ) : ℝ :=
  (((t : ℂ) ^ ((3 : ℂ) - z)) / (z * (z + 1))).re

def ramp (a : ℕ) (t : ℝ) : ℝ := t ^ 3 * max (1 - (a : ℝ) * t) 0

def logProfile (t : ℝ) : ℝ := -(t ^ 3 * Real.log t)
def minusProfile (t : ℝ) : ℝ :=
  t ^ 3 * ((1-t) * (Real.log (1-t) - Real.log t))
def plusProfile (t : ℝ) : ℝ :=
  t ^ 3 * ((1+t) * (Real.log (1+t) - Real.log t))
def mainProfile (t : ℝ) : ℝ := t ^ 2 / 2

end FrontierPrime.AU
end
