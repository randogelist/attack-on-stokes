import URHConditional.Spine.Grid
import Mathlib

/-!
The proposed first goal is URHStrong.PartA. This file uses the original
rational grid and its exact LDLᵀ certificate. No family data are imported
from the project analytical context. No declaration asserts PartA.
-/

set_option autoImplicit false
noncomputable section

namespace URHStrong
open Finset
open URHConditional (grid Pass)

def atBias (c : URHConditional.Code) (b : ℕ) : URHConditional.Code := { c with bias := b }

def digitSize (c : URHConditional.Code) (m r : ℕ) : ℚ :=
  ((c.digit m r).natAbs : ℚ) / (m : ℚ)^4

def energy {m : ℕ} (v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, (v i)^2

def pairing (c : URHConditional.Code) (m : ℕ) (u v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, u i * grid c m i.val j.val * v j

def Margin (c : URHConditional.Code) (m : ℕ) (v : Fin m → ℚ) : Prop :=
  energy v / (2 * (m : ℚ)^2) ≤ pairing c m v v

/-- All input digits contribute. d is a freely chosen positive integer. -/
def cost (c : URHConditional.Code) (m d : ℕ) : ℚ :=
  18 * (c.pole : ℚ) * (d : ℚ) +
    ∑ r ∈ Icc 2 m, digitSize c m r *
      min (1 / (Nat.sqrt r : ℚ)) (80 * (d : ℚ)^11 / (r : ℚ)^6)

def cap (c : URHConditional.Code) (m d : ℕ) : ℕ :=
  let L := cost c m d
  ⌈2 * L + 4 * ((m : ℚ) * L)^2 / (4 : ℚ)^d⌉₊

def FullGrid : Prop :=
  ∀ (c : URHConditional.Code) (m d b : ℕ), 1 ≤ m → 1 ≤ d → cap c m d ≤ b →
    Pass (atBias c b) m ∧ ∀ v : Fin m → ℚ, Margin (atBias c b) m v

def charge (c : URHConditional.Code) (m : ℕ) : ℚ :=
  (c.pole : ℚ) / 160 + ∑ r ∈ Icc 2 m, digitSize c m r / (r : ℚ)^6

def cheb : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => x
  | h+2, x => 2 * x * cheb (h+1) x - cheb h x

def poly {m : ℕ} (v : Fin m → ℚ) (x : ℚ) : ℚ :=
  ∑ i : Fin m, v i * x^i.val

/-- false selects the ordinary tail. true selects the Chebyshev subspace.
The polynomial equality can be checked on m distinct rational nodes. -/
def Block {m : ℕ} (mode : Bool) (h : ℕ) (v : Fin m → ℚ) : Prop :=
  ∃ q : Fin (m-h) → ℚ, ∀ j : Fin m,
    poly v (j.val : ℚ) =
      (if mode then cheb h (4 * (j.val : ℚ) - 1) else (j.val : ℚ)^h) *
      poly q (j.val : ℚ)

def gain (mode : Bool) (h : ℕ) : ℚ :=
  if mode then cheb h 7 / (2 : ℚ)^h else (2 : ℚ)^h

def Eligible (c : URHConditional.Code) (m h : ℕ) (mode : Bool) : Prop :=
  h ≤ m ∧ 2 * (c.pole + 1) ≤ c.bias ∧
  (m : ℚ) * charge c m ≤ 2 * gain mode h

/-- The subspace orthogonal to the certified block for the grid pairing. -/
def Residual (c : URHConditional.Code) (m h : ℕ) (mode : Bool) : Prop :=
  ∀ v : Fin m → ℚ, v ≠ 0 →
    (∀ w : Fin m → ℚ, Block mode h w → pairing c m v w = 0) →
      0 < pairing c m v v

def BlockReduction : Prop :=
  ∀ (c : URHConditional.Code) (m h : ℕ) (mode : Bool), 1 ≤ m → Eligible c m h mode →
    (∀ v : Fin m → ℚ, Block mode h v → Margin c m v) ∧
    (Pass c m ↔ Residual c m h mode)

/-- S01. A closed arithmetic proposition, independent of any analytic row. -/
def PartA : Prop := FullGrid ∧ BlockReduction

/-- Each certificate can use either arithmetic estimate. -/
def Certificate (c : URHConditional.Code) (m b : ℕ) : Prop :=
  (∃ d : ℕ, 1 ≤ d ∧ cap c m d ≤ b) ∨
  (∃ (h : ℕ) (mode : Bool), Eligible (atBias c b) m h mode ∧
    Residual (atBias c b) m h mode)

theorem pass_of_certificate (hA : PartA) {c : URHConditional.Code} {m b : ℕ} (hm : 1 ≤ m)
    (cert : Certificate c m b) : Pass (atBias c b) m := by
  rcases cert with ⟨d, hd, hb⟩ | ⟨h, mode, ok, residual⟩
  · exact (hA.1 c m d b hm hd hb).1
  · exact (hA.2 (atBias c b) m h mode hm ok).2.mpr residual

/-- This conclusion bounds the finite search. It does not assert small bias. -/
theorem least_passing_bias (hA : PartA) (c : URHConditional.Code) (m : ℕ) (hm : 1 ≤ m) :
    ∃ b : ℕ, Pass (atBias c b) m ∧
      (∀ a : ℕ, Pass (atBias c a) m → b ≤ a) ∧
      ∀ d : ℕ, 1 ≤ d → b ≤ cap c m d := by
  classical
  have hex : ∃ a : ℕ, Pass (atBias c a) m :=
    ⟨cap c m 1, (hA.1 c m 1 (cap c m 1) hm le_rfl le_rfl).1⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_, ?_⟩
  · intro a ha
    exact Nat.find_min' hex ha
  · intro d hd
    exact Nat.find_min' hex (hA.1 c m d (cap c m d) hm hd le_rfl).1

end URHStrong
end
