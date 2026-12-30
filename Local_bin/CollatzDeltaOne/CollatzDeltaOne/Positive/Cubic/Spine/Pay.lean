import CollatzDeltaOne.Positive.Cubic.Spine.Kernel
import CollatzDeltaOne.Positive.Cubic.Spine.Join
import CollatzDeltaOne.Positive.Cubic.Spine.Increment

noncomputable section
namespace CollatzDeltaOne.Positive.Cubic
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def pay {n : ℕ} (u : Word n) (y : ℕ) : ℝ := if legal u y then charge u else 0

private theorem split_input {n m y : ℕ} {u : Word n} (hy : 0 < y)
    (hu : legal u y) :
    2^(n+m) * y = 2^m * offset u + 3^wt u * (2^m * point u y) := by
  have ha := (point_spec hy hu).2.2
  calc
    _ = 2^m * (2^n * y) := by rw [pow_add]; ring
    _ = _ := by rw [ha]; ring

theorem point_link {n m y : ℕ} (u : Word n) (v : Word m)
    (hy : 0 < y) (hu : legal u y) :
    point (link u v) y = point v (point u y) := by
  change (2^(n+m)*y - offset (link u v)) / 3^wt (link u v) =
    (2^m * point u y - offset v) / 3^wt v
  rw [split_input (m := m) hy hu, link_offset, link_wt, pow_add,
    Nat.add_sub_add_left, ← Nat.mul_sub,
    Nat.mul_div_mul_left _ _ (by positivity : 0 < (3 : ℕ)^wt u)]

theorem legal_link_left {n m y : ℕ} {u : Word n} {v : Word m}
    (h : legal (link u v) y) : legal u y := by
  have hm : 2^(n+m)*y ≡ offset (link u v) [MOD 3^wt (link u v)] := h
  rw [link_offset, link_wt, pow_add (3 : ℕ),
    show 2^(n+m)*y = 2^m * (2^n*y) by rw [pow_add]; ring] at hm
  have hr := hm.of_dvd (dvd_mul_right (3^wt u) (3^wt v))
  have hz : 3^wt u * offset v ≡ 0 [MOD 3^wt u] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hc : Nat.Coprime (3^wt u) (2^m) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have he := hr.trans (hz.add_left (2^m * offset u))
  rw [Nat.add_zero] at he
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one he

theorem legal_link {n m y : ℕ} (u : Word n) (v : Word m) (hy : 0 < y) :
    legal (link u v) y ↔ legal u y ∧ legal v (point u y) := by
  have hs (hu : legal u y) :
      legal (link u v) y ↔ legal v (point u y) := by
    change (2^(n+m)*y ≡ offset (link u v) [MOD 3^wt (link u v)]) ↔ _
    rw [split_input (m := m) hy hu, link_offset, link_wt,
      pow_add (3 : ℕ) (wt u) (wt v)]
    constructor
    · intro he
      have hm := Nat.ModEq.add_left_cancel' (2^m * offset u) he
      unfold Nat.ModEq at hm
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hm
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ)^wt u) hm
    · intro hv
      have hm : 2^m * point u y ≡ offset v [MOD 3^wt v] := hv
      exact (hm.mul_left' (3^wt u)).add_left (2^m * offset u)
  constructor
  · intro h
    have hu := legal_link_left h
    exact ⟨hu, (hs hu).mp h⟩
  · rintro ⟨hu, hv⟩
    exact (hs hu).mpr hv

theorem charge_link {n m : ℕ} (u : Word n) (v : Word m) :
    charge (link u v) = charge u * charge v := by
  unfold charge
  rw [link_wt, pow_add, pow_add, div_mul_div_comm]

theorem pay_link {n m y : ℕ} (u : Word n) (v : Word m) (hy : 0 < y) :
    pay (link u v) y = pay u y * pay v (point u y) := by
  by_cases hu : legal u y <;> by_cases hv : legal v (point u y) <;>
    simp [pay, legal_link u v hy, charge_link, hu, hv]

end CollatzDeltaOne.Positive.Cubic
end
