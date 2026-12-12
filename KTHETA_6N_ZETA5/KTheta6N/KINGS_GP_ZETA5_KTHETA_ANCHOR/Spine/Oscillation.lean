import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
BX27, the factor two in the upper bound for the limiting dual norm.
Use the real Hilbert structure on the complex boundary space. The maps
τ n model oscillatory multiplication after conjugation. Weak convergence,
decay of oscillatory pairings and the weight comparison are inputs.
-/

open Filter Topology

namespace KThetaAnchor.Oscillation
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two pairings against a fixed vector and its reflected image coincide. -/
theorem expansion (u x : H) (T : H → H)
    (hi : ∀ y z : H, inner ℝ (T y) (T z) = inner ℝ y z) (hu : T u = u) :
    ‖u‖ ^ 2 = 4 * inner ℝ u x - 2 * ‖x‖ ^ 2 - 2 * inner ℝ x (T x) +
      ‖u - x - T x‖ ^ 2 := by
  have hux := hi u x
  rw [hu] at hux
  have hxu : inner ℝ x u = inner ℝ u x := by rw [real_inner_comm]
  have htu : inner ℝ (T x) u = inner ℝ u (T x) := by rw [real_inner_comm]
  have htx : inner ℝ (T x) x = inner ℝ x (T x) := by rw [real_inner_comm]
  rw [← real_inner_self_eq_norm_sq (u - x - T x)]
  simp only [inner_sub_left, inner_sub_right, htu, htx, hxu, hux, hi x x]
  simp only [real_inner_self_eq_norm_sq]
  ring

structure Boundary (f : ℕ → H) (x : H) (τ : ℕ → H → H) : Prop where
  isometry : ∀ n y z, inner ℝ (τ n y) (τ n z) = inner ℝ y z
  fixed : ∀ n, τ n (f n) = f n
  weak : ∀ y, Tendsto (fun n => inner ℝ (f n) y) atTop (𝓝 (inner ℝ x y))
  oscillatory : ∀ y z, Tendsto (fun n => inner ℝ y (τ n z)) atTop (𝓝 0)

variable {f : ℕ → H} {x : H} {τ : ℕ → H → H}

/-- Removing the squared residual leaves exactly twice the limiting mass. -/
theorem mass_difference (h : Boundary f x τ) :
    Tendsto (fun n => ‖f n‖ ^ 2 - ‖f n - x - τ n x‖ ^ 2)
      atTop (𝓝 (2 * ‖x‖ ^ 2)) := by
  have hc : Tendsto (fun _ : ℕ => 2 * ‖x‖ ^ 2) atTop (𝓝 (2 * ‖x‖ ^ 2)) :=
    tendsto_const_nhds
  have ht := (((h.weak x).const_mul 4).sub hc).sub ((h.oscillatory x x).const_mul 2)
  rw [real_inner_self_eq_norm_sq, show 4 * ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 - 2 * 0 =
    2 * ‖x‖ ^ 2 by ring] at ht
  apply ht.congr'
  filter_upwards with n
  change 4 * inner ℝ (f n) x - 2 * ‖x‖ ^ 2 - 2 * inner ℝ x (τ n x) = _
  linarith only [expansion (f n) x (τ n) (h.isometry n) (h.fixed n)]

/-- Equality in the mass bound is equivalent to vanishing squared residual. -/
theorem saturation (h : Boundary f x τ) :
    Tendsto (fun n => ‖f n‖ ^ 2) atTop (𝓝 (2 * ‖x‖ ^ 2)) ↔
      Tendsto (fun n => ‖f n - x - τ n x‖ ^ 2) atTop (𝓝 0) := by
  constructor
  · intro hm
    have ht := hm.sub (mass_difference h)
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards with n
    exact sub_sub_cancel _ _
  · intro hr
    have ht := (mass_difference h).add hr
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards with n
    exact sub_add_cancel _ _

/-- The liminf statement in eventual form, with a vanishing weight error. -/
theorem lower_bound (h : Boundary f x τ) {mass err : ℕ → ℝ}
    (he : Tendsto err atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, ‖f n‖ ^ 2 ≤ mass n + err n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 2 * ‖x‖ ^ 2 - ε < mass n := by
  have ht := (mass_difference h).sub he
  rw [sub_zero] at ht
  filter_upwards [hw, ht.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn hn'
  change 2 * ‖x‖ ^ 2 - ε < ‖f n‖ ^ 2 - ‖f n - x - τ n x‖ ^ 2 - err n at hn'
  linarith only [hn, hn', sq_nonneg ‖f n - x - τ n x‖]

/-- In the normalization of (51), the weak limit lies in the unit ball. -/
theorem unit_ball (h : Boundary f x τ) {mass err : ℕ → ℝ}
    (he : Tendsto err atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, ‖f n‖ ^ 2 ≤ mass n + err n)
    (hm : ∀ᶠ n in atTop, mass n ≤ 1) : 2 * ‖x‖ ^ 2 ≤ 1 := by
  by_contra hneg
  have hgt := lt_of_not_ge hneg
  obtain ⟨n, hn, hn'⟩ := ((lower_bound h he hw (sub_pos.mpr hgt)).and hm).exists
  linarith only [hn, hn']

end
end KThetaAnchor.Oscillation
