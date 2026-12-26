import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX34
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-! BX36. Operator level consequences of an orthogonal block resolution.
No bounded operator on the full Sobolev tower is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross
open Filter Topology

def successorIndex (n : ℕ) : ℕ := Nat.pair ((Nat.unpair n).1 + 1) (Nat.unpair n).2

theorem frame_step (b : Tests) (t n : ℕ) :
    frame b t (successorIndex n) = frame b (t + 1) n := by
  simp only [frame, successorIndex, Nat.unpair_pair]
  rw [Nat.add_right_comm (Nat.unpair n).1 1 t, Nat.add_assoc (Nat.unpair n).1 t 1]

structure Blocks (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  part : ℕ → H →L[ℝ] H
  proj : (ℕ → Bool) → H →L[ℝ] H
  parseval : ∀ z, HasSum (fun n => ‖part n z‖ ^ 2) (‖z‖ ^ 2)
  select : ∀ w n z, part n (proj w z) = if w n then part n z else 0
  packet : ∀ n, ∃ z, ‖z‖ = 1 ∧ part n z = z

namespace Blocks
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (B : Blocks H)

theorem ext_vector {z y : H} (h : ∀ n, B.part n z = B.part n y) : z = y := by
  have he := (B.parseval (z - y)).tsum_eq
  have hz : ∀ n, B.part n (z - y) = 0 := fun n => by rw [map_sub, h n, sub_self]
  simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))

theorem zero_iff (w : ℕ → Bool) : (∀ z, B.proj w z = 0) ↔ ∀ n, w n = false := by
  constructor
  · intro h n
    obtain ⟨z,hz,hpart⟩ := B.packet n
    cases hn : w n with
    | false => rfl
    | true =>
      have he := B.select w n z
      rw [h z, map_zero, hn, if_pos rfl, hpart] at he
      rw [← he, norm_zero] at hz
      exact (zero_ne_one hz).elim
  · intro h z
    apply B.ext_vector
    intro n
    simp [B.select, h]

theorem strong {b : Tests} {ε : ℕ → Bool} (h : Stabilizes b ε) (z : H) :
    Tendsto (fun t => B.proj (frame b t) z) atTop (𝓝 (B.proj (frozen ε) z)) := by
  let d (t : ℕ) := B.proj (frame b t) z - B.proj (frozen ε) z
  let a (t n : ℕ) := ‖B.part n (d t)‖ ^ 2
  have ha (n : ℕ) : Tendsto (fun t => a t n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [frame_stabilizes h n] with t ht
    simp [a, d, map_sub, B.select, ht]
  have hb : ∀ᶠ t in atTop, ∀ n, ‖a t n‖ ≤ ‖B.part n z‖ ^ 2 := by
    filter_upwards with t n
    change ‖(‖B.part n (d t)‖ ^ 2 : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [d, map_sub, B.select]
    cases hf : frame b t n <;> cases he : frozen ε n <;> simp [sq_nonneg]
  have ht := tendsto_tsum_of_dominated_convergence (f := a) (g := fun _ => 0)
    (B.parseval z).summable ha hb
  have he (t : ℕ) : (∑' n, a t n) = ‖d t‖ ^ 2 := (B.parseval (d t)).tsum_eq
  simp only [he, tsum_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [(tendsto_order.1 ht).2 (r^2) (by positivity)] with t hlt
  rw [dist_eq_norm]
  change ‖d t‖ < r
  exact lt_of_not_ge (fun hge => (not_le_of_gt hlt) (pow_le_pow_left₀ hr.le hge 2))

theorem line_iff_strong (D : LocationData) :
    D.Line ↔ ∀ z, Tendsto (fun t => B.proj (frame D.rows t) z) atTop (𝓝 0) := by
  rw [D.flags_iff]
  constructor
  · intro h z
    have hz := (B.zero_iff (frozen D.flags)).mpr (fun n => h (Nat.unpair n).2) z
    simpa only [hz] using B.strong D.stabilizes z
  · intro h j
    have hz := (B.zero_iff (frozen D.flags)).mp
      (fun z => tendsto_nhds_unique (B.strong D.stabilizes z) (h z))
    simpa [frozen] using hz (Nat.pair 0 j)

/-- W is the block inclusion and V its left inverse. In the Hilbert
realization V is the adjoint. Only the displayed local identities are used. -/
theorem compression (W V : H →L[ℝ] H)
    (hleft : ∀ z, V (W z) = z)
    (hpart : ∀ n z, B.part n (V z) = V (B.part (successorIndex n) z))
    (b : Tests) (t : ℕ) (z : H) :
    V (B.proj (frame b t) (W z)) = B.proj (frame b (t+1)) z := by
  apply B.ext_vector
  intro n
  rw [hpart, B.select, B.select, frame_step]
  split
  · rw [← hpart, hleft]
  · exact map_zero V

theorem iterated_compression (W V : H →L[ℝ] H)
    (hleft : ∀ z, V (W z) = z)
    (hpart : ∀ n z, B.part n (V z) = V (B.part (successorIndex n) z))
    (b : Tests) (t : ℕ) (z : H) :
    V^[t] (B.proj (frame b 0) (W^[t] z)) = B.proj (frame b t) z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply' V, Function.iterate_succ_apply W, ih]
    exact B.compression W V hleft hpart b t z

/-- Block intertwining transports every support projection, including the moving ones. -/
theorem lift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (C : Blocks G)
    (L : H →L[ℝ] G) (hL : ∀ n z, C.part n (L z) = L (B.part n z))
    (w : ℕ → Bool) (z : H) : C.proj w (L z) = L (B.proj w z) := by
  apply C.ext_vector
  intro n
  rw [C.select, hL, hL, B.select]
  split
  · rfl
  · exact (map_zero L).symm

def transient (j N : ℕ) : Bool := decide (j = N)

theorem transient_stable : Stabilizes transient (fun _ => false) := by
  intro j
  filter_upwards [eventually_gt_atTop j] with N hN
  simp [transient, ne_of_lt hN]

theorem transient_norm (t : ℕ) : 1 ≤ ‖B.proj (frame transient t)‖ := by
  let n := Nat.pair 0 (t+1)
  obtain ⟨z,hz,hpart⟩ := B.packet n
  have hbit : frame transient t n = true := by simp [n, frame, transient]
  have he := (B.proj (frame transient t)).le_opNorm z
  have hbound := (B.parseval (B.proj (frame transient t) z)).summable.le_tsum n
    (fun _ _ => sq_nonneg _)
  rw [(B.parseval (B.proj (frame transient t) z)).tsum_eq, B.select, hbit, if_pos rfl,
    hpart, hz, one_pow] at hbound
  rw [hz, mul_one] at he
  exact le_trans (by nlinarith [norm_nonneg (B.proj (frame transient t) z)]) he

end Blocks
end EmporerAllDimensions.HerglotzDynamics.Cross
end
