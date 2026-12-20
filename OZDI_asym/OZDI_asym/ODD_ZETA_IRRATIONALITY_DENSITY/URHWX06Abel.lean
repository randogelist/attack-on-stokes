import LanglandsAssembly.AHVRPNTSharpCutoffAbelKernel

set_option autoImplicit false
noncomputable section

open Filter LanglandsAssembly.AHVRPNTSharpCutoff
open scoped Topology BigOperators

namespace Secondgen.Admission.OddURH.WX06

/-- Subpower growth, with a constant allowed to depend on the exponent. -/
def Small (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, |u X| ≤ C * ((X : ℝ) + 1) ^ ε

def prefixSum (u : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.range X, u (m + 1)

def damped (u : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.range X, ((m : ℝ) + 1) ^ (-width X) * u (m + 1)

/-- Partial summation with the exponent frozen at the final cutoff. -/
theorem abel_identity (u : ℕ → ℝ) (a : ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1) ^ (-a) * u (m + 1)) =
      ((N : ℝ) + 1) ^ (-a) * prefixSum u (N + 1) +
        ∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * prefixSum u (m + 1) := by
  induction N with
  | zero => simp [prefixSum]
  | succ N ih =>
    have hsum : prefixSum u (N + 1 + 1) = prefixSum u (N + 1) + u (N + 1 + 1) := by
      unfold prefixSum
      rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ih, hsum, Finset.sum_range_succ]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, abelStep]
    ring

private theorem abs_abel_remainder (u : ℕ → ℝ) (N : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (v : ℕ → ℝ) (hv : ∀ m : ℕ, m ≤ N + 1 → |prefixSum u m| ≤ v m) :
    |∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * prefixSum u (m + 1)| ≤
      ∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * v (m + 1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro m hm
  have hw := abelStep_nonneg a ((m : ℝ) + 1) ha (by positivity)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hv (m + 1)
    (Nat.succ_le_succ (Finset.mem_range.mp hm).le)) hw

/-- The factor on the forcing term absorbs the remaining half power. -/
private theorem scaled_forcing {a ε x C y : ℝ} (hx : 1 ≤ x)
    (hε : 0 < ε) (ha : a ≤ ε / 2) (hC : 0 ≤ C)
    (hy : |y| ≤ C * (x + 1) ^ (ε / 2)) : abelScale a ε x * |y| ≤ C := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hp : x ^ a ≤ (x + 1) ^ (ε / 2) :=
    (Real.rpow_le_rpow_of_exponent_le hx ha).trans
      (Real.rpow_le_rpow hx0.le (by linarith) (half_pos hε).le)
  refine (mul_le_mul_of_nonneg_left hy (abelScale_nonneg a ε x hx)).trans ?_
  unfold abelScale
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hx1 ε)).2
  calc
    _ ≤ (x + 1) ^ (ε / 2) * (C * (x + 1) ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = C * ((x + 1) ^ (ε / 2) * (x + 1) ^ (ε / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hx1, add_halves]

private theorem prefix_contraction (u : ℕ → ℝ) (N : ℕ) {ε C M : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : 0 < width (N + 1)) (hsmall : width (N + 1) ≤ ε / 2)
    (hc : abelCoefficient (width (N + 1)) ε ≤ 1 / 3)
    (hd : |damped u (N + 1)| ≤ C * (((N : ℝ) + 1) + 1) ^ (ε / 2))
    (hp : ∀ m : ℕ, m ≤ N + 1 → |prefixSum u m| / ((m : ℝ) + 1) ^ ε ≤ M) :
    |prefixSum u (N + 1)| / (((N : ℝ) + 1) + 1) ^ ε ≤ C + M / 3 := by
  let a := width (N + 1)
  let x : ℝ := (N : ℝ) + 1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hx0 : 0 < x := by linarith
  have hlt : a < ε := hsmall.trans_lt (half_lt_self hε)
  have hs := abelScale_nonneg a ε x hx
  have hkernel := DISCRETE_ABEL_NORMALIZED_KERNEL_BOUND a ε ha hlt N
  have hf : abelScale a ε x * |damped u (N + 1)| ≤ C :=
    scaled_forcing hx hε hsmall hC hd
  have hv : ∀ m : ℕ, m ≤ N + 1 → |prefixSum u m| ≤ M * ((m : ℝ) + 1) ^ ε :=
    fun m hm => (div_le_iff₀ (Real.rpow_pos_of_pos
      (show 0 < (m : ℝ) + 1 by positivity) ε)).mp (hp m hm)
  have herr :
      |∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * prefixSum u (m + 1)| ≤
        M * ∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1) := by
    refine (abs_abel_remainder u N ha.le (fun m => M * ((m : ℝ) + 1) ^ ε) hv).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    apply le_of_eq
    simp only [Nat.cast_add, Nat.cast_one, abelKernel]
    ring
  have hread :
      x ^ (-a) * |prefixSum u (N + 1)| ≤ |damped u (N + 1)| +
        M * ∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1) := by
    have hid : x ^ (-a) * prefixSum u (N + 1) = damped u (N + 1) -
        ∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * prefixSum u (m + 1) :=
      eq_sub_of_add_eq (abel_identity u a N).symm
    rw [← abs_of_nonneg (Real.rpow_nonneg hx0.le (-a)), ← abs_mul, hid]
    exact (abs_sub _ _).trans (add_le_add le_rfl herr)
  have hid : abelScale a ε x * (x ^ (-a) * |prefixSum u (N + 1)|) =
      |prefixSum u (N + 1)| / (x + 1) ^ ε := by
    unfold abelScale
    rw [Real.rpow_neg hx0.le]
    have h1 := Real.rpow_pos_of_pos hx0 a
    have h2 := Real.rpow_pos_of_pos (show 0 < x + 1 by linarith) ε
    field_simp [h1.ne', h2.ne'] <;> ring
  calc
    _ = abelScale a ε x * (x ^ (-a) * |prefixSum u (N + 1)|) := hid.symm
    _ ≤ abelScale a ε x * (|damped u (N + 1)| +
          M * ∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hread hs
    _ = abelScale a ε x * |damped u (N + 1)| +
          M * (abelScale a ε x * ∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1)) :=
      by ring
    _ ≤ C + M * (1 / 3) := add_le_add hf
      (mul_le_mul_of_nonneg_left (hkernel.trans hc) hM)
    _ = _ := by ring

/-- A moving damping exponent can be removed at the subpower scale. -/
theorem small_prefix_of_damped {u : ℕ → ℝ} (h : Small (damped u)) :
    Small (prefixSum u) := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((MOVING_WIDTH_EVENTUAL_KERNEL_CONTRACTION ε hε).and
      (sharpWidth_tendsto_zero.eventually (gt_mem_nhds (half_pos hε))))
  let v : ℕ → ℝ := fun X => |prefixSum u X| / ((X : ℝ) + 1) ^ ε
  have hrec : ∀ X : ℕ, N₀ ≤ X → ∀ M : ℝ, 0 ≤ M →
      (∀ m : ℕ, m ≤ X → v m ≤ M) → v X ≤ C + M / 3 := by
    intro X hX M hM hp
    obtain ⟨⟨hX2, ha, _, hc⟩, hsmall⟩ := hN₀ X hX
    cases X with
    | zero => omega
    | succ N =>
      have hd := hbound (N + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hd
      simpa only [v, Nat.cast_succ] using
        (prefix_contraction u N hε hC hM ha (le_of_lt hsmall) hc hd hp)
  obtain ⟨K, hK, henv⟩ := CONTRACTING_PREFIX_ENVELOPE_BOUNDED v N₀ C hC hrec
  exact ⟨K, hK, fun X =>
    (div_le_iff₀ (Real.rpow_pos_of_pos (show 0 < (X : ℝ) + 1 by positivity) ε)).mp (henv X)⟩

private theorem abel_mass (a : ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1)) = 1 - ((N : ℝ) + 1) ^ (-a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    unfold abelStep
    ring

/-- Damping is a positive average of ordinary prefix sums. -/
theorem small_damped_of_prefix {u : ℕ → ℝ} (h : Small (prefixSum u)) :
    Small (damped u) := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  intro X
  cases X with
  | zero => simp [damped, hC]
  | succ N =>
    let a := width (N + 1)
    let M := C * (((N + 1 : ℕ) : ℝ) + 1) ^ ε
    have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hv : ∀ m : ℕ, m ≤ N + 1 → |prefixSum u m| ≤ M := by
      intro m hm
      refine (hbound m).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact Real.rpow_le_rpow (by positivity)
        (add_le_add (Nat.cast_le.mpr hm) le_rfl) hε.le
    have herr := abs_abel_remainder u N ha (fun _ => M) hv
    rw [← Finset.sum_mul, abel_mass] at herr
    have hx : 0 ≤ ((N : ℝ) + 1) ^ (-a) := by positivity
    have hid : damped u (N + 1) = ((N : ℝ) + 1) ^ (-a) * prefixSum u (N + 1) +
        ∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * prefixSum u (m + 1) :=
      abel_identity u a N
    change |damped u (N + 1)| ≤ M
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hv (N + 1) le_rfl) hx) herr).trans_eq
      (by ring)

theorem small_damped_iff_prefix (u : ℕ → ℝ) : Small (damped u) ↔ Small (prefixSum u) :=
  ⟨small_prefix_of_damped, small_damped_of_prefix⟩

#print axioms small_prefix_of_damped
#print axioms small_damped_of_prefix
#print axioms small_damped_iff_prefix

end Secondgen.Admission.OddURH.WX06
