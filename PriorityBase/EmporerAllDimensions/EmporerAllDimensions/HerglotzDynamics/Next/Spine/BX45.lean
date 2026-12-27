import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX36
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! BX45. Consequences of compression on the BX36 resolution.
The Fourier packet synthesis and shell estimates are explicit inputs.
The lift argument uses the forward map and its range projection. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology

def recordStep (w : ℕ → Bool) : ℕ → Bool := fun n => w (successorIndex n)
def singletonBit (n : ℕ) : ℕ → Bool := fun m => decide (m = n)
def rowMask (t : ℕ) : ℕ → Bool := fun n => decide (t ≤ (Nat.unpair n).1)

theorem successor_injective : Function.Injective successorIndex := by
  intro i j h
  have he := congrArg Nat.unpair h
  simp only [successorIndex, Nat.unpair_pair, Prod.mk.injEq] at he
  calc
    i = Nat.pair (Nat.unpair i).1 (Nat.unpair i).2 := (Nat.pair_unpair i).symm
    _ = Nat.pair (Nat.unpair j).1 (Nat.unpair j).2 :=
      congrArg₂ Nat.pair (Nat.add_right_cancel he.1) he.2
    _ = j := Nat.pair_unpair j

theorem step_singleton (n : ℕ) :
    recordStep (singletonBit (successorIndex n)) = singletonBit n := by
  funext m
  simp [recordStep, singletonBit, successor_injective.eq_iff]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (B : Blocks H)

private theorem split_energy (w : ℕ → Bool) (z : H) :
    ‖B.proj w z‖ ^ 2 + ‖z - B.proj w z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h := (B.parseval (B.proj w z)).add (B.parseval (z - B.proj w z))
  change HasSum (fun n => ‖B.part n (B.proj w z)‖ ^ 2 +
    ‖B.part n (z - B.proj w z)‖ ^ 2) _ at h
  have he : (fun n => ‖B.part n (B.proj w z)‖ ^ 2 +
      ‖B.part n (z - B.proj w z)‖ ^ 2) = fun n => ‖B.part n z‖ ^ 2 := by
    funext n
    rw [map_sub, B.select]
    cases hw : w n <;> simp
  rw [he] at h
  exact h.unique (B.parseval z)

/-- The adjoint of an isometry is contractive. This is the only bound on V used here. -/
structure Compression (W V : H →L[ℝ] H) : Prop where
  iso : ∀ z, ‖W z‖ = ‖z‖
  contract : ∀ z, ‖V z‖ ≤ ‖z‖
  left : ∀ z, V (W z) = z
  compress : ∀ w z, V (B.proj w (W z)) = B.proj (recordStep w) z

variable {W V : H →L[ℝ] H}

theorem projected_norm (h : Compression B W V) (w : ℕ → Bool) (z : H) :
    ‖B.proj w (W z)‖ = ‖B.proj (recordStep w) z‖ := by
  have hl := h.contract (B.proj w (W z))
  rw [h.compress] at hl
  have hr := h.contract (W z - B.proj w (W z))
  rw [map_sub, h.left, h.compress] at hr
  have he := split_energy B w (W z)
  rw [h.iso] at he
  have hd := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hu : ‖B.proj w (W z)‖ ^ 2 ≤ ‖B.proj (recordStep w) z‖ ^ 2 := by
    linarith only [he, hd, split_energy B (recordStep w) z]
  exact le_antisymm (by nlinarith [norm_nonneg (B.proj (recordStep w) z)]) hl

theorem successor_norm (h : Compression B W V) (n : ℕ) (z : H) :
    ‖B.proj (singletonBit (successorIndex n)) (W z)‖ = ‖B.proj (singletonBit n) z‖ := by
  rw [projected_norm B h, step_singleton]

/-- Every implementing isometry must respect the successor blocks.
No surjectivity of the individual restrictions is needed. -/
theorem compression_forces (h : Compression B W V) (n : ℕ) (z : H)
    (hz : B.proj (singletonBit n) z = z) :
    B.proj (singletonBit (successorIndex n)) (W z) = W z := by
  have he := split_energy B (singletonBit (successorIndex n)) (W z)
  rw [successor_norm B h, hz, h.iso] at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (add_left_cancel (he.trans (add_zero _).symm))))).symm

/-- After forward coherence is proved on fibres, (103) for the inverse
follows from the common range mask, even for a non-surjective lift. -/
theorem adjoint_lift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (C : Blocks G) (L : H →L[ℝ] G) (W' V' : G →L[ℝ] G)
    (hL : ∀ n z, C.part n (L z) = L (B.part n z))
    (hf : ∀ z, W' (L z) = L (W z))
    (hr : ∀ z, W (V z) = B.proj (rowMask 1) z)
    (hr' : ∀ y, W' (V' y) = C.proj (rowMask 1) y)
    (hl' : ∀ y, V' (W' y) = y) (z : H) :
    V' (L z) = L (V z) := by
  have he : W' (V' (L z)) = W' (L (V z)) := by
    rw [hr', hf, hr, B.lift C L hL]
  simpa only [hl'] using congrArg V' he

/-- First shell of the k-th block of the zeroth column, as a real exponent. -/
def firstShell (k : ℕ) : ℝ := (2 : ℝ) ^ (k * (k + 1)) - 1

theorem firstShell_pair (k : ℕ) :
    firstShell k = (2 : ℝ) ^ Nat.pair k 0 - 1 := by
  have he : Nat.pair k 0 = k * (k + 1) := by simp [Nat.pair, Nat.mul_add]
  rw [he, firstShell]

private theorem dyadic_lower (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) k]

theorem firstShell_growth (k : ℕ) :
    ((k : ℝ) + 1)^2 * (firstShell k + 1) ≤ firstShell (k+1) + 1 := by
  unfold firstShell
  rw [sub_add_cancel, sub_add_cancel,
    show (k+1) * (k+1+1) = (k+k+2) + k * (k+1) by ring, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he := pow_le_pow_left₀ (by positivity) (dyadic_lower k) 2
  rw [show k+k+2 = k * 2 + 2 by ring, pow_add, pow_mul]
  nlinarith [sq_nonneg ((2 : ℝ)^k)]

def packetCoeff (k : ℕ) : ℝ := (2 : ℝ) ^ (-((k : ℝ) * firstShell k))

/-- A geometric majorant for the selected coefficients at each fixed order. -/
theorem packet_fast (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, packetCoeff k * (2 : ℝ) ^ ((a : ℝ) * firstShell k)
      ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2*a+2)] with k hk
  have hk' : 2 * (a : ℝ) + 2 ≤ k := by exact_mod_cast hk
  have hm : 2 ≤ firstShell k := by
    have hl := dyadic_lower (k * (k+1))
    push_cast at hl
    unfold firstShell
    nlinarith only [hl, hk', Nat.cast_nonneg (α := ℝ) a, sq_nonneg (k : ℝ)]
  rw [packetCoeff, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - a by linarith [Nat.cast_nonneg (α := ℝ) a])
    (sub_nonneg.mpr hm)]

/-- A single sequence works for every strictly positive output order. -/
theorem packet_blowup (s : ℝ) (hs : 0 < s) (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ C < packetCoeff k * (2 : ℝ) ^ (s * firstShell (k+1)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max C 1) (2 / s))
  have hc := (le_max_left C 1).trans_lt ((le_max_left _ _).trans_lt hk)
  have hk1 := (le_max_right C 1).trans_lt ((le_max_left _ _).trans_lt hk)
  have hks := (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hk)
  have hm : 0 ≤ firstShell k := by
    unfold firstShell
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hg := mul_le_mul_of_nonneg_left (firstShell_growth k) hs.le
  have hd : (k : ℝ) + s ≤ s * ((k : ℝ)+1)^2 := by
    nlinarith only [hk1, hks, mul_le_mul_of_nonneg_right hks.le (Nat.cast_nonneg (α := ℝ) k)]
  have hh : (k : ℝ) ≤ s * ((k : ℝ) + 1)^2 := (le_add_of_nonneg_right hs.le).trans hd
  refine ⟨k, by exact_mod_cast hk1.le, ?_⟩
  rw [packetCoeff, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc
    C < (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]; linarith [dyadic_lower k]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith only [hg, hd, mul_le_mul_of_nonneg_right hh hm]

/-- (102). Synthesis of packets under a geometric majorant and the lower
Sobolev weight on whole output blocks are the two geometric inputs. -/
theorem forward_loss (h : Compression B W V) (smooth : H → Prop) (regular : ℝ → H → Prop)
    (synthesis : ∀ c : ℕ → ℝ, (∀ k, 0 ≤ c k) →
      (∀ a : ℕ, ∀ᶠ k : ℕ in atTop, c k * (2 : ℝ) ^ ((a : ℝ) * firstShell k)
        ≤ (2 : ℝ) ^ (-(k : ℝ))) →
      ∃ z, smooth z ∧ ∀ k ≥ 1, ‖B.proj (singletonBit (Nat.pair k 0)) z‖ = c k)
    (lower : ∀ s : ℝ, 0 < s → ∀ y, regular s y → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      ‖B.proj (singletonBit (Nat.pair (k+1) 0)) y‖ * (2 : ℝ) ^ (s * firstShell (k+1)) ≤ C) :
    ∃ z, smooth z ∧ ∀ s : ℝ, 0 < s → ¬ regular s (W z) := by
  obtain ⟨z,hz,hc⟩ := synthesis packetCoeff (fun k => by unfold packetCoeff; positivity) packet_fast
  refine ⟨z,hz,fun s hs hr => ?_⟩
  obtain ⟨C,hC⟩ := lower s hs (W z) hr
  obtain ⟨k,hk,hlt⟩ := packet_blowup s hs C
  have he := successor_norm B h (Nat.pair k 0) z
  simp only [successorIndex, Nat.unpair_pair, hc k hk] at he
  exact (not_le_of_gt hlt) (by rw [← he]; exact hC k hk)

end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
