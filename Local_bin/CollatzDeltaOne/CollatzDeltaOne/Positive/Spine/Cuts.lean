import CollatzDeltaOne.Positive.Spine.Base

/-! A cut keeps a good inverse prefix and leaves the last d moves free.
The free moves are on the left of the word in forward time. -/
noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Test := ℕ → ℕ → ℝ

def probe (t y : ℕ) : Test := fun i x =>
  if 2^t * y ≡ x [MOD 3^i] then (3:ℝ)^i / 2^t else 0

def readout (m : ℕ) (f : Test) : ℝ :=
  ∑ w ∈ good m, f (wt w) (offset w)

def extend (d : ℕ) (f : Test) : Test := fun i x =>
  ∑ w : Word d, f (wt w+i) (2^d*x+3^i*offset w)

def cut (m d y : ℕ) : ℝ := readout m (extend d (probe (d+m) y))

theorem probe_nn (t y i x : ℕ) : 0 ≤ probe t y i x := by
  unfold probe
  split <;> positivity

theorem extend_nn {f : Test} (hf : ∀ i x, 0 ≤ f i x) (d i x : ℕ) :
    0 ≤ extend d f i x := sum_nonneg fun _ _ => hf _ _

theorem extend_zero (f : Test) : extend 0 f = f := by
  funext i x
  simp [extend, wt, offset, Word, Fintype.card_fun]

theorem extend_add (a b : ℕ) (f : Test) :
    extend (a+b) f = extend b (extend a f) := by
  funext i x
  unfold extend
  rw [word_split a b (fun j z => f (j+i) (2^(a+b)*x+3^i*z))]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  exact congrArg₂ f (Nat.add_assoc _ _ _) (by rw [pow_add, pow_add]; ring)

theorem extend_one (f : Test) (i x : ℕ) :
    extend 1 f i x = f i (2*x) + f (i+1) (2*x+3^i) := by
  unfold extend
  rw [CollatzUniformPrefixBound.sum_cons 0]
  simp only [wt_head, offset_head]
  simp [wt, offset, Word, Fintype.card_fun, Nat.add_comm]

def stopAt (m : ℕ) (f : Test) : Test := fun i x =>
  if 5*i ≤ 3*m+200 then f i x else 0

def lostAt (m : ℕ) (f : Test) : Test := fun i x =>
  if 5*i ≤ 3*m+200 then 0 else f i x

theorem read_next (m : ℕ) (f : Test) :
    readout (m+1) f = readout m (extend 1 (stopAt (m+1) f)) := by
  unfold readout good
  rw [sum_filter, sum_filter, sum_cons m]
  refine sum_congr rfl fun w _ => ?_
  have hh (b : Bool) : Fin.tail (firstBit m (b,w)) = w :=
    congrArg Prod.snd ((firstBit m).symm_apply_apply (b,w))
  rw [extend_one]
  simp only [Good, hh, wt_head, offset_head, Bool.toNat_false, Bool.toNat_true,
    Nat.add_zero, Nat.mul_zero, Nat.mul_one, stopAt]
  by_cases hw : Good w <;> simp [hw]

theorem read_split (m : ℕ) (f : Test) :
    readout m (extend 1 f) =
      readout (m+1) f + readout m (extend 1 (lostAt (m+1) f)) := by
  rw [read_next]
  unfold readout
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  unfold extend
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  unfold stopAt lostAt
  split <;> simp

theorem read_le (p d : ℕ) (f : Test) (hf : ∀ i x, 0 ≤ f i x) :
    readout (d+p) f ≤ readout p (extend d f) := by
  induction d generalizing f with
  | zero => rw [extend_zero, zero_add]
  | succ d ih =>
    rw [Nat.succ_add, Nat.add_comm d 1, extend_add]
    refine le_trans ?_ (ih _ (extend_nn hf 1))
    rw [read_split]
    apply le_add_of_nonneg_right
    refine sum_nonneg fun _ _ => extend_nn ?_ _ _ _
    intro i x
    unfold lostAt
    split
    · exact le_rfl
    · apply hf

theorem mass_as_probe {t : ℕ} (S : Finset (Word t)) (y : ℕ) :
    mass S y = ∑ w ∈ S, probe t y (wt w) (offset w) := by
  unfold mass
  refine sum_congr rfl fun w _ => ?_
  unfold Legal probe
  split_ifs <;> rfl

theorem cut_lower (m d y : ℕ) :
    mass (good (d+m)) y ≤ cut m d y := by
  rw [mass_as_probe]
  exact read_le m d (probe (d+m) y) (probe_nn _ _)

theorem cut_upper (m d y : ℕ) :
    cut m d y ≤ mass (univ : Finset (Word (d+m))) y := by
  rw [mass_as_probe, word_split d m (probe (d+m) y), sum_comm]
  unfold cut readout extend
  exact sum_le_sum_of_subset_of_nonneg (subset_univ (good m))
    (fun w _ _ => extend_nn (probe_nn (d+m) y) d (wt w) (offset w))

end CollatzDeltaOne.Positive
end
