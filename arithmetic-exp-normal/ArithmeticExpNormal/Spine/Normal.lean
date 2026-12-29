import Mathlib

/-!
BX09 and BX10. The executable sampler uses a zero-based bit index and the
least prime strictly greater than 3^k. The definition of the real uses
the actual byte series. Only the finite counting estimate at the end of
the file is supplied as a hypothesis.
-/

namespace ArithmeticExpNormal.Normal

open Filter Finset
open scoped Topology

def start (k : ℕ) : ℕ := (3 ^ k - 1) / 2

def stage (t : ℕ) : ℕ := Nat.log 3 (2*t + 1)

def primeAfter (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (m+1))

theorem prime_spec (m : ℕ) :
    m < primeAfter m ∧ Nat.Prime (primeAfter m) := by
  exact Nat.find_spec (Nat.exists_infinite_primes (m+1))

theorem prime_min (m p : ℕ) (h : m < p) (hp : Nat.Prime p) :
    primeAfter m ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (m+1)) ⟨h, hp⟩

theorem prime_bound (m : ℕ) (h : m ≠ 0) : primeAfter m ≤ 2*m := by
  obtain ⟨p,hp,hm,hb⟩ := Nat.exists_prime_lt_and_le_two_mul m h
  exact (prime_min m p hm hp).trans hb

theorem stage_size (k : ℕ) : 2 * start k + 1 = 3 ^ k := by
  have ho : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hd := Nat.mod_add_div (3^k) 2
  rw [ho, Nat.add_comm] at hd
  unfold start
  rw [← hd, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem start_succ (k : ℕ) : start (k+1) = start k + 3^k := by
  have h := stage_size (k+1)
  rw [pow_succ] at h
  have := stage_size k
  omega

theorem stage_window (t : ℕ) :
    start (stage t) ≤ t ∧ t < start (stage t + 1) := by
  have a : 3 ^ stage t ≤ 2*t+1 := Nat.pow_log_le_self 3 (show 2*t+1 ≠ 0 by omega)
  have b : 2*t+1 < 3 ^ (stage t + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
  have h := stage_size (stage t)
  have h' := stage_size (stage t + 1)
  omega

theorem stage_local (k i : ℕ) (hi : i < 3^k) : stage (start k + i) = k := by
  unfold stage
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have := stage_size k
    omega
  · rw [pow_succ]
    have := stage_size k
    omega

/-- ZMod inverse uses the Bezout coefficient, including inverse(0)=0. -/
def residueInv (p : ℕ) (z : ℤ) : ℕ := ((z : ZMod p)⁻¹).val

def byteAt (s : ℤ) (k i : ℕ) : Fin 256 :=
  let p := primeAfter (3^k)
  let u := residueInv p (s + (i : ℤ))
  ⟨256*u / p, by
    have hp : 0 < p := (prime_spec (3^k)).2.pos
    letI : NeZero p := ⟨hp.ne'⟩
    have hu : u < p := ZMod.val_lt (((s + (i : ℤ) : ℤ) : ZMod p)⁻¹)
    exact (Nat.div_lt_iff_lt_mul hp).2 (by omega)⟩

def bytes (s : ℤ) (t : ℕ) : Fin 256 :=
  byteAt s (stage t) (t - start (stage t))

theorem byte_local (s : ℤ) (k i : ℕ) (hi : i < 3^k) :
    bytes s (start k + i) = byteAt s k i := by
  simp [bytes, stage_local k i hi]

def bits (s : ℤ) (n : ℕ) : Fin 2 :=
  ⟨((bytes s (n / 8)).val / 2 ^ (7 - n % 8)) % 2, Nat.mod_lt _ (by decide)⟩

def accumulate {b : ℕ} (a : ℕ → Fin b) : ℕ → ℤ
  | 0 => 0
  | n+1 => (b : ℤ) * accumulate a n + ((a n).val : ℤ)

def «prefix» (s : ℤ) : ℕ → ℤ := accumulate (bits s)

noncomputable def value (s : ℤ) : ℝ := Real.ofDigits (bytes s)

theorem prefix_step (s : ℤ) (n : ℕ) :
    «prefix» s (n+1) = 2 * «prefix» s n + ((bits s n).val : ℤ) := by
  simp only [«prefix», accumulate, Nat.cast_ofNat]

set_option maxHeartbeats 800000 in
/-- At the end of a byte, eight binary steps agree with one radix-256 step. -/
theorem append_octet (s : ℤ) (t : ℕ) :
    «prefix» s (8*(t+1)) = 256 * «prefix» s (8*t) + ((bytes s t).val : ℤ) := by
  have entry (j : ℕ) (hj : j < 8) :
      (bits s (8*t+j)).val = ((bytes s t).val / 2 ^ (7-j)) % 2 := by
    simp only [bits, show (8*t+j)/8 = t by omega, show (8*t+j)%8 = j by omega]
  have step (j : ℕ) (hj : j < 8) :
      «prefix» s (8*t+(j+1)) = 2 * «prefix» s (8*t+j) +
        ((((bytes s t).val / 2 ^ (7-j)) % 2 : ℕ) : ℤ) := by
    rw [← Nat.add_assoc, prefix_step s (8*t+j), entry j hj]
  have h0 := step 0 (by decide)
  have h1 := step 1 (by decide)
  have h2 := step 2 (by decide)
  have h3 := step 3 (by decide)
  have h4 := step 4 (by decide)
  have h5 := step 5 (by decide)
  have h6 := step 6 (by decide)
  have h7 := step 7 (by decide)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  have hb := (bytes s t).isLt
  rw [show 8*(t+1) = 8*t+8 by omega, h7, h6, h5, h4, h3, h2, h1, h0]
  omega

theorem whole_bytes (s : ℤ) (t : ℕ) :
    «prefix» s (8*t) = accumulate (bytes s) t := by
  induction t with
  | zero => simp [«prefix», accumulate]
  | succ t ih => rw [append_octet, ih, accumulate, Nat.cast_ofNat]

/-- An arithmetic witness for a specified small inverse. -/
private theorem residue_eq (p y : ℕ) (z : ℤ) (hy : y < p)
    (hz : z * (y : ℤ) = 1 ∨ z * (y : ℤ) = (p : ℤ) + 1) :
    residueInv p z = y := by
  have h : ((z * (y : ℤ) : ℤ) : ZMod p) = 1 := by
    rcases hz with h | h <;> rw [h] <;> simp [ZMod.natCast_self]
  have hh : (z : ZMod p) * (y : ZMod p) = 1 := by simpa using h
  unfold residueInv
  rw [ZMod.inv_eq_of_mul_eq_one p (z : ZMod p) (y : ZMod p) hh,
    ZMod.val_natCast_of_lt hy]

/-- In a sufficiently long stage, a zero byte is forced by inverse 1 or 2.
In particular, nonambiguity of the expansion needs no distribution input. -/
theorem late_zero (s : ℤ) (n : ℕ) : ∃ t ≥ n, (bits s t).val = 0 := by
  obtain ⟨k,hk'⟩ : ∃ k : ℕ, 2*n + 2*s.natAbs + 1024 < 3^k :=
    ⟨2*n + 2*s.natAbs + 1024, Nat.lt_pow_self (by decide : 1 < 3)⟩
  let m : ℕ := 3^k
  let p := primeAfter m
  have hk : 2*n + 2*s.natAbs + 1024 < m := hk'
  have hp : m < p := (prime_spec m).1
  have hq : p ≤ 2*m := prime_bound m (by omega)
  have hPrime : Nat.Prime p := (prime_spec m).2
  have hodd : p % 2 = 1 := hPrime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  obtain ⟨i,hi,hu⟩ : ∃ i < m, residueInv p (s + (i : ℤ)) ≤ 2 := by
    by_cases hs : s ≤ 0
    · refine ⟨(1-s).toNat, by omega, ?_⟩
      exact (residue_eq p 1 (s + ((1-s).toNat : ℤ)) (by omega)
        (Or.inl (by norm_num <;> omega))).le.trans (by decide)
    · refine ⟨(p+1)/2 - s.toNat, by omega, ?_⟩
      exact (residue_eq p 2 (s + (((p+1)/2 - s.toNat : ℕ) : ℤ)) (by omega)
        (Or.inr (by norm_num <;> omega))).le
  have h0 : (byteAt s k i).val = 0 := by
    change 256 * residueInv p (s + (i : ℤ)) / p = 0
    exact Nat.div_eq_of_lt (by omega)
  have hstart : 2 * start k + 1 = m := stage_size k
  refine ⟨8*(start k+i), by omega, ?_⟩
  have hd : 8*(start k+i) / 8 = start k+i := by omega
  simp only [bits, hd, byte_local s k i hi, h0, Nat.zero_div, Nat.zero_mod]

noncomputable def tailValue {b : ℕ} (a : ℕ → Fin b) (n : ℕ) : ℝ :=
  Real.ofDigits (fun j => a (j+n))

theorem tail_step {b : ℕ} (a : ℕ → Fin b) (hb : 0 < b) (n : ℕ) :
    (b : ℝ) * tailValue a n = ((a n).val : ℝ) + tailValue a (n+1) := by
  have ht : (fun i : ℕ => a (i + 1 + n)) = (fun i => a (i + (n+1))) := by
    funext i
    congr 1
    omega
  have hb' : (b : ℝ) ≠ 0 := by positivity
  unfold tailValue
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun j => a (j+n)) 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one, ht]
  field_simp <;> ring

theorem scaled {b : ℕ} (a : ℕ → Fin b) (hb : 0 < b) (n : ℕ) :
    (b : ℝ)^n * Real.ofDigits a = (accumulate a n : ℝ) + tailValue a n := by
  induction n with
  | zero => simp [accumulate, tailValue]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, tail_step a hb, accumulate]
    push_cast
    ring

theorem bits_value (s : ℤ) : Real.ofDigits (bits s) = value s := by
  have bound (t : ℕ) : |(256 : ℝ)^t * (Real.ofDigits (bits s) - value s)| ≤ 1 := by
    have hx := scaled (bits s) (by decide) (8*t)
    have hy := scaled (bytes s) (by decide) t
    rw [show accumulate (bits s) (8*t) = accumulate (bytes s) t from whole_bytes s t,
      pow_mul] at hx
    norm_num at hx hy
    unfold value
    rw [mul_sub, hx, hy, add_sub_add_left_eq_sub]
    unfold tailValue
    have h1 := Real.ofDigits_nonneg (fun j => bits s (j+8*t))
    have h2 := Real.ofDigits_le_one (fun j => bits s (j+8*t))
    have h3 := Real.ofDigits_nonneg (fun j => bytes s (j+t))
    have h4 := Real.ofDigits_le_one (fun j => bytes s (j+t))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra h
  have hp : 0 < |Real.ofDigits (bits s) - value s| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (1 / |Real.ofDigits (bits s) - value s|)
    (by norm_num : (1 : ℝ) < 256)
  have hb := bound t
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (256 : ℝ)^t)] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hp).mp ht)

theorem tail_lt_one (s : ℤ) (n : ℕ) : tailValue (bits s) n < 1 := by
  obtain ⟨t,ht,hz⟩ := late_zero s n
  let a := fun j => bits s (j+n)
  let b := fun _ : ℕ => Fin.last 1
  have hle : Real.ofDigitsTerm a ≤ Real.ofDigitsTerm b := by
    intro i
    unfold Real.ofDigitsTerm
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hi : (a i).val ≤ (b i).val := by
      change (a i).val ≤ 1
      exact Nat.le_of_lt_succ (a i).isLt
    exact Nat.cast_le.mpr hi
  have hlt : Real.ofDigitsTerm a (t-n) < Real.ofDigitsTerm b (t-n) := by
    unfold Real.ofDigitsTerm
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have hi : (a (t-n)).val < (b (t-n)).val := by
      change (bits s (t-n+n)).val < 1
      rw [Nat.sub_add_cancel ht, hz]
      decide
    exact_mod_cast hi
  have h : Real.ofDigits a < Real.ofDigits b :=
    Summable.tsum_lt_tsum hle hlt Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  exact h.trans_eq (Real.ofDigits_const_last_eq_one 1)

theorem prefix_floor (s : ℤ) (n : ℕ) :
    «prefix» s n = ⌊(2 : ℝ)^n * value s⌋ := by
  have h := scaled (bits s) (by decide) n
  rw [bits_value] at h
  norm_num at h
  have h0 : 0 ≤ tailValue (bits s) n := Real.ofDigits_nonneg _
  have h1 := tail_lt_one s n
  unfold «prefix»
  symm
  apply Int.floor_eq_iff.mpr
  rw [h]
  constructor <;> linarith

/-- Canonical base-two readout of a real, with overlapping word counts. -/
noncomputable def digitOf (x : ℝ) (n : ℕ) : ℤ :=
  ⌊(2 : ℝ)^(n+1)*x⌋ - 2*⌊(2 : ℝ)^n*x⌋

def emitted (s : ℤ) (n : ℕ) : ℤ := (bits s n).val

theorem canonical (s : ℤ) : digitOf (value s) = emitted s := by
  funext n
  unfold digitOf emitted
  rw [← prefix_floor, ← prefix_floor, prefix_step]
  ring

noncomputable def hit {m : ℕ} (u : ℕ → ℤ) (w : Fin m → Fin 2) (t : ℕ) : ℝ :=
  if ∀ j : Fin m, u (t+j.val) = ((w j).val : ℤ) then 1 else 0

def IsNormal (x : ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ w : Fin m → Fin 2,
    Tendsto (fun N : ℕ => (∑ t ∈ range N, hit (digitOf x) w t) / (N : ℝ))
      atTop (𝓝 ((1/2 : ℝ)^m))

noncomputable def errorAt (s : ℤ) {m : ℕ} (w : Fin m → Fin 2) (t : ℕ) : ℝ :=
  hit (emitted s) w t - (1/2 : ℝ)^m

/-- Finite discrepancy input. For each fixed alignment and binary pattern
it asks for a bound over starts in an initial portion of a single stage,
including any crossing windows. Equation (12) in the note, the alignment
count and Bertrand give this after absorbing the polynomial in k into
the gap between sqrt 3 and 2. No limit statement is an input. -/
def Inputs : Prop :=
  ∀ (s : ℤ) (m : ℕ), 0 < m → ∀ w : Fin m → Fin 2,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k L : ℕ), L ≤ 8*3^k → ∀ r ∈ range 8,
      |∑ i ∈ range L, if i % 8 = r then errorAt s w (8*start k+i) else 0| ≤ C * 2^k

/-- Reassemble the eight alignments. -/
theorem merge_alignments (f : ℕ → ℝ) (L : ℕ) (B : ℝ)
    (h : ∀ r ∈ range 8, |∑ i ∈ range L, if i % 8 = r then f i else 0| ≤ B) :
    |∑ i ∈ range L, f i| ≤ 8 * B := by
  have he : (∑ r ∈ range 8, ∑ i ∈ range L, if i % 8 = r then f i else 0)
      = ∑ i ∈ range L, f i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i % 8 < 8 := Nat.mod_lt _ (by decide)
    simp [Finset.sum_ite_eq, hi]
  calc
    |∑ i ∈ range L, f i| = |∑ r ∈ range 8, ∑ i ∈ range L,
        if i % 8 = r then f i else 0| := by rw [he]
    _ ≤ ∑ r ∈ range 8, |∑ i ∈ range L, if i % 8 = r then f i else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ range 8, B := Finset.sum_le_sum h
    _ = 8*B := by simp

theorem stage_tendsto : Tendsto (fun N : ℕ => stage (N / 8)) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro k
  filter_upwards [eventually_ge_atTop (8 * 3^k)] with N hN
  change k ≤ Nat.log 3 (2 * (N/8) + 1)
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 3)
    (show 2*(N/8)+1 ≠ 0 by omega)).2
  omega

/-- In particular, this bound covers an unfinished final stage. -/
theorem total_error (f : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (he : ∀ k L : ℕ, L ≤ 8*3^k →
      |∑ i ∈ range L, f (8*start k+i)| ≤ 8*(C*2^k)) (N : ℕ) :
    |∑ i ∈ range N, f i| ≤ (16*C)*2^(stage (N/8)) := by
  have sum_start (k : ℕ) : |∑ i ∈ range (8*start k), f i| ≤ 8*(C*2^k) := by
    induction k with
    | zero =>
      rw [show start 0 = 0 by rfl]
      simp <;> positivity
    | succ k ih =>
      rw [start_succ, Nat.mul_add, Finset.sum_range_add]
      refine (abs_add_le _ _).trans ?_
      have hi := he k (8*3^k) le_rfl
      rw [pow_succ]
      linarith
  let k := stage (N/8)
  obtain ⟨hl,hu⟩ : start k ≤ N/8 ∧ N/8 < start (k+1) := stage_window _
  rw [start_succ] at hu
  let L := N - 8*start k
  have hL : L ≤ 8*3^k := by unfold L; omega
  have hN : N = 8*start k + L := by unfold L; omega
  change |∑ i ∈ range N, f i| ≤ 16*C*2^k
  conv_lhs => rw [hN]
  rw [Finset.sum_range_add]
  refine (abs_add_le _ _).trans ?_
  linarith [sum_start k, he k L hL]

theorem BX09 (s : ℤ) (n : ℕ) :
    «prefix» s n = ⌊(2 : ℝ)^n * value s⌋ :=
  prefix_floor s n

theorem BX10 (h : Inputs) (s : ℤ) : IsNormal (value s) := by
  intro m hm w
  rw [canonical]
  obtain ⟨C,hC,hstage⟩ := h s m hm w
  have herr := total_error (errorAt s w) C hC (fun k L hL =>
    merge_alignments (fun i => errorAt s w (8*start k+i)) L (C*2^k)
      (hstage k L hL))
  have hr : Tendsto (fun N : ℕ => (16*C) * (2/3 : ℝ)^(stage (N/8))) atTop (𝓝 0) := by
    have hg : Tendsto (fun k : ℕ => (2/3 : ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [Function.comp_def, mul_zero] using
      (hg.comp stage_tendsto).const_mul (16*C)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N hN hn
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp' : (N : ℝ) ≠ 0 := hp.ne'
  have hk : (3:ℝ)^(stage (N/8)) ≤ N := by
    have hw := (stage_window (N/8)).1
    have hs := stage_size (stage (N/8))
    have hz : (3:ℕ)^(stage (N/8)) ≤ N := by omega
    exact_mod_cast hz
  have heq : (∑ i ∈ range N, hit (emitted s) w i) / (N : ℝ) - (1/2:ℝ)^m =
      (∑ i ∈ range N, errorAt s w i) / (N:ℝ) := by
    simp only [errorAt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_range]
    field_simp <;> ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hp]
  calc
    _ ≤ ((16*C)*2^(stage (N/8))) / (N : ℝ) :=
      div_le_div_of_nonneg_right (herr N) hp.le
    _ ≤ ((16*C)*2^(stage (N/8))) / (3:ℝ)^(stage (N/8)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hk
    _ = (16*C)*(2/3 : ℝ)^(stage (N/8)) := by rw [div_pow, mul_div_assoc]
    _ < ε := hN

end ArithmeticExpNormal.Normal
