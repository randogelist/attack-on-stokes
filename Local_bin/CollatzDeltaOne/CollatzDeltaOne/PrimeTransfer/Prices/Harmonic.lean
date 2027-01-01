import CollatzDeltaOne.Positive.Windows.Adaptive.Density

/-!
A harmonic window for ordinary Collatz successes. Group the odd
starts by the even endpoint just above them. In terms of the inclusive
count A, the normalized odd count through 2k is (A(2k)-A(k))/(2k).
We use its expression in shares, so only convergence of share is needed.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def oddShare (k : ℕ) : ℝ := share (2 * k) - share k / 2

def left (t : ℕ) : ℕ := 1000000000000000 * (t + 1)
def right (t : ℕ) : ℕ := 2000000000000001 * (t + 1)
def width : ℝ := 0.693147181

/-- The summand equals the increment of the odd count from 2(k+1)
to 2(k+2), divided by 2(k+1). This rounds the reciprocal up. -/
def term (k : ℕ) : ℝ :=
  oddShare (k+2) - oddShare (k+1) + oddShare (k+2) / ((k:ℝ)+1)

def window (t : ℕ) : ℝ := ∑ k ∈ Ico (left t) (right t), term k

theorem increment (k : ℕ) :
    term k = (((k:ℝ)+2) * oddShare (k+2) - ((k:ℝ)+1) * oddShare (k+1)) /
      ((k:ℝ)+1) := by
  unfold term
  field_simp
  ring

private theorem log_step {k : ℕ} (hk : 0 < k) :
    1 / ((k:ℝ)+1) ≤ Real.log ((k:ℝ)+1) - Real.log k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < k / ((k:ℝ)+1) by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at h
  have he : (k:ℝ) / ((k:ℝ)+1) - 1 = -(1 / ((k:ℝ)+1)) := by field_simp <;> ring
  linarith

private theorem log_width (t : ℕ) :
    Real.log (right t) - Real.log (left t) ≤ width := by
  have ha : 0 < left t := by unfold left; positivity
  have hb : 0 < right t := by unfold right; positivity
  have hap : (0:ℝ) < left t := by exact_mod_cast ha
  have hbp : (0:ℝ) < right t := by exact_mod_cast hb
  have he : (right t:ℝ) / (left t:ℝ) = 2 * (2000000000000001 / 2000000000000000) := by
    rw [div_eq_iff hap.ne']
    unfold left right
    push_cast
    ring
  rw [← Real.log_div hbp.ne' hap.ne', he, Real.log_mul (by norm_num) (by norm_num)]
  have h := Real.log_le_sub_one_of_pos (by norm_num :
    (0:ℝ) < 2000000000000001 / 2000000000000000)
  unfold width
  linarith [Real.log_two_lt_d9]

private theorem upper {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {u : ℝ} (hu : 0 ≤ u) (hs : ∀ i ≥ a, oddShare i ≤ u) :
    ∑ k ∈ Ico a b, term k ≤ oddShare (b+1) - oddShare (a+1) +
      u * (Real.log b - Real.log a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb, Nat.cast_succ]
    have h : oddShare (b+2) / ((b:ℝ)+1) ≤ u * (Real.log ((b:ℝ)+1) - Real.log b) := by
      calc
        _ ≤ u / ((b:ℝ)+1) := div_le_div_of_nonneg_right (hs _ (by omega)) (by positivity)
        _ = u * (1 / ((b:ℝ)+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (log_step (ha.trans_le hb)) hu
    unfold term at *
    linarith only [ih,h]

private theorem odd_limit {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    Tendsto oddShare atTop (𝓝 (δ/2)) := by
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h := (hd.comp ht).sub (hd.div_const 2)
  rw [show δ - δ / 2 = δ / 2 by ring] at h
  exact h

/-- Any eventual harmonic lower bound forces a density lower bound.
No joint limit theorem for the hitting time is required. -/
theorem of_window {δ z : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    (hδ : 0 ≤ δ) (hw : ∀ᶠ t in atTop, z ≤ window t) :
    z ≤ δ / 2 * width := by
  have hl : Tendsto left atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ left n by unfold left; omega) tendsto_id
  have hr : Tendsto right atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ right n by unfold right; omega) tendsto_id
  have h := odd_limit hd
  have hl' : Tendsto (fun t => left t + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (left n)) hl
  have hr' : Tendsto (fun t => right t + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (right n)) hr
  have bound : ∀ u : ℝ, δ/2 < u → z ≤ u * width := by
    intro u hu
    obtain ⟨i,hi⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hu))
    have hu' : 0 ≤ u := by linarith
    have lim := ((h.comp hr').sub (h.comp hl')).add_const (u * width)
    rw [sub_self, zero_add] at lim
    apply ge_of_tendsto lim
    filter_upwards [hw, hl.eventually (eventually_ge_atTop i)] with t ht hit
    exact ht.trans ((upper (a := left t) (b := right t) (by unfold left; positivity)
      (by unfold left right; omega) hu' (fun j hj => le_of_lt (hi j (hit.trans hj)))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (log_width t) hu') _))
  have lim : Tendsto (fun u : ℝ => u * width) (𝓝[>] (δ/2)) (𝓝 (δ/2 * width)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const width
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono bound)

#print axioms of_window

end CollatzDeltaOne.PrimeTransfer.Prices
end
