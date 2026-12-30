import CollatzDeltaOne.PrimeTransfer.Matrix
import CollatzDeltaOne.Spine.Statement

/-! Finite ordinary clocks and the pair reduction for Revision 4. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

def deadline (n : ℕ) : ℕ := 8 * Nat.clog 2 n

def onTime (n : ℕ) : Prop :=
  ∃ k ∈ range (deadline n + 1), CollatzDensity.ordinaryOrbit k n = 1

def late (n : ℕ) : ℝ := by
  classical
  exact if onTime n then 0 else 1

theorem late_binary (n : ℕ) : late n = 0 ∨ late n = 1 := by
  classical
  unfold late
  split <;> simp

theorem hit_of_onTime {n : ℕ} (hn : 0 < n) (h : onTime n) : hit n := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨hn, k, hk⟩

/-- R in §13. Remove the least factors of Mersenne numbers of odd prime exponent. -/
def primeRoot (r : ℕ) : Prop :=
  Nat.Prime r ∧ 2 < r ∧ ¬ ∃ p : ℕ, Nat.Prime p ∧ 2 < p ∧
    Nat.minFac (2^p - 1) = r

def roots (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico x (2*x)).filter primeRoot

abbrev Lists := ℕ → Finset ℕ

def smallRoots (m : ℕ) := roots (2^(m^3))
def largeRoots (m : ℕ) := roots (2^(m^4))

def column (P : Lists) (m q : ℕ) : ℝ :=
  avg (P m) (fun p => late (p*q))

/-- Independent smaller factors, sampled with replacement. -/
def pairError (P Q : Lists) (m : ℕ) : ℝ :=
  avg (Q m) (fun q =>
    avg (P m) (fun p => avg (P m) (fun j => |late (p*q) - late (j*q)|)))

def refError (P Q : Lists) (m : ℕ) : ℝ :=
  avg (Q m) (fun q => avg (P m) (fun p => |late (p*q) - late q|))

def single (Q : Lists) (m : ℕ) : ℝ := avg (Q m) late

def test (P Q : Lists) (b : ℝ) (v : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  avg (Q m) (fun q => (column P m q - b) * v m q)

/-- Column specialization of (P35). Coefficients may depend on the clock data. -/
def Transfer (P Q : Lists) (b : ℝ) : Prop :=
  ∀ v : ℕ → ℕ → ℝ, (∀ᶠ m in atTop, ∀ q, |v m q| ≤ 1) →
    Tendsto (test P Q b v) atTop (𝓝 0)

/-- Only an upper sieve estimate is needed for the unmultiplied prime. -/
def PrimeUpper (Q : Lists) (b : ℝ) : Prop :=
  ∃ (C : ℝ) (err : ℕ → ℝ), Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, single Q m ≤ C*b + err m

def Populated (P Q : Lists) : Prop :=
  ∀ᶠ m in atTop, (P m).Nonempty ∧ (Q m).Nonempty

def SmallAlong (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m ≥ N, f m < ε

private theorem small_of_limit {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    SmallAlong f := by
  intro ε hε N
  obtain ⟨m, hm⟩ := ((eventually_ge_atTop N).and ((tendsto_order.1 h).2 ε hε)).exists
  exact ⟨m, hm⟩

private theorem not_small_of_eventual {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ m in atTop, a < f m) : ¬ SmallAlong f := by
  intro hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨m, hm, hlt⟩ := hs a ha N
  exact (hN m hm).not_ge hlt.le

private theorem avg_affine_two {s : Finset ℕ} (hs : s.Nonempty)
    (a c d : ℝ) (f g : ℕ → ℝ) :
    avg s (fun i => a + c*f i + d*g i) = a + c*avg s f + d*avg s g := by
  have hc := avg_const hs a
  unfold avg at hc ⊢
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, hc]
  ring

private theorem pair_decompose {P Q : Lists} {m : ℕ}
    (hp : (P m).Nonempty) (hq : (Q m).Nonempty) (b : ℝ) :
    pairError P Q m = 2*b*(1-b) + 2*test P Q b (fun j q => 1-column P j q-b) m := by
  let v : ℕ → ℝ := fun q => (column P m q - b) * (1-column P m q-b)
  calc
    pairError P Q m = avg (Q m) (fun q => 2*b*(1-b) + 2*v q + 0*v q) := by
      unfold pairError
      apply congrArg (avg (Q m))
      funext q
      rw [pair_formula hp (fun p => late (p*q)) (fun p => late_binary (p*q))]
      dsimp [v, column]
      ring
    _ = _ := by
      rw [avg_affine_two hq]
      simp only [zero_mul, add_zero, v, test]

theorem pair_limit {P Q : Lists} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hne : Populated P Q) (h : Transfer P Q b) :
    Tendsto (pairError P Q) atTop (𝓝 (2*b*(1-b))) := by
  have ht := h (fun m q => 1 - column P m q - b) (by
    filter_upwards [hne] with m hm
    intro q
    obtain ⟨hl, hu⟩ := avg_bounds hm.1 (fun p => late (p*q)) (fun p => late_binary (p*q))
    unfold column
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  have he : pairError P Q =ᶠ[atTop]
      (fun m => 2*b*(1-b) + 2*test P Q b (fun j q => 1-column P j q-b) m) := by
    filter_upwards [hne] with m hm
    exact pair_decompose hm.1 hm.2 b
  have hl := (tendsto_const_nhds (x := 2*b*(1-b))).add (ht.const_mul (2:ℝ))
  rw [mul_zero, add_zero] at hl
  exact hl.congr' he.symm

theorem pair_criterion {P Q : Lists} {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (hne : Populated P Q) (h : Transfer P Q b) :
    SmallAlong (pairError P Q) ↔ b = 0 := by
  have ht := pair_limit hb hb'.le hne h
  constructor
  · intro hs
    by_contra h0
    have hpos : 0 < 2*b*(1-b) := mul_pos
      (mul_pos (by norm_num) (lt_of_le_of_ne hb (Ne.symm h0))) (sub_pos.2 hb')
    exact not_small_of_eventual (half_pos hpos)
      ((tendsto_order.1 ht).1 _ (half_lt_self hpos)) hs
  · rintro rfl
    simp only [mul_zero, zero_mul] at ht
    exact small_of_limit ht

private def signs (_m q : ℕ) : ℝ := 1 - 2*late q

theorem ref_decompose {P Q : Lists} {m : ℕ}
    (hp : (P m).Nonempty) (hq : (Q m).Nonempty) (b : ℝ) :
    refError P Q m = b + (1-2*b)*single Q m + test P Q b signs m := by
  let v : ℕ → ℝ := fun q => (column P m q - b) * signs m q
  calc
    refError P Q m = avg (Q m) (fun q => b + (1-2*b)*late q + 1*v q) := by
      unfold refError
      apply congrArg (avg (Q m))
      funext q
      rw [ref_formula hp (fun p => late (p*q)) (fun p => late_binary (p*q))
        (late q) (late_binary q)]
      dsimp [v, column, signs]
      ring
    _ = _ := by
      rw [avg_affine_two hq]
      simp only [one_mul, single, test, v]

/-- The implication to zero deficit uses no upper estimate for single primes. -/
theorem deficit_zero_of_ref {P Q : Lists} {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (hne : Populated P Q) (h : Transfer P Q b) (hs : SmallAlong (refError P Q)) :
    b = 0 := by
  by_contra hz
  have hm : 0 < min b (1-b) := lt_min (lt_of_le_of_ne hb (Ne.symm hz)) (sub_pos.2 hb')
  have ht := h signs (Eventually.of_forall fun _ q => by
    rcases late_binary q with hq | hq <;> norm_num [signs, hq])
  apply not_small_of_eventual (f := refError P Q) (half_pos hm) _ hs
  filter_upwards [hne, (tendsto_order.1 ht).1 _ (neg_lt_zero.2 (half_pos hm))] with m hpop he
  rw [ref_decompose hpop.1 hpop.2 b]
  have hr : 0 ≤ single Q m ∧ single Q m ≤ 1 := avg_bounds hpop.2 late late_binary
  have h1 := mul_le_mul_of_nonneg_right (min_le_left b (1-b)) (sub_nonneg.mpr hr.2)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right b (1-b)) hr.1
  linarith only [h1, h2, he]

theorem ref_criterion {P Q : Lists} {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (hne : Populated P Q) (h : Transfer P Q b) (hu : PrimeUpper Q b) :
    SmallAlong (refError P Q) ↔ b = 0 := by
  refine ⟨deficit_zero_of_ref hb hb' hne h, ?_⟩
  rintro rfl
  obtain ⟨C, err, herr, hupper⟩ := hu
  have ht := h signs (Eventually.of_forall fun _ q => by
    rcases late_binary q with hq | hq <;> norm_num [signs, hq])
  intro ε hε N
  obtain ⟨m, hm, hp, hu', he, ht'⟩ := ((eventually_ge_atTop N).and
    (Filter.Eventually.and hne (hupper.and (((tendsto_order.1 herr).2 _ (half_pos hε)).and
      ((tendsto_order.1 ht).2 _ (half_pos hε)))))).exists
  refine ⟨m, hm, ?_⟩
  rw [ref_decompose hp.1 hp.2 0]
  linarith only [hu', he, ht']

end CollatzDeltaOne.PrimeTransfer
end
