import OldroydBConcentration.Spine.Defs

/-!
Concentration on positive runs. The estimates on the individual weighted
paths and the allocation of the cubic kernel are explicit hypotheses.
-/

namespace OldroydBConcentration

open Finset

/-- A low correlation pays for the same deficit as a short path.
This calculation applies both to a run and to an entire shift. -/
private theorem low_correlation {a e d t w r v : ℝ}
    (ha : 0 ≤ a) (ht : a * (1 - t) = e + d)
    (hw : w ≤ (1 + e) * v - a * (v - r)) (hr : r ≤ t * v) :
    w ≤ (1 - d) * v := by
  have hm := mul_le_mul_of_nonneg_left hr ha
  have hs : a * (1 - t) * v = (e + d) * v :=
    congrArg (fun z : ℝ => z * v) ht
  linarith only [hw, hm, hs]

private theorem positive_summand {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! hnone
  exact (not_le_of_gt h) (sum_nonpos hnone)

/-- Sum the estimates for the shifts without dividing by the total mass
or the energy. In particular both zero cases are covered. -/
private theorem aggregate_shifts {ι : Type*} (s : Finset ι) (x w v : ι → ℝ)
    {c energy e d : ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (halloc : c ≤ 2 * ∑ i ∈ s, x i * w i)
    (h : ∀ i ∈ s, w i ≤ (1 - d) * energy + (e + d) * v i) :
    c ≤ 2 * (1 - d) * (∑ i ∈ s, x i) * energy +
      2 * (e + d) * (∑ i ∈ s, x i * v i) := by
  calc
    c ≤ 2 * ∑ i ∈ s, x i * w i := halloc
    _ ≤ 2 * ∑ i ∈ s, ((1 - d) * energy * x i + (e + d) * (x i * v i)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine sum_le_sum fun i hi => ?_
      calc
        x i * w i ≤ x i * ((1 - d) * energy + (e + d) * v i) :=
          mul_le_mul_of_nonneg_left (h i hi) (hx i hi)
        _ = _ := by ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      ring

private theorem sum_path_bounds {ι : Type*} (s : Finset ι) (w r v : ι → ℝ)
    {a e : ℝ} (h : ∀ j ∈ s, w j ≤ (1 + e) * v j - a * (v j - r j)) :
    (∑ j ∈ s, w j) ≤ (1 + e) * (∑ j ∈ s, v j) -
      a * ((∑ j ∈ s, v j) - ∑ j ∈ s, r j) := by
  calc
    (∑ j ∈ s, w j) ≤ ∑ j ∈ s, ((1 + e) * v j - a * (v j - r j)) :=
      sum_le_sum h
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib]

private theorem path_corr_le (v : ℕ → ℝ) (l : ℕ) (hl : v l = 0) :
    (∑ k ∈ range l, v k * v (k + 1)) ≤ ∑ k ∈ range l, v k ^ 2 := by
  have h : ∀ m : ℕ, 2 * (∑ k ∈ range m, v k * v (k + 1)) + v 0 ^ 2 ≤
      2 * (∑ k ∈ range m, v k ^ 2) + v m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith only [ih, sq_nonneg (v m - v (m + 1))]
  have hh := h l
  rw [hl] at hh
  linarith only [hh, sq_nonneg (v 0)]

theorem run_correlation_le {N n : ℕ} {x : ℕ → ℝ} (hn : 0 < n)
    (cut : ∀ i, N < i → x i = 0) {J : Finset ℕ} (hj : J ∈ runs N n x)
    (v : ℕ → ℝ) (hz : ∀ i, x i = 0 → v i = 0) :
    (∑ i ∈ J, v i * v (i + n)) ≤ ∑ i ∈ J, v i ^ 2 := by
  obtain ⟨a, l, _, _, hJ, _, hlast⟩ := run_spec N n x hn cut hj
  rw [hJ, run_sum n a l hn (fun i => v i * v (i + n)),
    run_sum n a l hn (fun i => v i ^ 2)]
  simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
    path_corr_le (fun k => v (a + k * n)) l (hz _ hlast)

open scoped Classical

/-- Impose the whole-shift test before counting any run in that shift. -/
private theorem shift_bound {p : ℕ → ℕ → ℝ} {D H : ℕ} {a e d t : ℝ}
    (ha : 0 ≤ a) (ht : a * (1 - t) = e + d)
    (hf : FullBound p a e) (hs : ShortBound p D H d)
    (N n : ℕ) (x : ℕ → ℝ) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    weight p x n (Icc 1 N) ≤ (1 - d) * E3 N x + (e + d) *
      (if t * E3 N x < corr x n (Icc 1 N) then
         ∑ J ∈ runs N n x, if Good x n D H t J then energy x J else 0
       else 0) := by
  have hz : ∀ i, x i = 0 → u x i = 0 := by
    intro i hi
    simp only [u, hi, mul_zero]
  have hw : (∑ J ∈ runs N n x, weight p x n J) = weight p x n (Icc 1 N) :=
    sum_runs N n x (fun i => p n i * (u x i * u x (i + n))) hn
      (fun i hi => by simp only [hz i hi, zero_mul, mul_zero])
  have hr : (∑ J ∈ runs N n x, corr x n J) = corr x n (Icc 1 N) :=
    sum_runs N n x (fun i => u x i * u x (i + n)) hn
      (fun i hi => by simp only [hz i hi, zero_mul])
  have he : (∑ J ∈ runs N n x, energy x J) = E3 N x := by
    rw [← energy_eq N x]
    exact sum_runs N n x (fun i => (u x i) ^ 2) hn
      (fun i hi => by simp [hz i hi])
  have hfull : ∀ J ∈ runs N n x,
      weight p x n J ≤ (1 + e) * energy x J - a * (energy x J - corr x n J) := by
    intro J hj
    linarith only [hf N n x hn hx cut J hj]
  by_cases h : t * E3 N x < corr x n (Icc 1 N)
  · rw [if_pos h, ← hw, ← he, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun J hj => ?_
    have hb := hfull J hj
    by_cases hg : Good x n D H t J
    · rw [if_pos hg]
      have hce : corr x n J ≤ energy x J := run_correlation_le hn cut hj (u x) hz
      have hcost := mul_nonneg ha (sub_nonneg.mpr hce)
      linarith only [hb, hcost]
    · rw [if_neg hg, mul_zero, add_zero]
      by_cases hsz : J.card < D ∨ ∀ i ∈ J, i ≤ H*n
      · exact hs N n x hn hx cut J hj hsz
      · have hsize : D ≤ J.card := le_of_not_gt (fun hlt => hsz (Or.inl hlt))
        have hfar : ∃ i ∈ J, H*n < i := by
          by_contra! hnear
          exact hsz (Or.inr hnear)
        exact low_correlation ha ht hb (le_of_not_gt fun hgt => hg ⟨hsize, hfar, hgt⟩)
  · rw [if_neg h, mul_zero, add_zero]
    have hall := sum_path_bounds (runs N n x) (weight p x n) (corr x n)
      (energy x) (a := a) (e := e) hfull
    rw [hw, he, hr] at hall
    exact low_correlation ha ht hall (le_of_not_gt h)

/-- Concentration inequality for any row satisfying the two path estimates
and the summed allocation inequality. -/
theorem concentration {p : ℕ → ℕ → ℝ} {D H : ℕ} {a e d t : ℝ}
    (ha : 0 ≤ a) (ht : a * (1 - t) = e + d)
    (hp : Allocation p) (hf : FullBound p a e) (hs : ShortBound p D H d)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ 2 * (1 - d) * A N x * E3 N x + 2 * (e + d) * X N x D H t := by
  exact aggregate_shifts (Icc 1 N) x (fun n => weight p x n (Icc 1 N))
    (fun n => if t * E3 N x < corr x n (Icc 1 N) then
       ∑ J ∈ runs N n x, if Good x n D H t J then energy x J else 0
     else 0)
    (energy := E3 N x) (e := e) (d := d) (fun i _ => hx i) (hp N x hx)
    (fun n hn => shift_bound ha ht hf hs N n x (mem_Icc.mp hn).1 hx cut)

theorem concentration_T {p : ℕ → ℕ → ℝ} (hp : Allocation p)
    (hf : FullBound p (27/100) (65/10000)) (hs : ShortBound p 18 20 (7/1000))
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (1986/1000) * A N x * E3 N x + (27/1000) * X N x 18 20 (19/20) := by
  have h := concentration (a := 27/100) (e := 65/10000) (d := 7/1000)
    (t := 19/20) (by norm_num) (by norm_num) hp hf hs N x hx cut
  linarith only [h]

theorem concentration_S {p : ℕ → ℕ → ℝ} (hp : Allocation p)
    (hf : FullBound p (195/1000) (575/100000)) (hs : ShortBound p 26 29 (1/10000))
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (19998/10000) * A N x * E3 N x + (117/10000) * X N x 26 29 (97/100) := by
  have h := concentration (a := 195/1000) (e := 575/100000) (d := 1/10000)
    (t := 97/100) (by norm_num) (by norm_num) hp hf hs N x hx cut
  linarith only [h]

theorem necessary_T (N : ℕ) (x : ℕ → ℝ)
    (hT : C N x ≤ (1986/1000) * A N x * E3 N x +
      (27/1000) * X N x 18 20 (19/20))
    (bad : 2 * A N x * E3 N x < C N x) :
    (14/27) * A N x * E3 N x < X N x 18 20 (19/20) := by
  linarith only [bad, hT]

theorem necessary_S (N : ℕ) (x : ℕ → ℝ)
    (hS : C N x ≤ (19998/10000) * A N x * E3 N x +
      (117/10000) * X N x 26 29 (97/100))
    (bad : 2 * A N x * E3 N x < C N x) :
    (2/117) * A N x * E3 N x < X N x 26 29 (97/100) := by
  linarith only [bad, hS]

/-- Positive concentration selects a single active shift and a qualifying
run in that same shift. -/
theorem witness_of_X_pos {N D H : ℕ} {x : ℕ → ℝ} {t : ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : 0 < X N x D H t) :
    ∃ n ∈ Icc 1 N, 0 < x n ∧ t * E3 N x < corr x n (Icc 1 N) ∧
      ∃ J ∈ runs N n x, Good x n D H t J := by
  unfold X at h
  obtain ⟨n, hn, hterm⟩ := positive_summand _ _ h
  have hnpos : 0 < x n := by
    rcases (hx n).eq_or_lt with he | hp
    · rw [← he, zero_mul] at hterm
      exact False.elim (lt_irrefl _ hterm)
    · exact hp
  by_cases hh : t * E3 N x < corr x n (Icc 1 N)
  · rw [if_pos hh] at hterm
    have hj : 0 < ∑ J ∈ runs N n x, if Good x n D H t J then energy x J else 0 := by
      by_contra! hl
      exact (not_le_of_gt hterm) (mul_nonpos_of_nonneg_of_nonpos (hx n) hl)
    obtain ⟨J, hJ, hpos⟩ := positive_summand _ _ hj
    refine ⟨n, hn, hnpos, hh, J, hJ, ?_⟩
    by_contra hbad
    rw [if_neg hbad] at hpos
    exact lt_irrefl _ hpos
  · rw [if_neg hh, mul_zero] at hterm
    exact False.elim (lt_irrefl _ hterm)

/-- Recover the common shift of the public parity reduction from T. -/
theorem common_shift_of_T (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (hT : C N x ≤ (1986/1000) * A N x * E3 N x +
      (27/1000) * X N x 18 20 (19/20))
    (bad : 2 * A N x * E3 N x < C N x) :
    ∃ n ∈ Icc 1 N, 0 < x n ∧ (19/20 : ℝ) * E3 N x < corr x n (Icc 1 N) ∧
      ∃ i : ℕ, 1 ≤ i ∧ ∀ k : ℕ, k < 18 → 0 < x (i + k*n) := by
  have ha : 0 ≤ A N x := by
    unfold A
    exact sum_nonneg fun i _ => hx i
  have he : 0 ≤ E3 N x := by
    rw [← energy_eq N x]
    unfold energy
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hxpos : 0 < X N x 18 20 (19/20) :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) ha) he)
      (necessary_T N x hT bad)
  obtain ⟨n, hn, hnp, hr, J, hj, hg⟩ := witness_of_X_pos hx hxpos
  obtain ⟨a, l, hap, _, hJ, hne, _⟩ := run_spec N n x (mem_Icc.mp hn).1 cut hj
  have hl : 18 ≤ l := by
    have hc : 18 ≤ J.card := hg.1
    rw [hJ] at hc
    have hb : ((range l).image (fun k => a + k*n)).card ≤ (range l).card :=
      card_image_le
    rw [card_range] at hb
    exact hc.trans hb
  refine ⟨n, hn, hnp, hr, a, hap, ?_⟩
  intro k hk
  exact lt_of_le_of_ne (hx _) (hne k (lt_of_lt_of_le hk hl)).symm

end OldroydBConcentration
