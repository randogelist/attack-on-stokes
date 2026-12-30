import CollatzDeltaOne.Single.Prefix.Spine.Paths.Core

/-!
Group the admissible predecessors by their number of odd departures.
At fixed count their affine translations fit in an interval covered by
whole periods of the test function. The final partial period costs at
most one further period.
-/

noncomputable section
namespace CollatzDeltaOne.Single.Prefix.Spine.Paths

open Finset CollatzAP
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace SmoothInternal

theorem scale {t q h : ℕ} (ht : 64*q ≤ t) (hh : 5*h ≤ 3*t) :
    (3 : ℕ)^h * 3^q ≤ 2^t := by
  rw [← pow_add]
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (3 : ℕ)^(h+q))
    (by positivity : 0 ≤ (2 : ℕ)^t) (by decide : (5 : ℕ) ≠ 0)).mp
  calc
    _ = ((3 : ℕ)^5)^(h+q) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (h+q) 5]
    _ ≤ ((2 : ℕ)^8)^(h+q) := Nat.pow_le_pow_left (by decide) _
    _ = (2 : ℕ)^(8*(h+q)) := (pow_mul _ _ _).symm
    _ ≤ (2 : ℕ)^(t*5) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := pow_mul _ _ _

theorem lastCount {t n : ℕ} (hg : Good t n) :
    5 * Inverse.odds t n ≤ 3*t := by
  simpa only [Nat.sub_self, orbit_zero] using hg t (le_refl t)

theorem dropFirst {t n : ℕ} (hg : Good (t+1) n) : Good t (H n) := by
  intro j hj
  have h := hg j (by omega)
  rw [show t+1-j = t-j+1 by omega, orbit_succ_first] at h
  exact h

private theorem affineStep (n : ℕ) :
    2 * H n ≤ 3^(n % 2) * n + 1 := by
  by_cases he : n % 2 = 0
  · rw [H, if_pos he, he, pow_zero, one_mul]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [H, if_neg he, ho, pow_one]
    omega

theorem affineUpper {t n : ℕ} (hg : Good t n) :
    2^t * orbit t n ≤ 3^Inverse.odds t n * n + t*2^t := by
  induction t generalizing n with
  | zero => simp [Inverse.odds]
  | succ t ih =>
    have hg' := dropFirst hg
    have hc : 3^Inverse.odds t (H n) ≤ 2^t := by
      simpa only [pow_zero, mul_one] using
        scale (t := t) (q := 0) (by omega) (lastCount hg')
    have ho : Inverse.odds (t+1) n = Inverse.odds t (H n) + n % 2 := by
      simpa only [orbit_succ, orbit_zero, Inverse.odds, zero_add] using
        Inverse.odds_cut t 1 n
    rw [orbit_succ_first, ho, pow_add (3 : ℕ) (Inverse.odds t (H n)) (n%2),
      pow_succ (2 : ℕ) t]
    calc
      _ = 2 * (2^t * orbit t (H n)) := by ring
      _ ≤ 2 * (3^Inverse.odds t (H n) * H n + t*2^t) :=
        Nat.mul_le_mul_left 2 (ih hg')
      _ = 3^Inverse.odds t (H n) * (2 * H n) + 2 * (t*2^t) := by ring
      _ ≤ 3^Inverse.odds t (H n) * (3^(n%2) * n + 1) + 2 * (t*2^t) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (affineStep n)) (le_refl _)
      _ = 3^Inverse.odds t (H n) * 3^(n%2) * n +
          (3^Inverse.odds t (H n) + 2 * (t*2^t)) := by ring
      _ ≤ 3^Inverse.odds t (H n) * 3^(n%2) * n +
          (2^t + 2 * (t*2^t)) :=
        Nat.add_le_add (le_refl _) (Nat.add_le_add hc (le_refl _))
      _ ≤ 3^Inverse.odds t (H n) * 3^(n%2) * n +
          (2 * 2^t + 2 * (t*2^t)) := by omega
      _ = _ := by ring

private theorem onePeriod {q : ℕ} {f : ℕ → ℝ} (hf : Per q f)
    (a : ℕ) (ha : 0 < a) :
    (∑ i ∈ range (3^q), f (a+i)) = ∑ n ∈ Icc 1 (3^q), f n := by
  suffices h : ∀ b : ℕ, (∑ i ∈ range (3^q), f (b+1+i)) =
      ∑ n ∈ Icc 1 (3^q), f n by
    simpa only [show a-1+1 = a by omega] using h (a-1)
  intro b
  induction b with
  | zero =>
    refine sum_bij (fun i _ => 0+1+i) ?_ ?_ ?_ ?_
    · intro i hi
      have h := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ h
      omega
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact ⟨n-1, mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  | succ b ih =>
    have step : (∑ i ∈ range (3^q), f (b+1+i)) + f (b+1) =
        (∑ i ∈ range (3^q), f (b+1+1+i)) + f (b+1) := by
      calc
        _ = ∑ i ∈ range (3^q+1), f (b+1+i) := by
          rw [sum_range_succ, hf (b+1) (by omega)]
        _ = _ := by
          rw [sum_range_succ']
          have hi (i : ℕ) : b+1+(i+1) = b+1+1+i := by omega
          rw [Nat.add_zero]
          apply congrArg (fun x : ℝ => x + f (b+1))
          exact sum_congr rfl fun i _ => congrArg f (hi i)
    exact (add_right_cancel step).symm.trans ih

private theorem periods {q : ℕ} {f : ℕ → ℝ} (hf : Per q f)
    (a m : ℕ) (ha : 0 < a) :
    (∑ i ∈ range (m * 3^q), f (a+i)) =
      (m : ℝ) * ∑ n ∈ Icc 1 (3^q), f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    have h := onePeriod hf (a + m * 3^q) (by omega)
    simp only [Nat.add_assoc] at h
    rw [h]

private theorem periodCover {q : ℕ} {f : ℕ → ℝ} (hf : Per q f)
    (hn : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (s : Finset ℕ) (a m : ℕ) (ha : 0 < a)
    (hs : ∀ n ∈ s, a ≤ n ∧ n < a + m * 3^q) :
    (∑ n ∈ s, f n) ≤ (m : ℝ) * ∑ n ∈ Icc 1 (3^q), f n := by
  calc
    _ ≤ ∑ n ∈ Ico a (a + m * 3^q), f n :=
      sum_le_sum_of_subset_of_nonneg
        (by intro n h; exact mem_Ico.mpr (hs n h))
        (fun n h _ => hn n (lt_of_lt_of_le ha (mem_Ico.mp h).1))
    _ = ∑ i ∈ range (m * 3^q), f (a+i) := by
      symm
      refine sum_bij (fun i _ => a+i) ?_ ?_ ?_ ?_
      · intro i hi
        have h := mem_range.mp hi
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i _ j _ h
        omega
      · intro n h
        obtain ⟨hl,hu⟩ := mem_Ico.mp h
        exact ⟨n-a, mem_range.mpr (by omega), by omega⟩
      · intro i _
        rfl
    _ = _ := periods hf a m ha

private theorem sliceScale {m t h q : ℕ}
    (hb : m * (3^h * 3^q) ≤ (t+1) * 2^t) :
    (3 : ℝ)^h / 2^t * (m : ℝ) ≤ ((t : ℝ)+1) / 3^q := by
  have h' : (m : ℝ) * ((3 : ℝ)^h * 3^q) ≤ ((t : ℝ)+1) * 2^t := by
    exact_mod_cast hb
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (m : ℝ) * ((3 : ℝ)^h * 3^q) := by rw [mul_comm ((3:ℝ)^h) (m:ℝ), mul_assoc]
    _ ≤ _ := h'

theorem sliceBound {t q : ℕ} (ht : 64*q ≤ t)
    {f : ℕ → ℝ} (hf : Per q f) (hn : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (y h : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ orbit t n = y ∧ Good t n ∧ Inverse.odds t n = h) :
    (∑ n ∈ s, Inverse.factor t n * f n) ≤ ((t : ℝ)+1) * avg q f := by
  have hsum : 0 ≤ ∑ n ∈ Icc 1 (3^q), f n :=
    sum_nonneg (fun n hn' => hn n (mem_Icc.mp hn').1)
  by_cases hne : s.Nonempty
  · let a := s.min' hne
    have ha : a ∈ s := s.min'_mem hne
    obtain ⟨ha0, hay, hag, hah⟩ := hs a ha
    have hcount := lastCount hag
    rw [hah] at hcount
    let d := 3^h * 3^q
    have hd : 0 < d := by unfold d; positivity
    let m := t * 2^t / d + 1
    have htop : t * 2^t < m * d :=
      (Nat.div_lt_iff_lt_mul hd).mp (by unfold m; omega)
    have hsize : m * d ≤ (t+1) * 2^t := by
      unfold m
      rw [Nat.add_mul, one_mul, Nat.add_mul, one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (scale ht hcount)
    have hcover : ∀ n ∈ s, a ≤ n ∧ n < a + m * 3^q := by
      intro n hn'
      refine ⟨s.min'_le n hn', ?_⟩
      obtain ⟨_, hny, _, hnh⟩ := hs n hn'
      have hleft := Inverse.affine_le t n
      have hright := affineUpper hag
      rw [hny, hnh] at hleft
      rw [hay, hah] at hright
      by_contra hlo
      have hh := Nat.mul_le_mul_left (3^h) (le_of_not_gt hlo)
      rw [Nat.mul_add, show 3^h * (m * 3^q) = m*d from Nat.mul_left_comm _ _ _] at hh
      omega
    calc
      _ = (3 : ℝ)^h / 2^t * ∑ n ∈ s, f n := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro n hn'
        rw [Inverse.factor, (hs n hn').2.2.2]
      _ ≤ (3 : ℝ)^h / 2^t * ((m : ℝ) * ∑ n ∈ Icc 1 (3^q), f n) :=
        mul_le_mul_of_nonneg_left (periodCover hf hn s a m ha0 hcover) (by positivity)
      _ = ((3 : ℝ)^h / 2^t * (m : ℝ)) * ∑ n ∈ Icc 1 (3^q), f n :=
        (mul_assoc _ _ _).symm
      _ ≤ (((t : ℝ)+1) / 3^q) * ∑ n ∈ Icc 1 (3^q), f n :=
        mul_le_mul_of_nonneg_right
          (sliceScale (h := h) (q := q) (m := m) (t := t) hsize) hsum
      _ = _ := by rw [avg, div_mul_eq_mul_div, mul_div_assoc]
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [he, sum_empty]
    unfold avg
    exact mul_nonneg (by positivity) (div_nonneg hsum (by positivity))

theorem splitByCount (t : ℕ) (s : Finset ℕ) (f : ℕ → ℝ)
    (hc : ∀ n ∈ s, Inverse.odds t n ∈ range (t+1)) :
    (∑ n ∈ s, Inverse.factor t n * f n) =
      ∑ h ∈ range (t+1),
        ∑ n ∈ s.filter (fun n => Inverse.odds t n = h), Inverse.factor t n * f n := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro n hn
  simp [hc n hn]

end SmoothInternal

/-- Smoothing a nonnegative periodic test on the positive, prefix-good fiber. -/
theorem smooth {t q : ℕ} (ht : 64*q ≤ t) (f : ℕ → ℝ) (hf : Per q f)
    (hn : ∀ n : ℕ, 0 < n → 0 ≤ f n) (y : ℕ) :
    K t f y ≤ ((t : ℝ)+1)^2 * avg q f := by
  let s := (fiber t y).filter (Good t)
  have spec (n : ℕ) (h : n ∈ s) : 0 < n ∧ orbit t n = y ∧ Good t n := by
    obtain ⟨hmem,hg⟩ := mem_filter.mp h
    exact ⟨(mem_fiber.mp hmem).1, fiber_eq hmem, hg⟩
  have hcount (n : ℕ) (h : n ∈ s) : Inverse.odds t n ∈ range (t+1) := by
    have hh := SmoothInternal.lastCount (spec n h).2.2
    exact mem_range.mpr (by omega)
  calc
    K t f y = ∑ h ∈ range (t+1),
        ∑ n ∈ s.filter (fun n => Inverse.odds t n = h), Inverse.factor t n * f n :=
      SmoothInternal.splitByCount t s f hcount
    _ ≤ ∑ _h ∈ range (t+1), ((t : ℝ)+1) * avg q f := by
      apply sum_le_sum
      intro h _
      apply SmoothInternal.sliceBound ht hf hn y h
      intro n hn'
      obtain ⟨hs, he⟩ := mem_filter.mp hn'
      obtain ⟨hn0, hny, hg⟩ := spec n hs
      exact ⟨hn0, hny, hg, he⟩
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [sq, mul_assoc]

end CollatzDeltaOne.Single.Prefix.Spine.Paths
end
