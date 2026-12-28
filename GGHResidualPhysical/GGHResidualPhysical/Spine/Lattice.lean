import GGHResidualCH.main

/-!
# Unit-period lattice estimates for GGH_RESIDUAL_PHYSICAL

The amplitudes below are scalar majorants for vector Fourier coefficients.
The estimates are uniform in both the finite input support and output cutoff.
In particular, no Sobolev multiplication inequality is an input.
-/

noncomputable section
namespace GGHResidualPhysical.Lattice

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Mode (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

def freq (k : Mode d) (i : Fin d) : ℝ := 2 * Real.pi * (k i : ℝ)
def q (k : Mode d) : ℝ := Real.sqrt (∑ i, freq k i ^ 2)
def lam (k : Mode d) : ℝ := Real.sqrt (1 + q k ^ 2)

theorem q_nonneg (k : Mode d) : 0 ≤ q k := Real.sqrt_nonneg _
theorem lam_pos (k : Mode d) : 0 < lam k := by unfold lam; positivity
theorem q_sq (k : Mode d) : q k ^ 2 = ∑ i, freq k i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem lam_sq (k : Mode d) : lam k ^ 2 = 1 + q k ^ 2 :=
  Real.sq_sqrt (by positivity)
theorem one_le_lam (k : Mode d) : 1 ≤ lam k := by
  apply (sq_le_sq₀ zero_le_one (lam_pos k).le).mp
  linarith only [lam_sq k, sq_nonneg (q k)]
theorem q_le_lam (k : Mode d) : q k ≤ lam k := by
  apply (sq_le_sq₀ (q_nonneg k) (lam_pos k).le).mp
  linarith only [lam_sq k]

theorem coord_bound (k : Mode d) (i : Fin d) : 2 * |(k i : ℝ)| ≤ q k := by
  have ht : freq k i ^ 2 ≤ q k ^ 2 := by
    rw [q_sq]
    exact single_le_sum (f := fun j => freq k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hc : |freq k i| ≤ q k := by
    apply (sq_le_sq₀ (abs_nonneg _) (q_nonneg k)).mp
    rwa [sq_abs]
  unfold freq at hc
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hc
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _)) hc

theorem one_lt_q {k : Mode d} (hk : k ≠ 0) : 1 < q k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have h : (1 : ℤ) ≤ |k i| := by
    rcases lt_or_gt_of_ne hi with hn | hp
    · rw [abs_of_neg hn]
      omega
    · rw [abs_of_pos hp]
      omega
  have h' : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast h
  linarith [coord_bound k i]

theorem stokes_coercive {k : Mode d} (hk : k ≠ 0) : lam k ^ 2 / 2 ≤ q k ^ 2 := by
  linarith only [lam_sq k, one_le_pow₀ (one_lt_q hk).le (n := 2)]

theorem lam_add (l j : Mode d) (hl : q l ≤ q j) : lam (l+j) ≤ 2 * lam j := by
  have hq : q (l+j) ^ 2 ≤ 2 * (q l ^ 2 + q j ^ 2) := by
    rw [q_sq, q_sq, q_sq, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have he : freq (l+j) i = freq l i + freq j i := by
      simp only [freq, Pi.add_apply, Int.cast_add, mul_add]
    rw [he]
    nlinarith only [sq_nonneg (freq l i - freq j i)]
  have hs := pow_le_pow_left₀ (q_nonneg l) hl 2
  apply (sq_le_sq₀ (lam_pos (l+j)).le
    (mul_pos (show (0 : ℝ) < 2 by norm_num) (lam_pos j)).le).mp
  nlinarith only [hq, hs, lam_sq (l+j), lam_sq j]

/-- A ball in the frequency lattice lies in an integer cube. -/
theorem card_ball (S : Finset (Mode d)) {R : ℝ} (hR : 1 ≤ R)
    (hS : ∀ k ∈ S, q k ≤ R) : (S.card : ℝ) ≤ (3 * R) ^ d := by
  let I := Finset.Icc (-⌊R⌋ : ℤ) ⌊R⌋
  have hi : ∀ k ∈ S, ∀ i, k i ∈ I := by
    intro k hk i
    have hu : |(k i : ℝ)| ≤ R := by
      linarith [coord_bound k i, abs_nonneg (k i : ℝ), hS k hk]
    have hu' := abs_le.mp hu
    apply Finset.mem_Icc.mpr
    constructor
    · have h : -k i ≤ ⌊R⌋ := by
        rw [Int.le_floor, Int.cast_neg]
        linarith [hu'.1]
      omega
    · exact Int.le_floor.mpr hu'.2
  let embed : ↥S → (Fin d → ↥I) := fun k i => ⟨k.val i, hi _ k.property i⟩
  have hinj : Function.Injective embed := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  have hc := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
  have hf : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr (by linarith)
  have he : (I.card : ℤ) = ⌊R⌋ + 1 - (-⌊R⌋) :=
    Int.card_Icc_of_le (-⌊R⌋) ⌊R⌋ (by omega)
  have he' := congrArg (fun z : ℤ => (z : ℝ)) he
  push_cast at he'
  have hu : (I.card : ℝ) ≤ 3 * R := by linarith [Int.floor_le R]
  exact le_trans (show (S.card : ℝ) ≤ (I.card : ℝ)^d by exact_mod_cast hc)
    (pow_le_pow_left₀ (by positivity) hu d)

/-- One shell. The radius can be below one if the shell is empty. -/
private theorem shell (S : Finset (Mode d)) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hS : ∀ k ∈ S, k ≠ 0 ∧ r ≤ q k ∧ q k ≤ 2*r) :
    (∑ k ∈ S, 1 / q k ^ n) ≤ (6*r)^d / r^n := by
  rcases S.eq_empty_or_nonempty with h | ⟨k, hk⟩
  · rw [h, sum_empty]
    positivity
  have hu : 1 ≤ 2*r := (one_lt_q (hS k hk).1).le.trans (hS k hk).2.2
  have hc := card_ball S hu (fun x hx => (hS x hx).2.2)
  calc
    _ ≤ ∑ _k ∈ S, 1 / r^n := sum_le_sum fun x hx =>
      one_div_le_one_div_of_le (pow_pos hr _) (pow_le_pow_left₀ hr.le (hS x hx).2.1 _)
    _ = (S.card : ℝ) / r^n := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ (6*r)^d / r^n := by
      rw [show 6*r = 3*(2*r) by ring]
      exact div_le_div_of_nonneg_right hc (by positivity)

/-- The interior sum in (18), with the geometric series proved by induction. -/
theorem inner_sum (hd : 1 ≤ d) (S : Finset (Mode d)) {R : ℝ} (hR : 0 < R)
    (hS : ∀ k ∈ S, k ≠ 0 ∧ q k ≤ R) :
    (∑ k ∈ S, 1 / q k ^ (d-1)) ≤ 6^d * R := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (show (1 : ℝ) < 2 by norm_num)
  induction N generalizing R S with
  | zero =>
    rw [pow_zero] at hN
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk =>
      ((one_lt_q (hS k hk).1).trans_le (hS k hk).2).not_ge hN.le
    rw [he, sum_empty]
    positivity
  | succ N ih =>
    rw [pow_succ] at hN
    let P := fun k : Mode d => q k ≤ R/2
    have hhalf : 0 < R/2 := by positivity
    have hlo := ih (S := S.filter P) (R := R/2) hhalf (fun k hk =>
      ⟨(hS k (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩) (by linarith)
    have hhi := shell (S.filter fun k => ¬ P k) (d-1) hhalf (by
      intro k hk
      obtain ⟨hk, hq⟩ := mem_filter.mp hk
      exact ⟨(hS k hk).1, le_of_not_ge hq, by linarith [(hS k hk).2]⟩)
    have he : (6*(R/2))^d / (R/2)^(d-1) = 6^d * (R/2) := by
      rw [mul_pow, div_eq_iff (by positivity), mul_assoc,
        ← pow_succ' (R/2) (d-1), Nat.sub_add_cancel hd]
    rw [he] at hhi
    rw [← sum_filter_add_sum_filter_not S P]
    exact (add_le_add hlo hhi).trans_eq (by ring)

/-- Exterior sum. Bounding the dyadic ratio by one half works for every m ≥ 1. -/
theorem outer_sum {m : ℕ} (hm : 1 ≤ m) (S : Finset (Mode d)) {R : ℝ} (hR : 1 ≤ R)
    (hS : ∀ k ∈ S, R < q k) :
    (∑ k ∈ S, 1 / q k ^ (d+m)) ≤ 2 * 6^d / R^m := by
  have hR' : 0 < R := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ S, q k < 2^N * R := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨0, by simp [he]⟩
    obtain ⟨k, _, hk⟩ := S.exists_max_image q hne
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q k / R) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨N, fun l hl => (hk l hl).trans_lt ((div_lt_iff₀ hR').mp hN)⟩
  induction N generalizing R S with
  | zero =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro k hk
      have hh := hN k hk
      rw [pow_zero, one_mul] at hh
      exact (hS k hk).not_ge hh.le)
    rw [he, sum_empty]
    positivity
  | succ N ih =>
    let P := fun k : Mode d => 2*R < q k
    have h2 : 1 ≤ 2*R := by linarith
    have hlo := shell (S.filter fun k => ¬ P k) (d+m) hR' (by
      intro k hk
      obtain ⟨hk, hq⟩ := mem_filter.mp hk
      refine ⟨?_, (hS k hk).le, le_of_not_gt hq⟩
      intro he
      have hh := hS k hk
      rw [he] at hh
      simp [q, freq] at hh
      linarith)
    have he : (6*R)^d / R^(d+m) = 6^d / R^m := by
      rw [mul_pow, pow_add]
      field_simp
    rw [he] at hlo
    have hhi := ih (S := S.filter P) (R := 2*R) h2 (fun k hk => (mem_filter.mp hk).2)
      (by positivity) (by
        intro k hk
        have hh := hN k (mem_filter.mp hk).1
        rwa [pow_succ, mul_assoc] at hh)
    have hm' : (2 : ℝ) ≤ 2^m := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hm
    have ht : 2 * (6:ℝ)^d / (2*R)^m ≤ 6^d / R^m := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_right hm' (show (0 : ℝ) ≤ 6^d * R^m by positivity)]
    rw [← sum_filter_add_sum_filter_not S P]
    exact (add_le_add (hhi.trans ht) hlo).trans_eq (by ring)

/-- Sobolev and critical weights are squared weights. -/
def sob (m : ℕ) (k : Mode d) : ℝ := lam k ^ (2*m)
def half (m : ℕ) (k : Mode d) : ℝ := lam k ^ (2*m+1)
def crit (k : Mode d) : ℝ := q k ^ (d-1)
def energy (S : Finset (Mode d)) (A u : Mode d → ℝ) : ℝ := ∑ k ∈ S, A k * u k ^ 2

theorem sob_pos (m : ℕ) (k : Mode d) : 0 < sob m k := pow_pos (lam_pos k) _
theorem half_pos (m : ℕ) (k : Mode d) : 0 < half m k := pow_pos (lam_pos k) _
theorem crit_pos {k : Mode d} (hk : k ≠ 0) : 0 < crit k :=
  pow_pos (zero_lt_one.trans (one_lt_q hk)) _

theorem energy_crit_le {m : ℕ} (hm : d-1 ≤ 2*m) (S : Finset (Mode d))
    (u : Mode d → ℝ) : energy S crit u ≤ energy S (sob m) u := by
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (q_nonneg k) (q_le_lam k) _).trans
    (pow_le_pow_right₀ (one_le_lam k) hm)

theorem interpolate (m : ℕ) (S : Finset (Mode d)) (u : Mode d → ℝ) :
    energy S (half m) u ≤ Real.sqrt (energy S (sob m) u) *
      Real.sqrt (energy S (sob (m+1)) u) := by
  have ha : ∀ k ∈ S, 0 ≤ sob m k * u k ^ 2 :=
    fun k _ => mul_nonneg (sob_pos m k).le (sq_nonneg _)
  have hb : ∀ k ∈ S, 0 ≤ sob (m+1) k * u k ^ 2 :=
    fun k _ => mul_nonneg (sob_pos (m+1) k).le (sq_nonneg _)
  have hs : energy S (half m) u ^ 2 ≤ energy S (sob m) u * energy S (sob (m+1)) u := by
    unfold energy
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S ha hb ?_
    intro k _
    unfold half sob
    rw [show 2*(m+1) = 2*m+1+1 by omega, pow_succ (lam k) (2*m+1), pow_succ (lam k) (2*m)]
    exact le_of_eq (by ring)
  unfold energy
  rw [← Real.sqrt_mul (sum_nonneg ha)]
  exact Real.le_sqrt_of_sq_le hs

def row (S : Finset (Mode d)) (k : Mode d) : Finset (Mode d) :=
  S.filter fun l => k-l ∈ S

def low (S : Finset (Mode d)) (k : Mode d) : Finset (Mode d) :=
  (row S k).filter fun l => q l ≤ q (k-l)

theorem low_spec {S : Finset (Mode d)} {k l : Mode d} (h : l ∈ low S k) :
    l ∈ S ∧ k-l ∈ S ∧ q l ≤ q (k-l) := by
  obtain ⟨hl, hh⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2, hh⟩

theorem low_lam {S : Finset (Mode d)} {k l : Mode d} (h : l ∈ low S k) :
    lam k ≤ 2 * lam (k-l) := by
  have ht := lam_add l (k-l) (low_spec h).2.2
  rwa [show l + (k-l) = k by abel] at ht

def kernel (m : ℕ) (A B : Mode d → ℝ) (k l : Mode d) : ℝ :=
  sob m k / (A l * B (k-l))

def subD (d m : ℕ) : ℝ := 2^(2*m) * (2 * 6^d)
def critD (d m : ℕ) : ℝ := (2^(2*m+1) + 2) * 6^d

/-- The subcritical kernel is summable as soon as 2m > d. -/
theorem sub_kernel {m : ℕ} (hm : d < 2*m) (S : Finset (Mode d)) (h0 : 0 ∉ S)
    (k : Mode d) : (∑ l ∈ low S k, kernel m (sob m) (sob m) k l) ≤ subD d m := by
  have hl : ∀ l ∈ low S k, 1 < q l := fun l h =>
    one_lt_q (fun he => h0 (he ▸ (low_spec h).1))
  have hs := outer_sum (m := 2*m-d) (by omega) (low S k) le_rfl hl
  rw [Nat.add_sub_of_le hm.le, one_pow, div_one] at hs
  calc
    _ ≤ ∑ l ∈ low S k, 2^(2*m) * (1 / q l ^ (2*m)) := by
      refine sum_le_sum fun l h => ?_
      have ht := pow_le_pow_left₀ (lam_pos k).le (low_lam h) (2*m)
      rw [mul_pow] at ht
      have hq := pow_le_pow_left₀ (q_nonneg l) (q_le_lam l) (2*m)
      have hq' := zero_lt_one.trans (hl l h)
      have hp := lam_pos l
      have hp' := lam_pos (k-l)
      unfold kernel sob
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
        (by rw [mul_right_comm, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by positivity))
              (by positivity))
    _ ≤ subD d m := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The near and far regions in (18). Large frequencies with a small sum are
covered by the far region independently of the size of the output. -/
theorem crit_kernel {m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (S : Finset (Mode d)) (h0 : 0 ∉ S) (k : Mode d) :
    (∑ l ∈ low S k, kernel m crit (half m) k l) ≤ critD d m := by
  let P := fun l : Mode d => q l ≤ lam k
  let U := (low S k).filter P
  let V := (low S k).filter fun l => ¬ P l
  have hn : ∀ l ∈ low S k, l ≠ 0 := fun l h he => h0 (he ▸ (low_spec h).1)
  have hk := lam_pos k
  have hu : (∑ l ∈ U, kernel m crit (half m) k l) ≤ 2^(2*m+1) * 6^d := by
    have hh := inner_sum hd U hk (fun l h => ⟨hn _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩)
    calc
      _ ≤ ∑ l ∈ U, (2^(2*m+1) / lam k) * (1 / q l ^ (d-1)) := by
        refine sum_le_sum fun l h => ?_
        have hl : l ∈ low S k := (mem_filter.mp h).1
        have hq := zero_lt_one.trans (one_lt_q (hn l hl))
        have hj := lam_pos (k-l)
        have ht := pow_le_pow_left₀ hk.le (low_lam hl) (2*m+1)
        rw [mul_pow, pow_succ (lam k)] at ht
        unfold kernel sob crit half
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right ht (pow_pos hq (d-1)).le]
      _ ≤ 2^(2*m+1) / lam k * (6^d * lam k) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp
  have hv : (∑ l ∈ V, kernel m crit (half m) k l) ≤ 2 * 6^d := by
    have hh := outer_sum (m := 2*m) (by omega) V (one_le_lam k)
      (fun l h => lt_of_not_ge (mem_filter.mp h).2)
    calc
      _ ≤ ∑ l ∈ V, lam k ^ (2*m) * (1 / q l ^ (d+2*m)) := by
        refine sum_le_sum fun l h => ?_
        have hl : l ∈ low S k := (mem_filter.mp h).1
        have hq := zero_lt_one.trans (one_lt_q (hn l hl))
        have hj := (low_spec hl).2.2.trans (q_le_lam (k-l))
        have ht : q l ^ (d+2*m) ≤ q l ^ (d-1) * lam (k-l) ^ (2*m+1) := by
          rw [show d+2*m = d-1+(2*m+1) by omega, pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hj _) (by positivity)
        unfold kernel sob crit half
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht
      _ ≤ lam k ^ (2*m) * (2 * 6^d / lam k ^ (2*m)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp
  rw [← sum_filter_add_sum_filter_not (low S k) P]
  exact (add_le_add hu hv).trans_eq (by unfold critD; ring)

/-- The transformation (k,l) ↦ (l,k−l) is injective, including across rows. -/
theorem sum_pairs (S T : Finset (Mode d)) (F G : Mode d → ℝ)
    (hF : ∀ l ∈ S, 0 ≤ F l) (hG : ∀ j ∈ S, 0 ≤ G j) :
    (∑ k ∈ T, ∑ l ∈ low S k, F l * G (k-l)) ≤ (∑ l ∈ S, F l) * ∑ j ∈ S, G j := by
  let pair : (Σ _ : Mode d, Mode d) → Mode d × Mode d := fun p => (p.2, p.1-p.2)
  let a := T.sigma (fun k => low S k)
  have he : Set.InjOn pair ↑a := by
    rintro ⟨k, l⟩ _ ⟨k', l'⟩ _ hs
    have hl : l = l' := congrArg Prod.fst hs
    subst l'
    have hk : k - l = k' - l := congrArg Prod.snd hs
    have : k = k' := by simpa using congrArg (fun x => x+l) hk
    subst k'
    rfl
  have hc : a.image pair ⊆ S ×ˢ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have h := low_spec (mem_sigma.mp hp).2
    exact mem_product.mpr ⟨h.1, h.2.1⟩
  calc
    _ = ∑ x ∈ a.image pair, F x.1 * G x.2 := by
      rw [sum_image he]
      exact sum_sigma' T (fun k => low S k) (fun k l => F l * G (k-l))
    _ ≤ ∑ x ∈ S ×ˢ S, F x.1 * G x.2 := by
      exact sum_le_sum_of_subset_of_nonneg hc fun p hp _ =>
        mul_nonneg (hF _ (mem_product.mp hp).1) (hG _ (mem_product.mp hp).2)
    _ = _ := by rw [sum_product, sum_mul]; simp_rw [mul_sum]

def part (S : Finset (Mode d)) (u v : Mode d → ℝ) (k : Mode d) : ℝ :=
  ∑ l ∈ low S k, u l * v (k-l)

def convolution (S : Finset (Mode d)) (u v : Mode d → ℝ) (k : Mode d) : ℝ :=
  ∑ l ∈ row S k, u l * v (k-l)

theorem part_bound (m : ℕ) (S T : Finset (Mode d)) (A B u v : Mode d → ℝ)
    (hA : ∀ k ∈ S, 0 < A k) (hB : ∀ k ∈ S, 0 < B k)
    {D : ℝ} (hD : 0 ≤ D) (hs : ∀ k, (∑ l ∈ low S k, kernel m A B k l) ≤ D) :
    energy T (sob m) (part S u v) ≤ D * (energy S A u * energy S B v) := by
  let F := fun l => A l * u l ^ 2
  let G := fun j => B j * v j ^ 2
  have hF : ∀ l ∈ S, 0 ≤ F l := fun l hl => mul_nonneg (hA l hl).le (sq_nonneg _)
  have hG : ∀ j ∈ S, 0 ≤ G j := fun j hj => mul_nonneg (hB j hj).le (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_pairs S T F G hF hG) hD)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hFG : ∀ l ∈ low S k, 0 ≤ F l * G (k-l) := fun l h =>
    mul_nonneg (hF l (low_spec h).1) (hG _ (low_spec h).2.1)
  have hker : ∀ l ∈ low S k, 0 ≤ kernel m A B k l := fun l h =>
    div_nonneg (sob_pos m k).le (mul_pos (hA _ (low_spec h).1) (hB _ (low_spec h).2.1)).le
  have ht : ∀ l ∈ low S k, (lam k ^ m * (u l * v (k-l))) ^ 2 ≤
      kernel m A B k l * (F l * G (k-l)) := by
    intro l hl
    have ha := hA _ (low_spec hl).1
    have hb := hB _ (low_spec hl).2.1
    unfold kernel sob F G
    rw [Nat.mul_comm 2 m, pow_mul]
    exact le_of_eq (by field_simp <;> ring)
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul _ hker hFG ht
  rw [← mul_sum, mul_pow, ← pow_mul, Nat.mul_comm m 2] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (hs k) (sum_nonneg hFG))

/-- The two low sectors cover the full convolution. Ties are harmless. -/
theorem conv_sq (S : Finset (Mode d)) (u v : Mode d → ℝ)
    (hu : ∀ l ∈ S, 0 ≤ u l) (hv : ∀ l ∈ S, 0 ≤ v l) (k : Mode d) :
    convolution S u v k ^ 2 ≤ 2 * (part S u v k ^ 2 + part S v u k ^ 2) := by
  let H := (row S k).filter (fun l => ¬ q l ≤ q (k-l))
  have hi : Set.InjOn (fun l => k-l) ↑H := by
    intro a _ b _ he
    change k-a = k-b at he
    simpa using congrArg (fun x => k-x) he
  have hh : H.image (fun l => k-l) ⊆ low S k := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    obtain ⟨hr, hq⟩ := mem_filter.mp hl
    obtain ⟨hl, hj⟩ := mem_filter.mp hr
    apply mem_filter.mpr
    rw [sub_sub_cancel]
    exact ⟨mem_filter.mpr ⟨hj, by simpa using hl⟩, le_of_not_ge hq⟩
  have hsum : (∑ l ∈ H, u l * v (k-l)) ≤ part S v u k := by
    calc
      _ = ∑ j ∈ H.image (fun l => k-l), v j * u (k-j) := by
        rw [sum_image hi]
        simp only [sub_sub_cancel, mul_comm]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hh fun j hj _ =>
        mul_nonneg (hv _ (low_spec hj).1) (hu _ (low_spec hj).2.1)
  have hc : convolution S u v k ≤ part S u v k + part S v u k := by
    unfold convolution
    rw [← sum_filter_add_sum_filter_not (row S k) (fun l => q l ≤ q (k-l))]
    exact add_le_add le_rfl hsum
  have hn : 0 ≤ convolution S u v k := sum_nonneg fun l hl =>
    mul_nonneg (hu _ (mem_filter.mp hl).1) (hv _ (mem_filter.mp hl).2)
  exact (pow_le_pow_left₀ hn hc 2).trans (by
    nlinarith only [sq_nonneg (part S u v k - part S v u k)])

private theorem conv_energy (m : ℕ) (S T : Finset (Mode d)) (u v : Mode d → ℝ)
    (hu : ∀ l ∈ S, 0 ≤ u l) (hv : ∀ l ∈ S, 0 ≤ v l) :
    energy T (sob m) (convolution S u v) ≤
      2 * (energy T (sob m) (part S u v) + energy T (sob m) (part S v u)) := by
  unfold energy
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_left (conv_sq S u v hu hv k) (sob_pos m k).le).trans_eq (by ring)

/-- BX02. Finite Sobolev convolution, with K² = 4·subD. -/
theorem bx02_conv {m : ℕ} (hm : d < 2*m) (S T : Finset (Mode d)) (h0 : 0 ∉ S)
    (u v : Mode d → ℝ) (hu : ∀ l ∈ S, 0 ≤ u l) (hv : ∀ l ∈ S, 0 ≤ v l) :
    energy T (sob m) (convolution S u v) ≤
      4 * subD d m * energy S (sob m) u * energy S (sob m) v := by
  have h := fun a b => part_bound m S T (sob m) (sob m) a b (fun k _ => sob_pos m k)
    (fun k _ => sob_pos m k) (show 0 ≤ subD d m by unfold subD; positivity)
    (sub_kernel hm S h0)
  exact (conv_energy m S T u v hu hv).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (h u v) (h v u)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

/-- BX12. Finite critical convolution, with L² = 4·critD. -/
theorem bx12_conv {m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (S T : Finset (Mode d)) (h0 : 0 ∉ S)
    (u : Mode d → ℝ) (hu : ∀ l ∈ S, 0 ≤ u l) :
    energy T (sob m) (convolution S u u) ≤ 4 * critD d m * energy S crit u *
      Real.sqrt (energy S (sob m) u) * Real.sqrt (energy S (sob (m+1)) u) := by
  have hd' : 0 ≤ critD d m := by unfold critD; positivity
  have hc : ∀ k ∈ S, 0 < crit k := fun k h => crit_pos (fun he => h0 (he ▸ h))
  have hh := part_bound m S T crit (half m) u u hc (fun k _ => half_pos m k) hd'
    (crit_kernel hd hm S h0)
  have hE : 0 ≤ energy S crit u := sum_nonneg fun k hk =>
    mul_nonneg (hc k hk).le (sq_nonneg _)
  have ht := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (interpolate m S u) hE) hd')
  exact (conv_energy m S T u u hu hu).trans
    ((mul_le_mul_of_nonneg_left (add_le_add ht ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- BX12. In the paired estimate Y is the squared lower norm and H the
higher norm. This form covers Y = 0 without division. -/
theorem critical_absorb {ν L χ Y H B d : ℝ} (hν : 0 < ν) (hL : 0 ≤ L)
    (hχ : 0 ≤ χ) (hY : 0 ≤ Y) (hH : 0 ≤ H)
    (hB : B ^ 2 ≤ L ^ 2 * χ ^ 2 * Real.sqrt Y * H)
    (h : d/2 + ν/2 * H^2 ≤ B * H) :
    ν^3 * (d + ν/2 * H^2) ≤ (27/2) * L^4 * χ^4 * Y := by
  let x := L * χ * Real.sqrt (Real.sqrt Y)
  let b := Real.sqrt H
  have hb : b ^ 2 = H := Real.sq_sqrt hH
  have hx : x ^ 2 = L ^ 2 * χ ^ 2 * Real.sqrt Y := by
    unfold x
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have he : B ≤ x * b := by
    have hn : 0 ≤ x * b := by unfold x b; positivity
    have hs : B^2 ≤ (x*b)^2 := by rwa [mul_pow, hx, hb]
    rcases le_total B 0 with hneg | hpos
    · exact hneg.trans hn
    · exact (sq_le_sq₀ hpos hn).mp hs
  have hb' : b ^ 4 = H ^ 2 := by rw [← hb]; ring
  have hp : d/2 + ν/2 * b^4 ≤ x * b^3 := by
    rw [hb']
    exact h.trans ((mul_le_mul_of_nonneg_right he hH).trans_eq (by rw [← hb]; ring))
  have ht := GGHResidualCH.Window.quartic_absorb hν hp
  have hx' : x^4 = L^4 * χ^4 * Y := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, hx, mul_pow, mul_pow, Real.sq_sqrt hY]
    ring
  rw [hb', hx'] at ht
  exact ht.trans_eq (by ring)

/-! ## Countable Fourier modes and the projected divergence -/

open Filter
open scoped Topology

abbrev Coeff (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Series (d : ℕ) := Mode d → Coeff d

def wave (k : Mode d) : Coeff d := WithLp.toLp 2 (fun i => (freq k i : ℂ))
def plane (k : Mode d) : Submodule ℂ (Coeff d) := (Submodule.span ℂ {wave k}).orthogonal

theorem norm_wave (k : Mode d) : ‖wave k‖ = q k := by
  have he : ‖wave k‖ ^ 2 = q k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, q_sq]
    refine sum_congr rfl fun i _ => ?_
    change ‖(freq k i : ℂ)‖ ^ 2 = freq k i ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (q_nonneg k)).mp he

/-- The factor i κₖ·uₗ multiplies the vector v_{k−l}. -/
def fourierTerm (u v : Series d) (k l : Mode d) : Coeff d :=
  (Complex.I * inner ℂ (wave k) (u l)) • v (k-l)

def B (u v : Series d) (k : Mode d) : Coeff d :=
  if k = 0 then 0 else (plane k).starProjection (∑' l, fourierTerm u v k l)

theorem B_zero (u v : Series d) : B u v 0 = 0 := if_pos rfl

theorem B_mem (u v : Series d) (k : Mode d) : B u v k ∈ plane k := by
  unfold B
  split
  · exact (plane k).zero_mem
  · exact (plane k).starProjection_apply_mem _

def amp (u : Series d) (k : Mode d) : ℝ := ‖u k‖

theorem term_le (u v : Series d) (k l : Mode d) :
    ‖fourierTerm u v k l‖ ≤ q k * (amp u l * amp v (k-l)) := by
  rw [fourierTerm, norm_smul, norm_mul, Complex.norm_I, one_mul, ← mul_assoc, ← norm_wave]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_nonneg _)

/-- Finite-energy assertion with an upper bound on the actual countable sum.
The summability clause rules out vacuous use of a divergent real tsum. -/
def Bound (A : Mode d → ℝ) (u : Series d) (E : ℝ) : Prop :=
  Summable (fun k => A k * ‖u k‖ ^ 2) ∧ (∑' k, A k * ‖u k‖ ^ 2) ≤ E

theorem Bound.finite {A : Mode d → ℝ} {u : Series d} {E : ℝ} (h : Bound A u E)
    (hA : ∀ k, 0 ≤ A k) (S : Finset (Mode d)) : energy S A (amp u) ≤ E :=
  (h.1.sum_le_tsum S (fun k _ => mul_nonneg (hA k) (sq_nonneg _))).trans h.2

private def cover (S T : Finset (Mode d)) : Finset (Mode d) :=
  (S ∪ T.biUnion (fun k => S.image (fun l => k-l))).erase 0

/-- For any finite output set T and any partial input sum S, take one common
finite support containing both arguments of all nonzero terms. -/
private theorem partial_bound {u v : Series d} (hu : u 0 = 0) (hv : v 0 = 0)
    (S T : Finset (Mode d)) {k : Mode d} (hk : k ∈ T) :
    (∑ l ∈ S, ‖fourierTerm u v k l‖) ≤ q k * convolution (cover S T) (amp u) (amp v) k := by
  let R := row (cover S T) k
  have hzero : ∀ l ∈ S, l ∉ S.filter (· ∈ R) → ‖fourierTerm u v k l‖ = 0 := by
    intro l hl hn
    by_cases h : l = 0
    · simp [fourierTerm, h, hu]
    by_cases h' : k-l = 0
    · simp [fourierTerm, h', hv]
    exfalso
    apply hn
    refine mem_filter.mpr ⟨hl, mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact mem_erase.mpr ⟨h, mem_union.mpr (Or.inl hl)⟩
    · exact mem_erase.mpr ⟨h', mem_union.mpr (Or.inr
        (mem_biUnion.mpr ⟨k, hk, mem_image.mpr ⟨l, hl, rfl⟩⟩))⟩
  have hs : S.filter (· ∈ R) ⊆ R := fun _ h => (mem_filter.mp h).2
  calc
    _ = ∑ l ∈ S.filter (· ∈ R), ‖fourierTerm u v k l‖ :=
      (sum_subset (filter_subset _ _) hzero).symm
    _ ≤ ∑ l ∈ R, ‖fourierTerm u v k l‖ :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ l ∈ R, q k * (amp u l * amp v (k-l)) := sum_le_sum fun l _ => term_le u v k l
    _ = _ := (mul_sum R (fun l => amp u l * amp v (k-l)) (q k)).symm

/-- Countable passage uses an arbitrary input partial sum, followed by an
arbitrary output partial sum. No ordering of the lattice is needed. -/
theorem projected_bound {u v : Series d} (hu : u 0 = 0) (hv : v 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) {E : ℝ}
    (h : ∀ S T : Finset (Mode d), 0 ∉ S →
      energy T (sob m) (convolution S (amp u) (amp v)) ≤ E) :
    (∀ k, Summable (fun l => ‖fourierTerm u v k l‖)) ∧ Bound (sob (m-1)) (B u v) E := by
  let a := fun (S : Finset (Mode d)) k => ∑ l ∈ S, ‖fourierTerm u v k l‖
  have ha : ∀ S k, 0 ≤ a S k := fun S k => sum_nonneg fun _ _ => norm_nonneg _
  have ht : ∀ S T, energy T (sob (m-1)) (a S) ≤ E := by
    intro S T
    refine le_trans ?_ (h (cover S T) T (notMem_erase _ _))
    refine sum_le_sum fun k hk => ?_
    have hp := partial_bound hu hv S T hk
    have hc : sob (m-1) k * q k ^ 2 ≤ sob m k := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (q_nonneg k) (q_le_lam k) 2) (sob_pos (m-1) k).le)
      unfold sob
      rw [← pow_add, show 2 * (m-1) + 2 = 2*m by omega]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha S k) hp 2)
      (sob_pos (m-1) k).le).trans
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hs (k : Mode d) : Summable (fun l => ‖fourierTerm u v k l‖) := by
    apply summable_of_sum_le (c := Real.sqrt E) (fun _ => norm_nonneg _)
    intro S
    have hk := ht S {k}
    rw [energy, sum_singleton] at hk
    apply Real.le_sqrt_of_sq_le
    exact (le_mul_of_one_le_left (sq_nonneg (a S k))
      (one_le_pow₀ (one_le_lam k) (n := 2*(m-1)))).trans hk
  let z := fun k => ∑' l, ‖fourierTerm u v k l‖
  have hB (k : Mode d) : ‖B u v k‖ ≤ z k := by
    by_cases he : k = 0
    · rw [he, B_zero, norm_zero]
      exact tsum_nonneg fun _ => norm_nonneg _
    rw [B, if_neg he]
    exact ((plane k).norm_starProjection_apply_le _).trans (norm_tsum_le_tsum_norm (hs k))
  have hfin (T : Finset (Mode d)) : (∑ k ∈ T, sob (m-1) k * ‖B u v k‖ ^ 2) ≤ E := by
    have htend (k : Mode d) : Tendsto (fun S => a S k) atTop (𝓝 (z k)) := (hs k).hasSum
    have hlim : Tendsto (fun S => energy T (sob (m-1)) (a S)) atTop
        (𝓝 (energy T (sob (m-1)) z)) := by
      unfold energy
      exact tendsto_finsetSum T fun k _ => tendsto_const_nhds.mul ((htend k).pow 2)
    refine le_trans ?_ (le_of_tendsto' hlim (fun S => ht S T))
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hB k) _) (sob_pos (m-1) k).le
  have hn : 0 ≤ (fun k => sob (m-1) k * ‖B u v k‖ ^ 2) :=
    fun k => mul_nonneg (sob_pos _ _).le (sq_nonneg _)
  exact ⟨hs, summable_of_sum_le hn hfin, Real.tsum_le_of_sum_le hn hfin⟩

/-- BX02 on countable complex vector coefficients with zero mean.
The conclusion includes absolute convergence at every output frequency. -/
theorem bx02_projected {u v : Series d} (hu : u 0 = 0) (hv : v 0 = 0)
    {m : ℕ} (hm : d < 2*m) {U V : ℝ} (hU : Bound (sob m) u U) (hV : Bound (sob m) v V) :
    (∀ k, Summable (fun l => ‖fourierTerm u v k l‖)) ∧
      Bound (sob (m-1)) (B u v) (4 * subD d m * U * V) := by
  refine projected_bound (m := m) hu hv (by omega) ?_
  intro S T h0
  have hu' := hU.finite (fun k => (sob_pos _ k).le) S
  have hv' := hV.finite (fun k => (sob_pos _ k).le) S
  have hn (a : Series d) : 0 ≤ energy S (sob m) (amp a) :=
    sum_nonneg fun k _ => mul_nonneg (sob_pos _ k).le (sq_nonneg _)
  have hD : 0 ≤ 4 * subD d m := by unfold subD; positivity
  exact (bx02_conv hm S T h0 (amp u) (amp v) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu' hD)
      hv' (hn v) (mul_nonneg hD ((hn u).trans hu')))

/-- BX12 on countable complex vector coefficients. X, Y, Z are squared
critical, Hᵐ and Hᵐ⁺¹ norms, or any finite upper bounds for them. -/
theorem bx12_projected {u : Series d} (hu : u 0 = 0) {m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {X Y Z : ℝ} (hX : Bound crit u X) (hY : Bound (sob m) u Y) (hZ : Bound (sob (m+1)) u Z) :
    (∀ k, Summable (fun l => ‖fourierTerm u u k l‖)) ∧
      Bound (sob (m-1)) (B u u) (4 * critD d m * X * Real.sqrt Y * Real.sqrt Z) := by
  refine projected_bound hu hu hm ?_
  intro S T h0
  have hcrit (k : Mode d) : 0 ≤ crit k := pow_nonneg (q_nonneg k) _
  have hx := hX.finite hcrit S
  have hy := hY.finite (fun k => (sob_pos _ k).le) S
  have hz := hZ.finite (fun k => (sob_pos _ k).le) S
  have hn : 0 ≤ X := (show 0 ≤ energy S crit (amp u) from
    sum_nonneg fun k _ => mul_nonneg (hcrit k) (sq_nonneg _)).trans hx
  have hD : 0 ≤ 4 * critD d m := by unfold critD; positivity
  exact (bx12_conv hd hm S T h0 (amp u) (fun _ _ => norm_nonneg _)).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx hD) (Real.sqrt_le_sqrt hy)
      (Real.sqrt_nonneg _) (mul_nonneg hD hn)) (Real.sqrt_le_sqrt hz)
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hD hn) (Real.sqrt_nonneg _)))

end GGHResidualPhysical.Lattice
end
