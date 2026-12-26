import RHRedPrimeRoot.RRProfile.BX22.main

/-!
R05 BX23. Unit-circle bounds and an exponential growth converse.
The converse uses finite differences to eliminate every competing large
base. It applies to a grouped series with absolutely summable coefficients.
It does not assert an analytic realization for Dirichlet L-functions.
-/

set_option autoImplicit false

noncomputable section

namespace RHRedPrimeRoot.RRProfile.BX23

open RHRedPrimeRoot.RRProfile.BX22
open scoped ComplexConjugate

theorem radius_gap (β y : ℝ) (hβ : |β| < 1) :
    1 < ((1 + |β|) ^ 2 + y ^ 2) / ((1 - |β|) ^ 2 + y ^ 2) ↔ β ≠ 0 := by
  have hp : 0 < 1 - |β| := sub_pos.mpr hβ
  have hd : 0 < (1 - |β|) ^ 2 + y ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hp _) (sq_nonneg _)
  rw [lt_div_iff₀ hd, one_mul]
  constructor
  · intro h he
    rw [he, abs_zero] at h
    linarith
  · intro h
    nlinarith [abs_pos.mpr h]

theorem cheb_unit (w v : ℂ) (hunit : ‖v‖ = 1)
    (hw : 2 * w - 1 = (v + v⁻¹) / 2) (n : ℕ) :
    ‖cheb w n‖ ≤ 1 := by
  have hv : v ≠ 0 := by
    intro he
    simp [he] at hunit
  have hh := norm_add_le (v ^ n) ((v⁻¹) ^ n)
  rw [← cheb_fold w v hv hw n, norm_mul, norm_pow, norm_pow,
    norm_inv, hunit] at hh
  norm_num at hh
  linarith

theorem cayley_on_line (z : ℂ) (hz : z.re = 0) :
    ‖((z + 1) / (z - 1)) ^ 2‖ = 1 := by
  have hn : z - 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [hz] at h
  have hnum : z + 1 = -conj (z - 1) := by
    apply Complex.ext <;> simp [hz]
  rw [norm_pow, norm_div, hnum, norm_neg, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hn), one_pow]

/-- A fixed power stays in the closed unit disk at a centered on-line zero. -/
theorem folded_on_line (z : ℂ) (hz : z.re = 0) (n : ℕ) :
    ‖cheb (1 - 4 * (1 / (1 - z ^ 2)) * (1 - 1 / (1 - z ^ 2))) n‖ ≤ 1 := by
  have h₁ : z + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [hz] at h
  have h₂ : z - 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [hz] at h
  have h₃ : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = -(z + 1) * (z - 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr h₁) h₂
  exact cheb_unit _ _ (cayley_on_line z hz) (fold_relation z h₁ h₂ h₃) n

/-- The on-line bound for an arbitrary summable family of nonnegative masses. -/
theorem summable_line_bound {ι : Type*} (a : ι → ℝ) (z : ι → ℂ)
    (ha : Summable a) (hpos : ∀ i, 0 ≤ a i) (hz : ∀ i, (z i).re = 0) (n : ℕ) :
    let f := fun i : ι => (a i : ℂ) * cheb
      (1 - 4 * (1 / (1 - (z i) ^ 2)) * (1 - 1 / (1 - (z i) ^ 2))) n
    Summable f ∧ ‖∑' i, f i‖ ≤ ∑' i, a i := by
  let f := fun i : ι => (a i : ℂ) * cheb
      (1 - 4 * (1 / (1 - (z i) ^ 2)) * (1 - 1 / (1 - (z i) ^ 2))) n
  have hb (i : ι) : ‖f i‖ ≤ a i := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos i)]
    exact mul_le_of_le_one_right (hpos i) (folded_on_line (z i) (hz i) n)
  exact ⟨Summable.of_norm_bounded ha hb, tsum_of_norm_bounded ha.hasSum hb⟩

/-- An eventual exponential envelope. At rate one this is eventual boundedness. -/
def Envelope (R : ℝ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖f n‖ ≤ C * R ^ n

private theorem Envelope.shift_sub {R : ℝ} (hR : 0 ≤ R) {f : ℕ → ℂ}
    (hf : Envelope R f) (w : ℂ) :
    Envelope R (fun n => f (n + 1) - w * f n) := by
  obtain ⟨C, hC, N, hb⟩ := hf
  refine ⟨C * (R + ‖w‖), mul_nonneg hC (add_nonneg hR (norm_nonneg _)), N, ?_⟩
  intro n hn
  calc
    ‖f (n + 1) - w * f n‖ ≤ ‖f (n + 1)‖ + ‖w * f n‖ := norm_sub_le _ _
    _ ≤ C * R ^ (n + 1) + ‖w‖ * (C * R ^ n) := by
      rw [norm_mul]
      exact add_le_add (hb _ (by omega)) (mul_le_mul_of_nonneg_left (hb n hn) (norm_nonneg _))
    _ = _ := by rw [pow_succ]; ring

private theorem single_base_exceeds (R : ℝ) (hR : 0 < R) (v c : ℂ)
    (hv : R < ‖v‖) (hc : c ≠ 0) :
    ¬ Envelope R (fun n => c * v ^ n) := by
  rintro ⟨C, _, N, hb⟩
  have hratio : 1 < ‖v‖ / R := (one_lt_div hR).mpr hv
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖c‖) hratio
  have ht := hk.trans_le (pow_le_pow_right₀ hratio.le (Nat.le_add_right k N))
  rw [div_pow, div_lt_div_iff₀ (norm_pos_iff.mpr hc) (pow_pos hR _)] at ht
  have hu := hb (k + N) (by omega)
  rw [norm_mul, norm_pow] at hu
  exact (not_lt_of_ge hu) (by simpa only [mul_comm] using ht)

/-- Eliminate each competing exponential by the shift minus its base. -/
private theorem finite_excludes {ι : Type*} (R : ℝ) (hR : 0 < R)
    (v : ℂ) (hv : R < ‖v‖) (z : ι → ℂ) (S : Finset ι) :
    ∀ (a : ι → ℂ) (c : ℂ), c ≠ 0 → (∀ i ∈ S, v ≠ z i) →
      ¬ Envelope R (fun n => c * v ^ n + ∑ i ∈ S, a i * (z i) ^ n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro a c hc _
      simpa only [Finset.sum_empty, add_zero] using single_base_exceeds R hR v c hv hc
  | @insert i S hi ih =>
      intro a c hc hsep henv
      have hvi := hsep i (Finset.mem_insert_self _ _)
      have hs : ∀ j ∈ S, v ≠ z j :=
        fun j hj => hsep j (Finset.mem_insert.mpr (.inr hj))
      apply ih (fun j => a j * (z j - z i)) (c * (v - z i))
        (mul_ne_zero hc (sub_ne_zero.mpr hvi)) hs
      have heq : (fun n : ℕ => c * (v - z i) * v ^ n +
          ∑ j ∈ S, a j * (z j - z i) * (z j) ^ n) =
          (fun n : ℕ => (c * v ^ (n + 1) + ∑ j ∈ insert i S, a j * (z j) ^ (n + 1)) -
            z i * (c * v ^ n + ∑ j ∈ insert i S, a j * (z j) ^ n)) := by
        funext n
        have hsum : (∑ j ∈ S, a j * (z j - z i) * (z j) ^ n) =
            (∑ j ∈ S, a j * (z j) ^ (n + 1)) - z i * (∑ j ∈ S, a j * (z j) ^ n) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [pow_succ]
          ring
        rw [hsum, Finset.sum_insert hi, Finset.sum_insert hi, pow_succ v, pow_succ (z i)]
        ring
      rw [heq]
      exact henv.shift_sub hR.le (z i)

/-- The tail is controlled by its absolute coefficient mass times the envelope. -/
private theorem tail_bound {ι : Type*} (a z : ι → ℂ) (ha : Summable fun i => ‖a i‖)
    (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (n : ℕ) :
    Summable (fun i => a i * (z i) ^ n) ∧
    ‖∑' i, a i * (z i) ^ n‖ ≤ (∑' i, ‖a i‖) * R ^ n := by
  have h (i : ι) : ‖a i * (z i) ^ n‖ ≤ ‖a i‖ * R ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz i) n) (norm_nonneg _)
  have hs := ha.mul_right (R ^ n)
  refine ⟨Summable.of_norm_bounded hs h, ?_⟩
  rw [← ha.tsum_mul_right (R ^ n)]
  exact tsum_of_norm_bounded hs.hasSum h

/-- An exact criterion for a grouped spectrum. Coefficients must already be
    grouped at equal bases, so that injectivity and nonvanishing are explicit.
    The finite-exception condition means that no bases accumulate outside
    the closed unit disk. -/
theorem grouped_envelope_iff {ι : Type*} (a z : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) (hnz : ∀ i, a i ≠ 0)
    (hinj : Function.Injective z)
    (hfinite : ∀ r : ℝ, 1 < r → ∃ S : Finset ι, ∀ i ∉ S, ‖z i‖ ≤ r)
    (R : ℝ) (hR : 1 ≤ R) :
    Envelope R (fun n => ∑' i, a i * (z i) ^ n) ↔ ∀ i, ‖z i‖ ≤ R := by
  classical
  constructor
  · rintro ⟨C, hC, N, hb⟩ j
    by_contra! hbig
    obtain ⟨r, hr, htop⟩ := exists_between hbig
    have hr₁ := hR.trans_lt hr
    obtain ⟨S, hS⟩ := hfinite r hr₁
    have hj : j ∈ S := by
      by_contra h
      exact (not_lt_of_ge (hS j h)) htop
    have hsep : ∀ i ∈ S.erase j, z j ≠ z i := by
      intro i hi he
      exact (Finset.mem_erase.mp hi).1 (hinj he.symm)
    apply finite_excludes r (zero_lt_one.trans hr₁) (z j) htop z (S.erase j)
      a (a j) (hnz j) hsep
    let T := { i : ι // i ∉ S }
    have ht : Summable (fun i : T => ‖a i.val‖) :=
      ha.subtype (fun i => i ∉ S)
    refine ⟨C + ∑' i : T, ‖a i.val‖, add_nonneg hC (tsum_nonneg fun _ => norm_nonneg _),
      N, ?_⟩
    intro n hn
    obtain ⟨hsum, hu⟩ := tail_bound (fun i : T => a i.val) (fun i : T => z i.val)
      ht r (fun i => hS i.val i.property) n
    have hf : Summable (fun i => a i * (z i) ^ n) :=
      (S.summable_compl_iff).mp hsum
    have heq : a j * (z j) ^ n + (∑ i ∈ S.erase j, a i * (z i) ^ n) =
        (∑' i, a i * (z i) ^ n) - (∑' i : T, a i.val * (z i.val) ^ n) := by
      rw [Finset.add_sum_erase S (fun i => a i * (z i) ^ n) hj]
      exact eq_sub_iff_add_eq.mpr (hf.sum_add_tsum_compl (s := S))
    rw [heq, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hu)
    exact (hb n hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hR) hr.le n) hC)
  · intro hz
    exact ⟨∑' i, ‖a i‖, tsum_nonneg fun _ => norm_nonneg _, 0,
      fun n _ => (tail_bound a z ha R hz n).2⟩

def cayleySquared (z : ℂ) : ℂ := ((z + 1) / (z - 1)) ^ 2

theorem cayley_expands_iff (z : ℂ) (hz : z.re < 1) :
    1 < ‖cayleySquared z‖ ↔ 0 < z.re := by
  have hn : z - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  unfold cayleySquared
  rw [norm_pow, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    one_lt_div (Complex.normSq_pos.mpr hn)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  constructor <;> intro h <;> linarith

/-- Repeated bases are allowed. A shared base retains positive real weight
    after all occurrences above the comparison radius are collected. -/
theorem positive_envelope_iff {ι : Type*} (a z : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) (hpos : ∀ i, 0 < (a i).re)
    (hfinite : ∀ r : ℝ, 1 < r → ∃ S : Finset ι, ∀ i ∉ S, ‖z i‖ ≤ r)
    (R : ℝ) (hR : 1 ≤ R) :
    Envelope R (fun n => ∑' i, a i * (z i) ^ n) ↔ ∀ i, ‖z i‖ ≤ R := by
  classical
  constructor
  · rintro ⟨C, hC, N, hb⟩ j
    by_contra! hbig
    obtain ⟨r, hr, htop⟩ := exists_between hbig
    have hr₁ := hR.trans_lt hr
    obtain ⟨S, hS⟩ := hfinite r hr₁
    have hj : j ∈ S := by
      by_contra h
      exact (not_lt_of_ge (hS j h)) htop
    let P : ι → Prop := fun i => z i = z j
    let E := S.filter P
    let D := S.filter (fun i => ¬ P i)
    have hE : E.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    have hmass : (∑ i ∈ E, a i) ≠ 0 := by
      have hreal : 0 < (∑ i ∈ E, a i).re := by
        rw [Complex.re_sum]
        exact Finset.sum_pos (fun i _ => hpos i) hE
      intro he
      rw [he, Complex.zero_re] at hreal
      exact (lt_irrefl (0 : ℝ)) hreal
    have hsep : ∀ i ∈ D, z j ≠ z i := by
      intro i hi he
      exact (Finset.mem_filter.mp hi).2 he.symm
    apply finite_excludes r (zero_lt_one.trans hr₁) (z j) htop z D
      a (∑ i ∈ E, a i) hmass hsep
    let T := { i : ι // i ∉ S }
    have ht : Summable (fun i : T => ‖a i.val‖) :=
      ha.subtype (fun i => i ∉ S)
    refine ⟨C + ∑' i : T, ‖a i.val‖, add_nonneg hC (tsum_nonneg fun _ => norm_nonneg _),
      N, ?_⟩
    intro n hn
    obtain ⟨hsum, hu⟩ := tail_bound (fun i : T => a i.val) (fun i : T => z i.val)
      ht r (fun i => hS i.val i.property) n
    have hf : Summable (fun i => a i * (z i) ^ n) :=
      (S.summable_compl_iff).mp hsum
    have hlead : (∑ i ∈ E, a i) * (z j) ^ n = ∑ i ∈ E, a i * (z i) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have he : z i = z j := (Finset.mem_filter.mp hi).2
      rw [he]
    have heq : (∑ i ∈ E, a i) * (z j) ^ n + (∑ i ∈ D, a i * (z i) ^ n) =
        (∑' i, a i * (z i) ^ n) - (∑' i : T, a i.val * (z i.val) ^ n) := by
      rw [hlead]
      calc
        _ = ∑ i ∈ S, a i * (z i) ^ n :=
          Finset.sum_filter_add_sum_filter_not S P (fun i => a i * (z i) ^ n)
        _ = _ := eq_sub_iff_add_eq.mpr (hf.sum_add_tsum_compl (s := S))
    rw [heq, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hu)
    exact (hb n hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hR) hr.le n) hC)
  · intro hz
    exact ⟨∑' i, ‖a i‖, tsum_nonneg fun _ => norm_nonneg _, 0,
      fun n _ => (tail_bound a z ha R hz n).2⟩

end RHRedPrimeRoot.RRProfile.BX23
end
